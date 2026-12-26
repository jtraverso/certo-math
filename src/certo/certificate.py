"""Certificates.

Cross-cutting rule 1: every command returns a certificate, or says why not.

Each certificate stores enough to be re-verified WITHOUT the original session
and without trusting the LLM that proposed the statement. `solver_free` says
whether verification needs a solver at all; those are the strong ones.

Notes are stored as CATALOGUE KEYS rather than rendered text, so a certificate
issued in one language reads correctly in another. What travels must not be
tied to the language of whoever produced it.
"""
from __future__ import annotations

import hashlib
import json
from contextvars import ContextVar
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path

from .i18n import t

# FROZEN AT 0.4. From this version an existing payload's fields do not move:
# no renames, no removals, no changes of meaning. Adding a NEW certificate
# kind stays allowed and always will -- that is additive and breaks nothing --
# and so does adding an OPTIONAL field that readers may ignore. Anything else
# needs a bump here and a migration note in CHANGELOG.md.
#
# What this buys: a certificate produced for a paper today still verifies
# against a later certo, which is the only way "re-verifiable" survives
# contact with time.
#
# 5 (0.20.0). The one change 4 could not make: a `parametric_bound` row whose
# residual has more than 64 terms is recorded by its size, not written out --
# copies no verifier has ever read, and most of a large certificate. Every
# schema-4 certificate is read exactly as before; a schema-4 reader verifies
# a schema-5 certificate too, because it never read those fields. And the
# number is READ now: a certificate from a newer schema than this reader
# knows is verified all the same, with a warning saying so.
SCHEMA_VERSION = 5


#: Characters of indented JSON past which a certificate is written compact.
COMPACT_ABOVE = 1_000_000


def _schema_of(d) -> int:
    """The schema a serialised certificate declares; 4 for one that declares
    none or something unreadable, which is what every certificate before 5
    was, whatever it wrote."""
    try:
        return int(d.get("schema", 4))
    except (TypeError, ValueError):
        return 4


def _without_provenance(value):
    """The same structure with every `provenance` block dropped, recursively.

    Used only by `digest`. Provenance is how a certificate is tied to its spec
    and its run; it is not what the certificate SAYS, and two runs of the same
    question say the same thing.
    """
    if isinstance(value, dict):
        return {k: _without_provenance(v) for k, v in value.items()
                if k != "provenance"}
    if isinstance(value, list):
        return [_without_provenance(v) for v in value]
    return value


@dataclass
class Certificate:
    kind: str
    solver_free: bool
    payload: dict = field(default_factory=dict)
    note_key: str = ""
    note_args: dict = field(default_factory=dict)
    provenance: dict = field(default_factory=dict)
    # The schema the certificate was WRITTEN in, kept when it is read back, so
    # a schema-4 certificate embedded in something new still says it is 4.
    schema: int = SCHEMA_VERSION

    def __post_init__(self):
        # Version and date ALWAYS, whether issued from the CLI or the API.
        # Only the caller knows the spec path: stamp() adds it.
        if not self.provenance:
            from . import __version__

            self.provenance = {
                "certo_version": __version__,
                "created": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            }

    def effective_note_key(self) -> str:
        """The note that describes THIS certificate's evidence, not its kind's.

        A linear `unsat_core` carries Farkas rows and multipliers and is
        checked by adding fractions, and its note said "verifying requires
        re-solving"; an exact LP with a zero objective is a FEASIBLE point,
        and its note said "optimality certified". The note is chosen from
        what the payload holds -- the same reading `verify` makes -- so an
        old certificate is described right when it is read again."""
        p = self.payload or {}
        if self.kind == "unsat_core" and p.get("multipliers"):
            return "cert.note.unsat_core.farkas"
        if self.kind == "lp_dual" and p.get("exact"):
            scope = lp_claim_scope(p)
            if scope == "feasible":
                return "cert.note.lp_dual.feasible"
            if scope == "bound":
                return "cert.note.lp_dual.bound"
        return self.note_key

    @property
    def note(self) -> str:
        """Rendered in the reader's language, not the writer's."""
        key = self.effective_note_key()
        return t(key, **self.note_args) if key else ""

    def to_dict(self, copy: bool = True) -> dict:
        """The certificate as plain data -- a COPY. It handed out the payload
        itself, so a mutation test that edited "its" dict edited the
        certificate, and the next copy was already forged. `copy=False` is for
        the paths that only read it to serialise."""
        import copy as _copy

        out = {
            "schema": self.schema,
            "kind": self.kind,
            "solver_free": self.solver_free,
            "note_key": self.effective_note_key(),
            "note_args": self.note_args,
            "note": self.note,          # rendered copy, for reading the raw JSON
            "provenance": self.provenance,
            "payload": self.payload,
        }
        if copy:
            out["note_args"] = _copy.deepcopy(self.note_args)
            out["provenance"] = _copy.deepcopy(self.provenance)
            # plain data, exact numbers as text: a certificate built by hand
            # with Fractions came back from `to_dict` unwritable by `json`
            out["payload"] = _plain(self.payload)
        return out

    @staticmethod
    def unwrap(d: dict) -> dict:
        """The certificate, whether it arrived alone or inside a run.

        `--cert FILE` writes the certificate; `--json` writes the RUN, which
        contains one under `certificate`. Both shapes are right and a reader
        who guesses wrong loses an afternoon, so anything that expects a
        certificate accepts either. They are told apart by what is at the
        root: a certificate has `kind`, a run has `command`.
        """
        if isinstance(d, dict) and "kind" not in d and "certificate" in d:
            inner = d["certificate"]
            if isinstance(inner, dict):
                return inner
        return d

    @classmethod
    def from_dict(cls, d: dict) -> "Certificate":
        d = cls.unwrap(d)
        return cls(
            kind=d["kind"],
            solver_free=d.get("solver_free", False),
            payload=d.get("payload", {}),
            note_key=d.get("note_key", ""),
            note_args=d.get("note_args", {}),
            provenance=d.get("provenance") or {"legacy": True},
            schema=_schema_of(d),
        )

    def to_json(self) -> str:
        """The text written to disk: indented to be read, until it is too big
        to be read. Past `COMPACT_ABOVE` the indentation was nearly half the
        file -- a parametric certificate of 0.37 MB of content wrote 0.69 MB
        -- and nobody reads a file that size by eye. The digest is over the
        content, so it is the same either way."""
        d = self.to_dict(copy=False)
        text = json.dumps(d, indent=2, ensure_ascii=False, default=_json_default)
        if len(text) > COMPACT_ABOVE:
            text = json.dumps(d, ensure_ascii=False, separators=(",", ":"),
                              default=_json_default)
        return text

    def digest(self) -> str:
        """Content addressing: kind and payload, with every timestamp removed.

        Provenance carries a timestamp, so including it would give two
        identical runs different digests. The digest identifies the
        MATHEMATICAL CONTENT, not the run.

        AT EVERY LEVEL, which is the part that was wrong. A certificate that
        embeds sub-certificates -- a branch-and-bound tree, an `opt --gap`, a
        composed proof -- carries THEIR provenance inside its own payload, so
        its digest moved between two identical runs. That defeats exactly what
        a digest is for: comparing, deduplicating, and citing a result by id.
        """
        blob = json.dumps({"kind": self.kind,
                           "payload": _without_provenance(self.payload)},
                          sort_keys=True, default=_json_default).encode()
        return hashlib.sha256(blob).hexdigest()[:16]

    def stamp(self, spec_path=None, extra=None) -> "Certificate":
        """Tie the certificate to the spec that produced it, and the version."""
        from . import __version__

        prov = {"certo_version": __version__,
                "created": datetime.now(timezone.utc).isoformat(timespec="seconds")}
        if spec_path:
            p = Path(spec_path)
            prov["spec_path"] = str(p)
            if p.exists():
                prov["spec_sha256"] = hashlib.sha256(p.read_bytes()).hexdigest()
        prov.update(extra or {})
        self.provenance = prov
        return self


class Note(str):
    """A warning that also says how much of the claim was CHECKED.

    `partial`: part of it was not re-derived (a spec that could not be
    replayed, a predicate nothing certified, a field read where it should be
    rebuilt). `assumed`: it rests on something certo did not check and was
    told to accept (a bridge, a cited result, a declared symmetry). It is a
    `str`, so everything that prints or serialises warnings is unchanged."""

    degree = ""


def _note(degree, key, **kw) -> Note:
    out = Note(t(key, **kw))
    out.degree = degree
    return out


def _relay(prefix, w) -> Note:
    """A sub-certificate's warning, prefixed, keeping its degree: a partial
    lemma makes the proof partial."""
    out = Note("{}{}".format(prefix, w))
    out.degree = getattr(w, "degree", "")
    return out


#: The degrees, strongest first. `complete`: every step re-derived by
#: certo's own arithmetic. `with_solver`: re-derived, by asking a solver
#: again. `relative`: valid, RESTING on something assumed. `partial`: part of
#: it not re-derived at all. A single `ok` used to stand for all four.
#: `inconclusive` is a check STOPPED by its time budget -- not accepted, and
#: not shown wrong either. A user's DRAT re-check ran out of 10 s and then of
#: 180 s at step 2293 of 2547, and the report said `invalid`.
DEGREES = ("complete", "with_solver", "relative", "partial", "inconclusive",
           "invalid")


def _json_default(o):
    """An exact number as the text `exact.serialize` writes ('32/3'), the
    integer and float types of numpy as Python's; anything else is refused
    as `json` refuses it. Only reached for what `json` cannot write, so a
    certificate of plain data serialises -- and digests -- exactly as before."""
    if hasattr(o, "numerator") and hasattr(o, "denominator") and not isinstance(o, bool):
        from .exact import serialize

        return serialize(o)
    if type(o).__module__ == "numpy":
        if hasattr(o, "item"):
            return o.item()
    if isinstance(o, (set, frozenset)):
        return sorted(o, key=str)
    raise TypeError("Object of type {} is not JSON serializable".format(type(o).__name__))


def _plain(obj):
    """A deep copy as plain JSON data (see `_json_default`)."""
    if isinstance(obj, dict):
        return {k: _plain(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_plain(v) for v in obj]
    if obj is None or isinstance(obj, (str, bool, int, float)):
        return obj
    try:
        return _plain(_json_default(obj))
    except TypeError:
        import copy as _copy

        return _copy.deepcopy(obj)      # as before: copied, not converted


@dataclass
class VerifyReport:
    ok: bool
    kind: str
    solver_free: bool
    checks: list = field(default_factory=list)  # [(name, ok, detail)]
    detail: str = ""
    warnings: list = field(default_factory=list)
    # How the checking was done. `solver_free` says a solver was not needed,
    # which is not the same as saying nothing was run: replaying a sweep runs
    # the user's own predicate. Naming the method keeps the header honest.
    method_key: str = ""
    # The failure, if any, is a time budget running out -- nothing was found
    # wrong. Still not `ok`: an unfinished check accepts nothing.
    timed_out: bool = False
    # Checks a solver could not DECIDE, `[(check name, reason)]`: z3 said
    # `unknown`. 0.36 graded them `invalid`, which says something was found
    # wrong; nothing was. When every failing check is one of these, the
    # report is `inconclusive`, with the reason.
    undecided: list = field(default_factory=list)

    def undecide(self, name, solver=None, reason=None) -> None:
        """Record that `name` was not decided (`solver.reason_unknown()`)."""
        if reason is None:
            try:
                reason = solver.reason_unknown() if solver is not None else ""
            except Exception:  # noqa: BLE001
                reason = ""
        self.undecided.append((name, reason or "unknown"))

    @property
    def verification(self) -> str:
        """`valid`, `invalid` or `inconclusive`: invalid means a check FAILED,
        inconclusive that one could not be finished or decided."""
        if self.ok:
            return "valid"
        return "inconclusive" if self._unfinished() else "invalid"

    def _unfinished(self) -> bool:
        if self.timed_out:
            return True
        if not self.undecided:
            return False
        open_ = {n for n, _r in self.undecided}
        failing = [n for n, ok, _d in self.checks if not ok]
        return bool(failing) and all(n in open_ for n in failing)

    @property
    def reason(self) -> str:
        """Why it is not valid: `timeout`, `unknown: <z3's reason>`, or ''."""
        if self.ok:
            return ""
        if self.timed_out:
            return "timeout"
        if self._unfinished():
            return "; ".join("unknown: {}".format(r) for _n, r in self.undecided)
        return ""

    @property
    def method(self) -> str:
        """How the checking was done -- the same key `to_dict()` calls
        `method`. A user classified results by `rep.method` and found no
        such attribute."""
        return self.method_key

    @property
    def partial(self) -> list:
        return [str(w) for w in self.warnings
                if getattr(w, "degree", "") == "partial"]

    @property
    def assumed(self) -> list:
        return [str(w) for w in self.warnings
                if getattr(w, "degree", "") == "assumed"]

    @property
    def degree(self) -> str:
        """How much of the claim was checked, in one word: see DEGREES."""
        if not self.ok:
            return "inconclusive" if self._unfinished() else "invalid"
        if self.partial:
            return "partial"
        if self.assumed:
            return "relative"
        return "complete" if self.solver_free else "with_solver"

    def to_dict(self) -> dict:
        return {
            "ok": self.ok,
            "kind": self.kind,
            "degree": self.degree,
            "verification": self.verification,
            "reason": self.reason,
            "timed_out": self.timed_out,
            "partial": self.partial,
            "assumed": self.assumed,
            "solver_free": self.solver_free,
            "method": self.method_key,
            "checks": [{"check": c, "ok": o, "detail": d} for c, o, d in self.checks],
            "warnings": self.warnings,
            "detail": self.detail,
        }


# CHECKS LEFT OPEN by a nested verification or an undecided entailment, for
# the report `verify` is building. A sub-certificate that could not be
# re-checked in time, or a link z3 answered `unknown` to, failed the parent
# as INVALID; nothing was found wrong. Each `verify` call opens its own list,
# so a nested one never leaks into its parent.
_OPEN = ContextVar("certo_verify_open", default=None)


def _open(name, reason) -> None:
    acc = _OPEN.get()
    if acc is not None:
        acc.append((name, reason or "unknown"))


def _sub_check(name, rep, detail):
    """`(name, rep.ok, detail)` -- and the check left open, not failed, when
    the nested report is inconclusive."""
    # Only a VerifyReport has three answers; a DRAT report's own timeout is
    # read by its verifier, which sets `timed_out` itself.
    if not rep.ok and getattr(rep, "verification", None) == "inconclusive":
        _open(name, rep.reason)
    return (name, rep.ok, detail)


def _entailed(name, negated, obligations, limits) -> bool:
    """`entails`, with an undecided answer left open under `name`."""
    if not obligations:
        return False
    got, why = entailment(negated, obligations, limits)
    if got is None:
        _open(name, why)
    return got is True


def same_program(cert, spec) -> dict:
    """Is this LP certificate about THIS program? `{"same", "differences"}`.

    A valid certificate of ANOTHER program -- a right-hand side, a coefficient,
    the objective or the sense changed -- verifies on its own terms, and a
    consumer holding its own `LPSpec` had to compare by hand. This rebuilds
    the normalised system from the spec, exactly as `opt` does, and names what
    differs. For `lp_dual` certificates (and `gap`'s relaxation).
    """
    from .exact import to_fraction

    if isinstance(cert, dict):
        cert = Certificate.from_dict(cert)
    if cert.kind == "farkas_ray":
        # A ray is about the SYSTEM, not an objective: the comparison is the
        # constraints' (two sessions compared A and b by hand).
        from .obligation import same_obligation

        got = same_obligation(cert, spec)
        return {"same": got["same"], "differences": got["differences"]}
    p = cert.payload
    if cert.kind == "gap":
        p = (p.get("relaxation") or {}).get("payload", p)
    A, b, c, names = spec.as_leq_system()
    diffs = []
    if p.get("sense", "max") != spec.sense:
        diffs.append("sense: {} in the certificate, {} in the spec".format(
            p.get("sense"), spec.sense))
    pa = [[to_fraction(v) for v in row] for row in p.get("A") or []]
    if [r for r in pa] != [list(r) for r in A]:
        rows = [i for i in range(min(len(pa), len(A))) if pa[i] != list(A[i])]
        diffs.append("A: {} rows differ{}".format(
            len(rows) + abs(len(pa) - len(A)),
            " ({})".format(", ".join(names[i] for i in rows[:4])) if rows else ""))
    pb = [to_fraction(v) for v in p.get("b") or []]
    if pb != list(b):
        rows = [names[i] for i in range(min(len(pb), len(b))) if pb[i] != b[i]]
        diffs.append("b: right-hand side differs at {}".format(", ".join(rows[:4]) or "length"))
    pc = [to_fraction(v) for v in p.get("c") or []]
    if pc != list(c):
        diffs.append("c: the objective differs")
    if list(p.get("names") or []) != list(names):
        diffs.append("names: the rows are named differently")
    return {"same": not diffs, "differences": diffs}


def _rejection_summary(rep) -> str:
    """The summary of a certificate that did NOT verify: what failed first,
    with its detail, then what the certificate claimed."""
    failed = [(name, d) for name, ok, d in rep.checks if not ok]
    head = t("verify.inconclusive_head" if rep.timed_out else "verify.invalid_head")
    if failed:
        name, d = failed[0]
        what = "{}{}".format(name, " ({})".format(d) if d else "")
        more = (" " + t("verify.invalid_more", n=len(failed) - 1)
                if len(failed) > 1 else "")
    else:
        what, more = t("verify.invalid_unnamed"), ""
    claimed = (" -- " + t("verify.invalid_claimed", claim=rep.detail)
               if rep.detail else "")
    return "{}: {}{}{}".format(head, what, more, claimed)


def _provenance_warnings(cert: Certificate, source=None) -> list:
    """Provenance does not invalidate the mathematics, but a mismatch matters.

    A certificate stays valid even if the spec changed: it verifies on its
    own. What stops being true is the ASSOCIATION between the two, and that
    has to be said out loud.

    `source` is a file the caller SUPPLIED whose hash is the recorded one
    (`verify --spec`): the association is then established by content, and
    a recorded path that no longer resolves is a relocation, not a warning.
    """
    prov = cert.provenance or {}
    out = []
    sp, want = prov.get("spec_path"), prov.get("spec_sha256")
    if source and want:
        try:
            if hashlib.sha256(Path(source).read_bytes()).hexdigest() == want:
                sp = None
        except OSError:
            pass
    if sp and want:
        p = Path(sp)
        if not p.exists():
            out.append(t("verify.provenance.gone", path=sp))
        elif hashlib.sha256(p.read_bytes()).hexdigest() != want:
            out.append(t("verify.provenance.changed", path=sp))
    if prov.get("legacy"):
        out.append(t("verify.provenance.legacy"))
    return out


# ---------------------------------------------------------------------------
# constructores
# ---------------------------------------------------------------------------


def model_certificate(smt2: str, assignment: dict) -> Certificate:
    return Certificate(
        kind="model",
        solver_free=True,
        payload={"smt2": smt2, "assignment": assignment},
        note_key="cert.note.model",
    )


def unsat_core_certificate(core_smt2: str, names: list, dropped: list,
                           vacuous: bool = False, clash=None,
                           citations=None) -> Certificate:
    """`vacuous` means the hypotheses contradict each other.

    The proof is still valid -- anything follows from a contradiction -- so
    this is not an error and does not change the verdict. It travels in the
    payload because it is exactly the kind of thing that looks like success
    and must keep being said out loud, long after the run.
    """
    payload = {"core_smt2": core_smt2, "names": names, "dropped": dropped,
               # `clash` is optional, which the frozen schema allows: a
               # reader that does not know it simply ignores it.
               "vacuous": bool(vacuous), "clash": clash or []}
    if citations:
        # Optional too: the USED hypotheses that are published results, with
        # their source. Not checked -- a citation is not a proof -- but said.
        payload["citations"] = dict(citations)
    return Certificate(
        kind="unsat_core",
        # Flipped to True by `_with_farkas` when multipliers are found: a core
        # with them is checkable by arithmetic, and one without is not.
        solver_free=False,
        payload=payload,
        note_key="cert.note.unsat_core",
    )


def lp_claim_scope(p) -> str:
    """What an `lp_dual` payload establishes, read from the payload alone --
    the engine's `meta["scope"]`, the certificate's `claim_scope` and
    `verify` all come from here, so they cannot disagree.

    `feasible`: exact and the objective ZERO -- a point, nothing optimised.
    `bound`: exact, integer, and no integral point meeting the relaxation
    (unless a rounded bound closes it). `optimum`: exact otherwise.
    `float_candidate`: floating point."""
    from . import exact

    if not p.get("exact"):
        return "float_candidate"
    if all(exact.to_fraction(v) == 0 for v in p.get("c") or []):
        return "feasible"
    if p.get("integer"):
        io = p.get("integral_objective")
        if io is None:
            return "bound"
        if exact.to_fraction(io) == exact.to_fraction(p.get("objective")):
            return "optimum"
        rounded = (p.get("rounded") or {}).get("bound")
        flip = -1 if p.get("sense") == "min" else 1
        if rounded is not None and flip * exact.to_fraction(io) == exact.to_fraction(rounded):
            return "optimum"
        return "bound"
    return "optimum"


def _declared_values(sense, objective, integral_objective):
    """The same numbers in the sense the caller asked for.

    `A`, `b`, `c`, `primal`, `dual` and `objective` are stored in the internal
    MAXIMISED system, because `c.x == b.y` closes there and nowhere else. For
    `sense: min` the declared optimum is the negation, and a reader of the
    JSON had no way to know: the payload said `sense: "min", objective:
    "-3/2"` for a minimum of `3/2`, and verified, being consistent with itself
    in a frame it never named.

    So the artefact carries both. This field is OPTIONAL, the way `loads` is:
    a reader that does not know it verifies exactly as before, and the schema
    stays at 4. It is DERIVED here rather than passed in, so an engine cannot
    supply a different number -- and `verify` recomputes it anyway, because a
    field nothing checks is a field that can be forged.
    """
    from . import exact

    if objective is None:
        return {}
    flip = -1 if sense == "min" else 1

    def turn(v):
        if isinstance(v, str):
            return exact.serialize(flip * exact.to_fraction(v))
        return flip * v

    out = {"objective": turn(objective)}
    if integral_objective is not None:
        out["integral_objective"] = turn(integral_objective)
    return out


def lp_rounding(p, dual_bound):
    """`(bound, offenders)`: the INTEGER optimum's bound an exact LP gives by
    rounding -- `floor` of the certified `b.y` in the maximised frame, so
    `floor` for a max and `ceil` for a min in the declared sense -- or
    `(None, [variables])` when rounding is not valid.

    Valid when every variable with a non-zero objective coefficient is
    integer (or binary) and its coefficient is an integer: then every
    integer point has an integer objective, and the integer optimum, which
    the LP bounds, is at most the floor. Continuous variables with a zero
    coefficient do not matter."""
    import math

    from . import exact

    kinds = p.get("kinds") or {}
    names = p.get("var_names") or []
    off = []
    for j, cj in enumerate(exact.parse_all(p["c"])):
        if cj == 0:
            continue
        name = names[j] if j < len(names) else str(j)
        kind = kinds.get(name, "integer" if p.get("integer") and not kinds
                         else "continuous")
        if kind not in ("integer", "binary") or cj.denominator != 1:
            off.append(name)
    if off:
        return None, off
    flip = -1 if p.get("sense") == "min" else 1
    return flip * exact.to_fraction(math.floor(dual_bound)), []


def lp_dual_certificate(sense, objective, dual, A, b, c, names,
                        primal=None, var_names=None, is_exact=False,
                        integer=False, integral_point=None,
                        integral_objective=None, kinds=None,
                        target=None, loads=None, backend=None,
                        dual_selection=None, meaning=None) -> Certificate:
    payload = {
            "sense": sense, "objective": objective, "dual": dual,
            "primal": primal, "A": A, "b": b, "c": c,
            "names": names, "var_names": var_names, "exact": is_exact,
            # For an ILP the dual certifies the RELAXATION, which is a bound.
            # The integral point is the other side of it.
            "integer": bool(integer), "integral_point": integral_point,
            "integral_objective": integral_objective,
            # Which variables are discrete, by name. `integer: true` says a
            # discrete part exists; this says WHICH, so a reader of the
            # certificate alone can tell a design from a relaxation.
            "kinds": kinds or {}, "target": target,
            # The objective in the sense that was ASKED, beside the one in
            # the frame the arithmetic uses. Optional, derived, and checked.
            "declared": _declared_values(sense, objective,
                                         integral_objective),
            # Named regions the design was asked to respect, each with what
            # the solution actually does to it and what it cost. An OPTIONAL
            # field, which the frozen schema allows: a reader that does not
            # know about loads verifies the certificate exactly as before.
            "loads": loads or [],
    }
    # Which solver found the point the exact route started from. OPTIONAL and
    # descriptive: it changes nothing that is checked, but on a degenerate
    # program HiGHS and CBC return different optimal vertices, so two correct
    # certificates of the same optimum can differ -- and this says why.
    if backend is not None:
        payload["backend"] = backend
    # Which optimal dual, when a direction chose it: the second LP that
    # proves `d.y` maximal over the optimal duals, as its own certificate.
    if dual_selection is not None:
        payload["dual_selection"] = dual_selection
    # What the rows are, when they came from a graph: `verify` checks the
    # matrix against it, so a row that is not the clique it claims is caught
    # in the certificate and not only in the spec that made it.
    if meaning is not None:
        payload["map"] = meaning
    return Certificate(
        kind="lp_dual",
        solver_free=True,
        payload=payload,
        note_key="cert.note.lp_dual.exact" if is_exact else "cert.note.lp_dual.float",
    )


def parametric_family_certificate(parameters, box, sense, objective,
                                  constraints, free, region, claim, pieces,
                                  cover, title="") -> Certificate:
    """The program is FEASIBLE at every parameter in the box: on each piece a
    witness `N / D` from its basis, and the pieces the leaves of a tree of
    box cuts and frontier cuts -- so they cover the box by construction."""
    return Certificate(
        kind="parametric_family", solver_free=True,
        payload={"parameters": list(parameters), "box": box, "sense": sense,
                 "objective": objective, "constraints": constraints,
                 "free": list(free or []), "region": region, "claim": claim,
                 "pieces": pieces, "cover": cover, "title": title},
        note_key="cert.note.parametric_family",
    )


def cegis_none_certificate(smt2, implementation_vars, inputs, helpers,
                           counterexamples) -> Certificate:
    """NO implementation satisfies the contract: the implementation's
    constraints, with `behavior IMPLIES correctness` instantiated at each
    counterexample (fresh helpers each time), are unsatisfiable. Each
    instance is a consequence of `forall input . behavior => exists helper .
    correctness`, so no candidate meets them all."""
    return Certificate(
        kind="cegis_none",
        solver_free=False,
        payload={"smt2": smt2, "implementation_vars": implementation_vars,
                 "inputs": inputs, "helpers": helpers,
                 "counterexamples": counterexamples},
        note_key="cert.note.cegis_none",
    )


def cegis_certificate(impl, counterexamples, smt2, iterations,
                      helpers=None, helper_witnesses=None) -> Certificate:
    payload = {
        "implementation": impl,
        "counterexamples": counterexamples,
        "smt2": smt2,
        "iterations": iterations,
    }
    if helpers:
        # Optional: the existential helpers, by name and sort, so `verify`
        # quantifies them the way the contract does.
        payload["helpers"] = helpers
    if helper_witnesses:
        # Optional (0.40): helper values, each `{name: [sort, value]}`, such
        # that every input of the domain is saved by one of them -- the
        # strategy, written down. `verify` checks it with one quantifier-free
        # query, and falls back to the quantified one if it does not close.
        payload["helper_witnesses"] = helper_witnesses
    return Certificate(kind="cegis", solver_free=False, payload=payload,
                       note_key="cert.note.cegis")


def synth_optimum_certificate(found, below, base_smt2, value_smt2, sense,
                              value) -> Certificate:
    """The best candidate within the template: `found` (a `cegis`) works and
    has the value; `below` (a `cegis_none`) shows no candidate with a better
    one -- its implementation constraints are the base ones and the bound."""
    return Certificate(
        kind="synth_optimum", solver_free=False,
        payload={"found": found, "below": below, "base_smt2": base_smt2,
                 "value_smt2": value_smt2, "sense": sense, "value": value},
        note_key="cert.note.synth_optimum")


def cnf_model_certificate(dimacs: str, true_vars) -> Certificate:
    return Certificate(
        kind="cnf_model",
        solver_free=True,
        payload={"dimacs": dimacs, "true_vars": sorted(true_vars)},
        note_key="cert.note.cnf_model",
    )


def drat_certificate(dimacs: str, proof: list, nvars: int, nclauses: int) -> Certificate:
    return Certificate(
        kind="drat",
        solver_free=True,
        payload={"dimacs": dimacs, "proof": proof,
                 "nvars": nvars, "nclauses": nclauses},
        note_key="cert.note.drat",
    )


def shrink_graph_certificate(spec_path, spec_sha256, original, minimal,
                             filters, blocked, steps) -> Certificate:
    return Certificate(
        kind="shrink_graph",
        solver_free=True,
        payload={"spec_path": str(spec_path), "spec_sha256": spec_sha256,
                 "original": original, "minimal": minimal, "filters": filters,
                 "blocked": blocked, "steps": steps},
        note_key="cert.note.shrink_graph",
    )


def mus_certificate(nvars, original, mus_indices, mus, proof,
                    witnesses, var_names) -> Certificate:
    return Certificate(
        kind="mus",
        solver_free=True,
        payload={"nvars": nvars, "original": original, "mus_indices": mus_indices,
                 "mus": mus, "proof": proof, "witnesses": witnesses,
                 "var_names": var_names},
        note_key="cert.note.mus",
    )


def bisect_certificate(direction, integer, tol, good_t, bad_t,
                       good_cert, bad_cert, evaluations, good_instance=None,
                       bad_instance=None) -> Certificate:
    free = all(c is not None and c.get("solver_free", False)
               for c in (good_cert, bad_cert))
    return Certificate(
        kind="bisect",
        solver_free=free,
        payload={"direction": direction, "integer": integer, "tol": tol,
                 "good_t": good_t, "bad_t": bad_t,
                 "good_cert": good_cert, "bad_cert": bad_cert,
                 "evaluations": evaluations,
                 # What each end ASKED, so its certificate is tied to it.
                 **({"good_instance": good_instance}
                    if good_instance is not None else {}),
                 **({"bad_instance": bad_instance}
                    if bad_instance is not None else {})},
        note_key="cert.note.bisect",
    )


def sweep_certificate(n, filters, family_g6, entries, mode, counts,
                      values=None, stats=None, outcomes="",
                      orbits=None, labelled=0, by_orbit=False,
                      spot_checks=None, evaluated=0) -> Certificate:
    """The examined family, the VERDICT VECTOR, and whatever certificates the
    predicate supplied.

    Three things, and they establish three different amounts. The family and
    its hash say which objects were looked at. The verdict vector says what
    the predicate answered for each, and lets a later run confirm it answers
    the same -- reproducible, not certified. Only the third part, a
    certificate per evaluation, establishes the answers themselves without
    trusting the predicate.

    `evaluations` and `certified` are counted over the WHOLE sweep, not over
    the stored entries. A passing sweep stores no entries, and reporting
    "0 of 0 certified" for eleven thousand unchecked evaluations is how a
    certificate ends up claiming more than it holds.
    """
    h = hashlib.sha256("\n".join(sorted(family_g6)).encode()).hexdigest()
    certified = sum(1 for e in entries if e.get("cert"))
    free = all(e["cert"].get("solver_free") for e in entries if e.get("cert"))
    evaluations = counts.get("examined", len(family_g6))
    return Certificate(
        kind="sweep",
        solver_free=bool(free),
        payload={"n": n, "filters": filters, "family_sha256": h,
                 "family_count": len(family_g6), "family_graph6": family_g6,
                 "entries": entries, "mode": mode, "counts": counts,
                 "values": values or [], "stats": stats,
                 "evaluations": evaluations, "certified": certified,
                 "outcomes": outcomes,
                 "outcomes_sha256": outcomes_digest(outcomes) if outcomes else "",
                 "orbits": orbits, "labelled": labelled,
                 "by_orbit": by_orbit, "spot_checks": spot_checks,
                 "evaluated": evaluated},
        note_key="cert.note.sweep",
        note_args={"certified": certified, "total": evaluations},
    )


def synth_proved_certificate(candidate, synth_cert, universal_cert) -> Certificate:
    """Los dos pasos juntos: se encontro acotado, se demostro universal.

    Separados dicen cosas distintas y conviene que se vea: el primero es un
    DESCUBRIMIENTO sobre un dominio acotado, el segundo una PRUEBA simbolica
    del candidato. Solo el segundo es un teorema.
    """
    free = all(c is not None and c.get("solver_free", False)
               for c in (synth_cert, universal_cert))
    return Certificate(
        kind="synth_proved",
        solver_free=free,
        payload={"candidate": candidate, "synth": synth_cert,
                 "universal": universal_cert},
        note_key="cert.note.synth_proved",
    )


def domain_sweep_certificate(ids, entries, mode, counts, values=None,
                             stats=None, title="", outcomes="",
                             orbits=None, labelled=0, by_orbit=False,
                             spot_checks=None, evaluated=0) -> Certificate:
    """Same contract as `sweep`, for a domain the spec defines itself.

    Including the same three levels: the domain and its hash, the verdict
    vector that makes the run replayable, and the per-evaluation certificates
    that would make it certified.
    """
    h = hashlib.sha256(chr(10).join(sorted(ids)).encode()).hexdigest()
    free = all(e["cert"].get("solver_free") for e in entries if e.get("cert"))
    certified = sum(1 for e in entries if e.get("cert"))
    evaluations = counts.get("examined", len(ids))
    return Certificate(
        kind="domain_sweep", solver_free=bool(free),
        payload={"title": title, "ids": ids, "ids_sha256": h,
                 "count": len(ids), "entries": entries, "mode": mode,
                 "counts": counts, "values": values or [], "stats": stats,
                 "evaluations": evaluations, "certified": certified,
                 "outcomes": outcomes,
                 "outcomes_sha256": outcomes_digest(outcomes) if outcomes else "",
                 "orbits": orbits, "labelled": labelled,
                 "by_orbit": by_orbit, "spot_checks": spot_checks,
                 "evaluated": evaluated},
        note_key="cert.note.domain_sweep",
    )


def sweep_range_certificate(entries, first_failure, stopped_early,
                            vacuous=None) -> Certificate:
    """One sub-certificate per size. The answer to "from which n does it fail?"

    Each n is verified on its own; what this adds is the ORDER and the claim
    that nothing failed below `first_failure`. With --stop-on-first the sizes
    above it were never run, and that is recorded.
    """
    free = all(e["cert"].get("solver_free") for e in entries if e.get("cert"))
    return Certificate(
        kind="sweep_range", solver_free=bool(free),
        payload={"entries": entries, "first_failure": first_failure,
                 "stopped_early": stopped_early,
                 "sizes": [e["n"] for e in entries],
                 # The sizes whose family is EMPTY, so the statement holds
                 # there by vacuity. Optional, and recomputed by `verify`
                 # from each size's own family.
                 "vacuous": list(vacuous or [])},
        note_key="cert.note.sweep_range",
    )


def core_matrix_certificate(hypotheses, goals, table, subcerts,
                            inconclusive) -> Certificate:
    """One core per goal plus the table they induce."""
    return Certificate(
        kind="core_matrix", solver_free=False,
        payload={"hypotheses": hypotheses, "goals": goals, "table": table,
                 "cores": subcerts, "inconclusive": inconclusive},
        note_key="cert.note.core_matrix",
    )


def shrink_domain_certificate(spec_path, spec_sha256, original, minimal,
                              trace, blocked, steps) -> Certificate:
    """The descent, recorded as indices so it can be replayed exactly."""
    return Certificate(
        kind="shrink_domain", solver_free=True,
        payload={"spec_path": str(spec_path), "spec_sha256": spec_sha256,
                 "original": original, "minimal": minimal, "trace": trace,
                 "blocked": blocked, "steps": steps},
        note_key="cert.note.shrink_domain",
    )


def farkas_certificate(rows, multipliers, constant, strict, nonlinear,
                       base_rows, sorts=None, vacuous=False,
                       derived=None, spec_path="") -> Certificate:
    """Non-negative multipliers that close the system. Checked by arithmetic.

    This is what `linarith` emits, and what `nlinarith` emits once its
    preprocessing rows are counted as hypotheses of their own.
    """
    return Certificate(
        kind="farkas", solver_free=True,
        payload={"rows": rows, "multipliers": multipliers,
                 "constant": constant, "strict": strict,
                 "nonlinear": nonlinear, "base_rows": base_rows,
                 "sorts": sorts or {}, "vacuous": bool(vacuous),
                 "derived": derived or {}, "spec_path": str(spec_path)},
        note_key="cert.note.farkas",
    )



def proof_certificate(theorem_smt2, assumptions, assumptions_smt2, lemmas,
                      step, used, unused, vacuous=False, title="",
                      subject=None, crossings=None) -> Certificate:
    """A proof assembled from lemmas, each with its own certificate.

    What this adds over a pile of certificates in a directory is the LINK: for
    every lemma discharged here, the certificate records that the statement
    used downstream is entailed by what that lemma's certificate actually
    establishes. That is the join a human makes silently, and it is where
    assembled proofs break -- a lemma proved under one hypothesis and then
    used under another.

    Lemmas supplied as an existing certificate are BRIDGES: verified on their
    own, but the step from "these 156 graphs all satisfy P" to a first-order
    formula is a modelling decision no checker can make. They are listed by
    name and reported on every verification.

    And a lemma may be about a DIFFERENT OBJECT from the theorem -- a cone
    where the theorem is about a ring, a graph where it is about a monoid.
    That crossing is where a fact about a computation becomes a fact about the
    mathematics, and it is the step two users independently reported as the
    real risk. certo does not check the map: it requires that one be NAMED,
    records every crossing, and repeats them on each verification. Declaring
    no subjects keeps the old behaviour, because a proof that never mentions
    objects has no levels to cross.
    """
    bridges = [l["name"] for l in lemmas if not l.get("derived")]
    payload = {"title": title, "theorem_smt2": theorem_smt2,
               "assumptions": assumptions,
               "assumptions_smt2": assumptions_smt2,
               "lemmas": lemmas, "step": step,
               "used": used, "unused": unused, "bridges": bridges,
               "vacuous": bool(vacuous)}
    if subject:
        payload["subject"] = list(subject)
    if crossings:
        payload["crossings"] = crossings
    return Certificate(
        kind="proof", solver_free=False, payload=payload,
        note_key="cert.note.proof",
    )



def ball_certificate(describe, backend, prec, lo, hi, claim, spec_path="",
                     spec_sha256="", title="") -> Certificate:
    """A rigorous enclosure, and the claim it settles.

    The enclosure travels as EXACT rationals, so the half that matters -- does
    this interval settle the inequality -- is decided by comparing fractions,
    with no library involved at all. Reproducing the interval needs the spec
    and the same backend, and that half is checked separately and reported
    separately, because it is the half that can go stale.
    """
    return Certificate(
        kind="ball", solver_free=True,
        payload={"describe": describe, "backend": backend, "prec": prec,
                 "lo": str(lo), "hi": str(hi), "claim": list(claim) if claim else None,
                 "spec_path": str(spec_path), "spec_sha256": spec_sha256,
                 "title": title},
        note_key="cert.note.ball",
    )



def induction_certificate(k0, base_upto, step_from, base, step, step_smt2,
                          conclusion, bridge="", title="", k=None) -> Certificate:
    """The induction schema, applied, with both halves attached.

    The schema itself is not a solver result and is not pretending to be one.
    What travels is: a certificate per base case, a certificate for the step
    proved with the index FREE, and the two numbers that decide whether the
    chain actually joins up. Those numbers are the part a write-up gets wrong
    and a pile of certificates cannot expose.
    """
    return Certificate(
        kind="induction", solver_free=False,
        payload={"k0": k0, "base_upto": base_upto, "step_from": step_from,
                 "base": base, "step": step, "step_smt2": step_smt2,
                 "conclusion": conclusion, "bridge": bridge, "title": title,
                 # The induction variable, so `verify` can rebuild the step
                 # the chain needs from the step's own goal.
                 **({"k": k} if k is not None else {})},
        note_key="cert.note.induction",
    )



def orbit_witnesses_certificate(sweep_cert, witnesses, labelled,
                                title="") -> Certificate:
    """A refuted sweep, quotiented, and one minimal witness per orbit.

    The three steps a combinatorial refutation actually wants -- how many
    counterexamples there are, how many objects that really is, and what the
    smallest version of each looks like -- travel as one artefact instead of
    three files someone has to line up by hand.

    Nothing new is proved here: each part carries its own certificate and
    verification cascades into all of them. What this adds is that they are
    about THE SAME RUN, which a directory of certificates cannot say.
    """
    return Certificate(
        kind="orbit_witnesses", solver_free=False,
        payload={"title": title, "sweep": sweep_cert, "witnesses": witnesses,
                 "labelled": labelled, "orbits": len(witnesses)},
        note_key="cert.note.orbit_witnesses",
    )



def ideal_certificate(variables, equations, claim, cofactors, inconsistent,
                      title="") -> Certificate:
    """`f = sum h_i g_i`, with the cofactors attached.

    Finding them is a Groebner basis computation; checking them is expanding a
    product. That gap is the whole reason this travels as a certificate rather
    than as "the algebra system agreed".

    With `claim` absent the left-hand side is 1, and the certificate refutes
    the system outright -- over the complex numbers, hence over everything
    smaller. It does NOT say a real solution exists when it fails.
    """
    return Certificate(
        kind="ideal", solver_free=True,
        payload={"variables": list(variables), "equations": equations,
                 "claim": claim, "cofactors": cofactors,
                 "inconsistent": bool(inconsistent), "title": title},
        note_key="cert.note.ideal",
    )


def sat_optimum_certificate(problem, universe, candidates, k, chosen, bound,
                            proof) -> Certificate:
    """The optimum of a cover, partition or packing: `chosen` attains `k`
    (counted), and a DRUP proof refutes the encoding of the bound beyond it
    (at most `k - 1` parts, or at least `k + 1`)."""
    from .satopt import ENCODING

    return Certificate(
        kind="sat_optimum", solver_free=True,
        payload={"problem": problem, "universe": universe,
                 "candidates": candidates, "optimum": k, "chosen": chosen,
                 "bound": bound, "encoding": ENCODING, "proof": proof},
        note_key="cert.note.sat_optimum",
    )


def propositional_refutation_certificate(core_smt2, names, dropped, proof,
                                         nvars, nclauses, citations=None) -> Certificate:
    """A Boolean core and a DRUP proof refuting its encoding (`boolenc`):
    `verify` encodes the core again and checks the proof by unit propagation
    -- no solver."""
    from .boolenc import ENCODING

    import z3

    from . import z3util

    # Each name WITH its formula: a list of names beside a list of formulas
    # can be reordered without either changing, and a reader would quote a
    # hypothesis for another's role.
    fs = list(z3.parse_smt2_string(core_smt2))
    pairs = [[n, z3util.smt2(f)] for n, f in zip(names, fs)]
    payload = {"core_smt2": core_smt2, "names": names, "core": pairs,
               "dropped": dropped, "encoding": ENCODING, "proof": proof,
               "nvars": nvars, "nclauses": nclauses}
    if citations:
        payload["citations"] = dict(citations)
    return Certificate(kind="propositional_refutation", solver_free=True,
                       payload=payload,
                       note_key="cert.note.propositional_refutation")


def recurrence_table_certificate(universe, candidates, exact, table, minimum,
                                 chosen, problem=None) -> Certificate:
    """The minimum number of candidates covering (or partitioning) the
    universe, with the whole recurrence table over masks as its proof."""
    return Certificate(
        kind="recurrence_table",
        solver_free=True,
        payload=dict({"universe": universe, "candidates": candidates,
                      "exact": bool(exact), "chosen": chosen,
                      "table": [[format(M, "x"), v, j] for M, (v, j) in sorted(table.items())]},
                     # A PACKING keeps its maximum under its own name; the
                     # field is optional, and a table without it is a cover's.
                     **({"problem": "packing", "maximum": minimum}
                        if problem == "packing" else {"minimum": minimum})),
        note_key="cert.note.recurrence_table",
    )


def repair_refusal_certificate(universe, cliques, repair, step, problems) -> Certificate:
    """A change of a partition that is NOT admissible, and why: the step
    that fails and its problems -- an edge taken from an owner not withdrawn,
    a frozen owner touched, a balance that is not the real one. `verify`
    re-runs the same check and requires the same refusal."""
    return Certificate(
        kind="repair_refusal",
        solver_free=True,
        payload={"universe": universe, "cliques": bool(cliques),
                 "repair": repair, "step": step, "problems": problems},
        note_key="cert.note.repair_refusal",
    )


def cover_certificate(universe, parts, exact, cliques, multiplicities,
                      part_report=None, max_size=None, title="") -> Certificate:
    """Every element of the universe in exactly one part, and how many parts.

    Checking it is counting, which is why the whole universe and the parts
    travel: a certificate that recorded only the verdict would need whatever
    produced it to still exist, and the point is that it does not.

    `exact` records WHICH claim was made. An at-least cover is a weaker and
    perfectly reasonable thing to certify, and a reader who assumed the
    stronger one would be wrong in the direction that matters.
    """
    return Certificate(
        kind="exact_cover", solver_free=True,
        payload={"universe": universe, "parts": parts,
                 "exact": bool(exact), "cliques": bool(cliques),
                 "multiplicities": multiplicities,
                 "part_report": part_report or [],
                 "max_size": max_size, "size": len(parts), "title": title},
        note_key="cert.note.exact_cover",
    )


def cover_refusal_certificate(universe, parts, exact, found, title="") -> Certificate:
    """These parts are NOT a cover of this universe, and which elements say
    so: in no part, in more than one, or not in the universe."""
    return Certificate(
        kind="cover_refusal", solver_free=True,
        payload={"universe": universe, "parts": parts, "exact": bool(exact),
                 "problems": _cover_problems(found, parts, exact),
                 "title": title},
        note_key="cert.note.cover_refusal")


def _cover_problems(found, parts, exact) -> dict:
    """`cover.check`'s findings as a certificate lists them; a doubled element
    with the parts it is in, which is what anyone looks at first."""
    from .cover import _key

    text = lambda k: list(k) if isinstance(k, tuple) else k  # noqa: E731
    holders = {}
    for i, part in enumerate(parts):
        for e in part:
            holders.setdefault(_key(e), []).append(i)
    return {"foreign": [[i, text(k)] for i, k in found["foreign"]],
            "missed": [text(k) for k in found["missed"]],
            "doubled": [[text(k), holders[k]] for k in found["doubled"]]
            if exact else []}


def weighted_assignment_certificate(payload) -> Certificate:
    """An assignment and the potentials that show none weighs more."""
    return Certificate(kind="weighted_assignment", solver_free=True,
                       payload=payload, note_key="cert.note.weighted_assignment")


def first_entry_certificate(index, prefix, threshold, direction, strict,
                            step_bound=None, window=None,
                            title="") -> Certificate:
    """`k` is the FIRST index where the sequence crosses, and how far it lands.

    Two claims, and the second carries the weight: it crosses at `k`, and it
    had not crossed at any `j < k`. The payload is `a_0 .. a_k` and nothing
    past it, because nothing past it is part of either claim.

    `window` is what a step bound buys: the step before the crossing was on
    the near side, so the crossing overshoots by at most `delta`. Only the
    last step is used for it, and `delta` is re-checked against every step of
    the prefix -- a bound that fails earlier is a bound somebody got wrong.
    """
    payload = {"index": index, "prefix": prefix, "threshold": threshold,
               "direction": direction, "strict": bool(strict), "title": title}
    if step_bound is not None:
        payload["step_bound"] = step_bound
    if window is not None:
        payload["window"] = window
    return Certificate(
        kind="first_entry", solver_free=True, payload=payload,
        note_key="cert.note.first_entry",
    )


def first_moment_certificate(terms, expectation, threshold, relation, counts,
                             concludes, masses=None, title="") -> Certificate:
    """`E[X] < 1`, in exact rationals, and the existence it buys.

    The probabilistic method in one line, and the line is a sum of rationals.
    Done in floating point, `0.9999999` and `1.0000001` have both been written
    down as "less than one"; done here, the sum is re-added on verification
    and compared exactly.

    What the certificate carries is every term, so the sum is re-derivable
    rather than asserted. `concludes` records whether the EXISTENCE statement
    was drawn -- which needs the quantity to be a count, non-negative and
    integer-valued, and the threshold to be one. A mean below one for a
    quantity that could be one half everywhere puts no outcome at zero.
    """
    payload = {"terms": terms, "expectation": expectation,
               "threshold": threshold, "relation": relation,
               "counts": bool(counts), "concludes": bool(concludes),
               "title": title}
    # `masses` present IS what makes this a tails certificate. A separate
    # flag would be a second source of truth, and turning it off would drop
    # the mass check while the rest still verified.
    if masses is not None:
        payload["masses"] = masses
    return Certificate(
        kind="first_moment", solver_free=True, payload=payload,
        note_key="cert.note.first_moment",
    )


def symmetry_reduction_certificate(sense, generators, orbits, system,
                                   quotient, title="") -> Certificate:
    """The quotient program has the same optimum, and here is why.

    "Averaging over the automorphism group, an optimal solution may be assumed
    constant on each orbit" is the sentence, and it is a bridge in every
    write-up that uses it. Its three hypotheses are finite:

        the action permutes the variables
        the constraint set is invariant under every generator
        the objective is invariant

    With those, the feasible region is convex and every image of a feasible
    point is feasible, so the average over the group is feasible; the
    objective is invariant and linear, so the average has the same value; and
    the average is constant on orbits. So an optimal solution constant on
    orbits exists, and the quotient loses nothing.

    Both the original system and the quotient travel, so verification rebuilds
    the quotient rather than believing it -- the same reason a branch-and-bound
    node derives its own linear program.
    """
    return Certificate(
        kind="symmetry_reduction", solver_free=True,
        payload={"sense": sense, "generators": generators, "orbits": orbits,
                 "system": system, "quotient": quotient, "title": title},
        note_key="cert.note.symmetry_reduction",
    )


def parametric_symmetry_certificate(payload, title="") -> Certificate:
    """The symbolic quotient of a family, and the window that tests it.

    TWO LEVELS, and the certificate keeps them apart because they are not the
    same claim.

    SYMBOLIC, wherever the declaration holds: which orbits the quotient has,
    which rows, with what coefficients, and which regimes the row conditions
    cut parameter space into. The objective is the sum of the multiplicities,
    which is what substituting one variable per orbit does -- so it is derived
    here rather than declared, and cannot disagree with them.

    PER INSTANCE, on a finite window: that the declared group really has these
    orbits, that they really have these sizes, and that the quotient the
    averaging argument produces really is the symbolic one evaluated there.

    The second does not become the first by adding points. What it does is
    make the first FALSIFIABLE -- a multiplicity that is wrong, a condition
    off by one, a regime boundary in the wrong place, each shows up as a
    disagreement at some parameter value. The step from the window to the
    region is the multiplicity polynomials' assertion, and `verify` says so
    every time rather than letting it pass as proved.
    """
    out = dict(payload)
    out["title"] = title
    return Certificate(
        kind="parametric_symmetry", solver_free=True, payload=out,
        note_key="cert.note.parametric_symmetry",
    )


def linear_system_certificate(payload, title="") -> Certificate:
    """`A x = b`, and whatever makes the answer checkable.

    The certificate for a solved system is almost embarrassing: it is `x`, and
    checking it is one matrix-vector product. That IS the point -- a number
    from a numerical library is a number to be trusted, while `x` with `A` and
    `b` beside it is a number to be multiplied.

    THE SYSTEM TRAVELS WITH THE ANSWER, so re-checking is against the system
    that was stated rather than the one somebody remembers stating. A solution
    to a slightly different matrix is the failure mode here, and without the
    matrix in the payload it is invisible.

    UNSOLVABLE IS CERTIFIED TOO: `y` with `y.A = 0` and `y.b != 0` turns a
    negative result into two more products. An unsolvable system reported with
    nothing behind it is a claim, not an answer.

    WHAT IT DOES NOT SAY -- and `verify` repeats it every time -- is that the
    solution is NON-NEGATIVE, or over the rationals that it is INTEGRAL. Those
    are different questions, and letting a solved system stand in for either
    is the substitution the warning exists to prevent.
    """
    out = dict(payload)
    out["title"] = title
    return Certificate(
        kind="linear_system", solver_free=True, payload=out,
        note_key="cert.note.linear_system",
    )


def equitable_quotient_certificate(payload, title="") -> Certificate:
    """Two programs with the same attainable values, and why.

    The claim is an EQUIVALENCE, not an agreement between two computed optima.
    `Proj(x)_j = sum over the class of x_C` sends a feasible physical point to
    a feasible quotient point of the same value; `Lift(z)_C = z_j / M_j` sends
    one back; and `Proj(Lift(z)) = z`. Equality of optima follows, and no
    duality is needed to get it.

    WHAT MAKES THE MAPS WORK is regularity in both directions, and the two are
    different quantities that are easy to confuse:

        H_ij   one resource of class i is used by this much of object class j
        B_ij   one object of class j uses this much of resource class i

    Lifting needs H -- every physical row must see the same load -- and the
    quotient's own matrix needs B. Using one where the other belongs builds a
    quotient that is simply wrong, and no comparison of optima inside the
    reduced world catches it. The double count `N_i H_ij = M_j B_ij` ties them
    and travels as a check rather than as a remark.

    WHAT IS NOT CLAIMED: INTEGRALITY. The equivalence is between the
    fractional programs. An integer orbit mass need not lift to integer
    objects, so this is never evidence about an integer program.
    """
    out = dict(payload)
    out["title"] = title
    return Certificate(
        kind="equitable_quotient", solver_free=True, payload=out,
        note_key="cert.note.equitable_quotient",
    )


def toric_cone_certificate(payload, title="") -> Certificate:
    """The local data of a cone, computed rather than assumed.

    An audit of the crepant criterion, written before this existed, took
    `discrepancy == height - 1` and `multiplicity == height` as HYPOTHESES.
    They are the step where a cone becomes a number, and nothing was computing
    them from a cone. Here the generators go in and the numbers come out:
    primitivity, the index of the sublattice, the height functional found by
    an exact solve, and a discrepancy per ray.

    THE LATTICE IS PART OF EVERY ANSWER. The same cell is multiplicity 16 in
    `Z^4` and 1 in the lattice its generators are primitive in, so the payload
    records which one the number is about. Reading a multiplicity without its
    lattice is reading half a sentence.

    WHAT IT DOES NOT SAY: that multiplicity one gives a smooth chart, that
    discrepancy zero gives a crepant modification, that a fibre is SNC or
    reduced. Those are theorems about varieties. certo hands over what they
    consume and stops.
    """
    out = dict(payload)
    out["title"] = title
    return Certificate(
        kind="toric_cone", solver_free=True, payload=out,
        note_key="cert.note.toric_cone",
    )


def capacity_profile_certificate(payload, title="") -> Certificate:
    """A FUNCTION, certified: how an optimum responds to one capacity.

    Every other kind here settles a number or a yes. This settles `f` on a
    whole interval -- concave, piecewise affine, with breakpoints -- from
    finite data, and the reason that is possible is worth carrying next to the
    payload:

      * a dual's feasibility is `A^T y >= c`, which never mentions a capacity,
        so ONE dual bounds every `t` in its segment at once;
      * two sources at a segment's ends attain the whole segment, because
        interpolating them is feasible at the interpolated capacity and its
        value is the interpolation;
      * sorted segments sharing endpoints tile the domain.

    Bound plus attainment plus coverage is equality on `[lo, hi]`.

    IT IS A STATEMENT ABOUT ITS COLUMN SET. Not that the columns are all the
    columns, nor that the rows mean what they are called. If they came from a
    graph, that translation is a separate obligation.
    """
    out = dict(payload)
    out["title"] = title
    return Certificate(
        kind="capacity_profile", solver_free=True, payload=out,
        note_key="cert.note.capacity_profile",
    )


def clique_lp_certificate(out, title="") -> Certificate:
    """An LP over every clique of a graph: the generated support, the exact
    dual of the edge rows, and the pricing search that shows no clique
    outside the support has positive reduced cost. Weak duality does the
    rest; the verifier reruns the search rather than believing it."""
    g = out["graph"]
    pr = out["pricing"]
    payload = {
        "problem": out["problem"],
        "vertices": list(g.labels),
        "edges": [[g.labels[i], g.labels[j]] for i, j in g.edges],
        "min_size": out["min_size"],
        "weight": {"edges": str(out["alpha"]), "vertices": str(out["beta"]),
                   "constant": str(out["gamma"])},
        "rhs": [str(r) for r in out["rhs"]],
        "columns": [{"clique": [g.labels[i] for i in Q], "x": str(x)}
                    for Q, x in out["support"]],
        "dual": [str(v) for v in out["z"]],
        "objective": str(out["objective"]),
        "pricing": {"max_reduced": (None if pr["best"] is None
                                    else str(pr["best"])),
                    "argmax": (None if pr["argmax"] is None
                               else [g.labels[i] for i in pr["argmax"]]),
                    "nodes": pr["nodes"]},
        "rounds": out["rounds"], "generated": out["generated"],
        "title": title,
    }
    # Optional, so a family bounded by nothing reads as it always did.
    if out.get("max_size") is not None:
        payload["max_size"] = out["max_size"]
    return Certificate(kind="clique_lp", solver_free=True, payload=payload,
                       note_key="cert.note.clique_lp")


def construction_certificate(payload, solver_free=True) -> Certificate:
    """Steps over shared names, each with the data it was checked on;
    embedded certificates travel inside, so the file is checked anywhere."""
    return Certificate(kind="construction", solver_free=solver_free,
                       payload=payload, note_key="cert.note.construction")


def assignment_certificate(payload) -> Certificate:
    """An integral assignment and the Hall set that shows it is maximum."""
    return Certificate(kind="assignment", solver_free=True, payload=payload,
                       note_key="cert.note.assignment")


def state_closure_certificate(payload) -> Certificate:
    """Targets excluded round by round, or the states no move excludes."""
    return Certificate(kind="state_closure", solver_free=True, payload=payload,
                       note_key="cert.note.state_closure")


def pinned_value_certificate(payload) -> Certificate:
    """`cp_r(G)` between two certified bounds -- equal, or the range -- with
    both halves embedded and tied to one edge list."""
    return Certificate(kind="pinned_value", solver_free=True, payload=payload,
                       note_key="cert.note.pinned_value")


def polynomial_nonneg_certificate(payload) -> Certificate:
    """`poly >= 0` on a box (cut by a region): the Bernstein subdivision tree
    with any multipliers -- or, refuted, the point and its exact value."""
    return Certificate(kind="polynomial_nonneg", solver_free=True,
                       payload=payload, note_key="cert.note.polynomial_nonneg")


def bound_step_certificate(payload) -> Certificate:
    """A step between bounds: each substitution's monotonicity and range, and
    the final comparison, as `polynomial_nonneg` certificates of the exact
    rational functions the step implies -- recomputed and re-verified."""
    return Certificate(kind="bound_step", solver_free=True, payload=payload,
                       note_key="cert.note.bound_step")


def role_transport_certificate(payload) -> Certificate:
    """A permutation of the vertices that is an automorphism of the graph
    and maps each role onto its new one, with the declared properties on
    both sides. Checked by comparing edge sets -- no solver."""
    return Certificate(kind="role_transport", solver_free=True, payload=payload,
                       note_key="cert.note.role_transport")


def conditioned_cover_certificate(payload) -> Certificate:
    """A box tiled by leaves, each with its reason: an obligation that keeps
    its sign there, or a condition negative there. Bernstein coefficients,
    recomputed -- no solver."""
    return Certificate(kind="conditioned_cover", solver_free=True,
                       payload=payload, note_key="cert.note.conditioned_cover")


def atlas_certificate(payload) -> Certificate:
    """A domain covered by boxes, each with its own parametric certificate,
    and the one statement they make together. The pieces are embedded or
    referenced by path and digest; the covering is recomputed, not read."""
    return Certificate(kind="parametric_atlas", solver_free=True,
                       payload=payload, note_key="cert.note.parametric_atlas")


def clique_lp_farkas_certificate(out, title="") -> Certificate:
    """A partition over every allowed clique that CANNOT exist: the Farkas
    vector `y` on the edges, `r.y > 0`, and the pricing search showing no
    allowed clique has `sum y_e > 0`. The verifier reruns the search."""
    g = out["graph"]
    pr = out["pricing"]
    payload = {
        "problem": out["problem"],
        "vertices": list(g.labels),
        "edges": [[g.labels[i], g.labels[j]] for i, j in g.edges],
        "min_size": out["min_size"],
        # No weight: whether a partition EXISTS does not depend on what it
        # would cost, and a field nothing checks is not carried.
        "rhs": [str(r) for r in out["rhs"]],
        "farkas": [str(v) for v in out["farkas"]],
        "farkas_value": str(out["farkas_value"]),
        "pricing": {"max_reduced": (None if pr["best"] is None
                                    else str(pr["best"])),
                    "nodes": pr["nodes"]},
        "rounds": out["rounds"], "generated": out["generated"],
        "title": title,
    }
    if out.get("max_size") is not None:
        payload["max_size"] = out["max_size"]
    return Certificate(kind="clique_lp", solver_free=True, payload=payload,
                       note_key="cert.note.clique_lp")


def affine_semigroup_certificate(payload, title="") -> Certificate:
    """What is finite and checkable about `S = N.a_1 + ... + N.a_k`.

    THE GAP THIS FILLS. `toric_cone` answers questions about the RATIONAL
    cone. A semigroup is the lattice points you can actually reach by adding
    generators, and the difference between the two is exactly where normality
    lives: a point can be in the cone, and in the group, and still not be a
    non-negative integer combination of the generators.

    EVERY CLAIM CARRIES WHAT CHECKS IT. Membership carries coefficients.
    Absence from the cone carries a separating functional -- one vector and
    k+1 dot products, rather than a promise that a search was exhaustive.
    Absence from the SEMIGROUP carries the graded bound that made the search
    finite, so a verifier redoes it rather than believing it.

    WHAT IT NEVER SAYS IS THAT S IS NORMAL. A witness refutes normality and
    nothing here establishes it: that would mean deciding membership for every
    lattice point of the cone, which is what Normaliz is for. `normal` is null
    in the payload on purpose, so a reader of the certificate alone cannot
    mistake an absent witness for a proof.
    """
    out = dict(payload)
    out["title"] = title
    return Certificate(
        kind="affine_semigroup", solver_free=True, payload=out,
        note_key="cert.note.affine_semigroup",
    )


def range_certificate(payload, title="") -> Certificate:
    """The admissible interval of one variable, with the multipliers for each
    end.

    `check --hypotheses-only` exhibits a POINT of the regime. That answers
    whether it is inhabited and nothing else, and the question people have
    next is how far the variable may go. Both ends here are LP duals, so the
    payload carries the non-negative combination of hypotheses that yields the
    bound, and checking one is multiplying out and adding fractions.

    AN EMPTY REGIME IS ITS OWN ANSWER, not an infinite interval. Over an empty
    regime every direction is unbounded, and reading that as "the variable
    ranges over everything" is the permissive-looking mistake; the payload says
    `empty` and the interval prints as such.
    """
    out = dict(payload)
    out["title"] = title
    return Certificate(
        kind="variable_range", solver_free=True, payload=out,
        note_key="cert.note.variable_range",
    )


def dependency_cycle_certificate(payload, title="") -> Certificate:
    """A cycle in a parameter's own dependencies, and the class that closes it.

    The three lines that produce one never mention a cycle. Composing their
    growth CLASSES does, and the composition is finite: one walk of the chain
    and one comparison, both redone during verification.
    """
    out = dict(payload)
    out["title"] = title
    return Certificate(
        kind="dependency_cycle", solver_free=True, payload=out,
        note_key="cert.note.dependency_cycle",
    )


def lean_binding_certificate(payload, title="") -> Certificate:
    """What a certificate assumed, against what a declaration provides.

    Not solver-free: the entailment is a satisfiability question, and it is
    re-asked during verification rather than believed.
    """
    out = dict(payload)
    out["title"] = title
    return Certificate(
        kind="lean_binding", solver_free=False, payload=out,
        note_key="cert.note.lean_binding",
    )


def integer_matrix_certificate(question, matrix, result, title="") -> Certificate:
    """An exact answer about an integer matrix, with the transforms that
    make it checkable by multiplication instead of by elimination.

    `U . A = H` with `U . U_inv = I` says U is unimodular, so A and H have the
    same row lattice; H's shape then gives the rank, and its diagonal gives
    the determinant up to `det(U)`. That last sign is the only quantity not
    settled by a product of integers, and it does not need to be recomputed
    over Z: it is known to be +1 or -1, and those are distinct modulo any odd
    prime.

    Smith carries a second transform on the columns and a diagonal whose
    divisibility chain is checked, which is what makes the invariant factors
    -- and so the torsion of the quotient group -- a finite checkable fact.
    """
    payload = {"question": question, "matrix": matrix, "title": title}
    payload.update(result)
    return Certificate(
        kind="integer_matrix", solver_free=True, payload=payload,
        note_key="cert.note.integer_matrix",
    )


def symmetric_inertia_certificate(question, matrix, S, S_inv, D, witness=None,
                                  title="") -> Certificate:
    """The inertia of a symmetric rational matrix as a congruence: `S A S^T`
    is the diagonal `D`, and `S` times `S_inv` is the identity. Sylvester's
    law makes the signs of `D` the inertia of `A`; the verifier multiplies.
    `witness`, when there is one, is a vector with `x^T A x < 0`."""
    from .inertia import counts

    def ser(M):
        return [[str(x) for x in r] for r in M]

    c = counts(D)
    payload = {
        "question": question, "matrix": ser(matrix), "S": ser(S),
        "S_inv": ser(S_inv), "D": [str(x) for x in D],
        "n_plus": c["n_plus"], "n_minus": c["n_minus"], "n_zero": c["n_zero"],
        "rank": c["n_plus"] + c["n_minus"],
        "psd": c["n_minus"] == 0,
        "pd": c["n_minus"] == 0 and c["n_zero"] == 0,
        "witness": None if witness is None else [str(x) for x in witness],
        "title": title,
    }
    return Certificate(kind="symmetric_inertia", solver_free=True,
                       payload=payload, note_key="cert.note.symmetric_inertia")


def hypothesis_audit_certificate(rows, counts, goal_smt2, hypotheses_smt2,
                                 obligations=(), title="") -> Certificate:
    """Per hypothesis: needed and why, redundant, or not settled.

    `core` says which hypotheses an unsat core NEEDED, which catches a theorem
    stated with slack. This catches the opposite and more expensive mistake --
    a theorem stated TOO STRONGLY, formalised, and only then found to be about
    a smaller class than the paper claims.

    The WITNESS is the content of a `needed` verdict. It says not only that a
    hypothesis matters but HOW, which is what tells somebody whether they
    wrote the right one, and checking it is evaluation rather than search:
    substitute, and the kept hypotheses must hold while the goal must not.

    THE DOMAIN OBLIGATIONS travel with it. Division is total in SMT -- `n/0`
    is a value the solver invents -- so a hypothesis guarding a denominator
    would otherwise read `needed` for a counterexample that is about the
    solver rather than the theorem. Every divisor that could vanish is listed,
    every search is guarded by them, and a hypothesis whose only job was
    holding one up is reported as `domain`: not needed, because the claim does
    not become false, and emphatically not redundant, because removing it does
    not generalise the theorem, it makes the statement meaningless.

    WHAT IT DOES NOT SAY, repeated on every verification: that the hypothesis
    set is MINIMAL. Dropping them one at a time says nothing about dropping
    two, and a pair can be jointly redundant with neither redundant alone.
    """
    payload = {"rows": rows, "counts": counts, "goal_smt2": goal_smt2,
               "hypotheses_smt2": hypotheses_smt2, "title": title}
    if obligations:
        payload["obligations"] = list(obligations)
    return Certificate(
        kind="hypothesis_audit", solver_free=False, payload=payload,
        note_key="cert.note.hypothesis_audit",
    )


def ratio_bound_certificate(parameters, left, right, relation, difference,
                            region=None, title="") -> Certificate:
    """`f/g <= h/k` for every parameter at or above the floor. No solver.

    Clearing the denominators turns it into `h*g - f*k >= 0` on a ray, which
    is the same shift test the parametric bound uses. The step that can go
    wrong is the clearing: multiplying through preserves the direction only
    when both denominators are POSITIVE, so both are checked, and a
    denominator not shown positive is a refusal -- a negative one would flip
    the inequality and make this certificate exactly backwards.

    The difference travels so it can be re-expanded; the denominators travel
    so their positivity can be re-checked. Nothing here is taken on trust from
    the producer, including the arithmetic that built the difference.
    """
    payload = {"parameters": parameters, "left": list(left),
               "right": list(right), "relation": relation,
               "difference": difference, "title": title}
    if region:
        payload["region"] = region
    return Certificate(
        kind="ratio_bound", solver_free=True, payload=payload,
        note_key="cert.note.ratio_bound",
    )


def family_extremum_certificate(value, argmax, primal, dual, bounds, ids,
                                count, title="") -> Certificate:
    """`max over this family = V`. Two claims, and they are not symmetric.

    The winner ATTAINS `V`: an exact primal and dual whose values meet, so its
    optimum IS `V` rather than a bound on it. Every other item is BOUNDED by
    it: a feasible dual with `b.y <= V`, which is weak duality and much less
    work than solving. A dual does not have to be optimal to bound.

    NOTHING STORES AN LP. Each item's program is rebuilt from the spec and the
    item at verification time. Carrying one program per item would be both
    enormous and unchecked -- a dual for a different item's program would fit
    it perfectly, which is the hole a branch-and-bound tree had. So this needs
    the spec to verify, and says so when it does not have it.
    """
    return Certificate(
        kind="family_extremum", solver_free=False,
        payload={"sense": "max", "value": value, "argmax": argmax,
                 "primal": primal, "dual": dual, "bounds": bounds,
                 "ids": ids, "ids_sha256": _digest_of(ids), "count": count,
                 "title": title},
        note_key="cert.note.family_extremum",
    )


def _digest_of(ids) -> str:
    import hashlib

    h = hashlib.sha256()
    for i in ids:
        h.update(str(i).encode("utf-8"))
        h.update(b"\n")
    return h.hexdigest()


def integer_peak_certificate(parameters, variable, objective, argmax, value,
                             region=None, title="") -> Certificate:
    """No integer beats `argmax`, and `argmax` attains `value`. For every p.

    A concave quadratic `q(x) = A x^2 + B x + C` whose coefficients are
    polynomials in the parameters. Moving the origin to the claimed maximiser,
    an integer step `t` changes the objective by `A t^2 + q'(x*) t`, which is
    `<= 0` for every non-zero integer `t` exactly when

        A  <=  q'(x*)  <=  -A.

    So the certificate is `x*`, the coefficients, and those two polynomial
    inequalities -- checked by the same shift the parametric bound uses. No
    floor appears anywhere, which is the point: the floor of a parametric
    expression is not a polynomial and cannot be expanded, and this says the
    same thing without one.

    The bound is attained rather than merely valid, because `x*` is an integer
    -- which is why the certificate refuses a non-integral `argmax` instead of
    taking "it is an integer really" on trust.
    """
    # Everything else -- the leading coefficient, the derivative at `x*`, the
    # two step inequalities, the region multipliers -- is ONE expansion away
    # from these and is recomputed on every verification. Carrying a second
    # copy would put fields in the payload that nothing checks, and a field
    # nothing checks can say anything.
    payload = {"parameters": parameters, "variable": variable,
               "objective": objective, "argmax": argmax, "value": value,
               "title": title}
    if region:
        payload["region"] = region
    return Certificate(
        kind="integer_peak", solver_free=True, payload=payload,
        note_key="cert.note.integer_peak",
    )


def parametric_bound_certificate(parameters, variables, objective,
                                 constraints, dual, bound, rows,
                                 title="", sense="max",
                                 dual_poly=None, region=None, free=None,
                                 claim=None, primal=None, box=None,
                                 box_trees=None, pieces=None,
                                 split=None) -> Certificate:
    """A bound on `opt(p)` for every p at or above the given floor.

    Weak duality holds symbolically. For a packing -- `max c.x, A x <= b` --
    any `y >= 0` with `A(p)^T y >= c(p)` bounds the optimum from ABOVE. For a
    cover -- `min w.z, M z >= 1` -- any `y >= 0` with `M(p)^T y <= w(p)` bounds
    it from BELOW. Same certificate, one sign apart, and `sense` says which.

    So the whole certificate is `y`, the polynomial data, and -- per column --
    the residual after substituting `p = p0 + u`, whose coefficients are all
    non-negative. Checking it is reading signs off a list.

    `dual_poly` carries `y` exactly. It is a separate field because a cover's
    dual is a packing, which GROWS with the instance and so need not be
    constant; `dual` keeps the readable form, and a certificate written before
    this existed has only the readable form and is read the same way.

    `region` is SCOPE, not content. Each entry means `g(p) >= 0` on the
    instances the bound is claimed for, and nothing here proves it -- the same
    standing as the parameter floors, which also say which instances are meant.
    It exists because the shift test proves non-negativity on a BOX, and a
    branch cut out by a curve is not one. `verify` re-derives the multipliers'
    effect and repeats every declared condition in its warnings, because a
    certificate whose scope is only in the spec file is a certificate nobody
    can read on its own.

    The shift is SUFFICIENT and not necessary. A certificate exists only when
    it succeeds; when it does not, no certificate is emitted, because "this
    route did not work" is not a bound.
    """
    payload = {"parameters": parameters, "variables": list(variables),
               "objective": objective, "constraints": constraints,
               "dual": dual, "bound": bound, "rows": rows, "title": title}
    # Optional, and only written when they say something: the schema is frozen
    # and an old reader must still see exactly what it used to see.
    if sense != "max":
        payload["sense"] = sense
    if dual_poly is not None:
        payload["dual_poly"] = dual_poly
    if region:
        payload["region"] = region
    # 0.17, all optional: variables with no sign, a claimed target, and a
    # primal witness in place of a dual.
    if free:
        payload["free"] = list(free)
    if claim is not None:
        payload["claim"] = claim
    if primal is not None:
        payload["witness"] = "primal"
        payload["primal"] = primal
    if box is not None:
        payload["box"] = box
        if box_trees:
            payload["box_trees"] = box_trees
    if pieces is not None:
        # One dual per box: the leaves of `split` tile `box`, and each piece
        # is a whole parametric certificate on its own leaf.
        payload["witness"] = "pieces"
        payload["pieces"] = pieces
        payload["split"] = split
    return Certificate(
        kind="parametric_bound", solver_free=True, payload=payload,
        note_key=("cert.note.parametric_bound_min" if sense == "min"
                  else "cert.note.parametric_bound"),
    )


def resultant_certificate(variables, eliminated, f, g, resultant, A, B,
                          deg_f, deg_g, lead_f, lead_g, lead_f_constant,
                          lead_g_constant, title="") -> Certificate:
    """`Res(f, g) = A*f + B*g`, with the cofactors attached.

    Computing a resultant is a determinant over a polynomial ring; checking
    one is expanding two products and subtracting. That gap is the reason this
    travels as a certificate: a determinant nobody can check is a number
    somebody has to take on faith.

    `lead_f_constant` and `lead_g_constant` are not decoration. `Res = 0` is
    necessary for a common root always, and SUFFICIENT only over an
    algebraically closed field and only when the leading coefficients in the
    eliminated variable do not both vanish. When they can, the certificate
    still verifies and `verify` says what it no longer licenses.
    """
    return Certificate(
        kind="resultant", solver_free=True,
        payload={"variables": list(variables), "eliminated": eliminated,
                 "f": f, "g": g, "resultant": resultant, "A": A, "B": B,
                 "deg_f": deg_f, "deg_g": deg_g,
                 "lead_f": lead_f, "lead_g": lead_g,
                 "lead_f_constant": bool(lead_f_constant),
                 "lead_g_constant": bool(lead_g_constant),
                 "title": title},
        note_key="cert.note.resultant",
    )


def sos_certificate(variables, poly, terms, basis_size, denom,
                    title="", backend=None) -> Certificate:
    """`p = sum d_i q_i^2` in exact rationals.

    The Gram matrix was found in floating point and is not here: it was the
    search. What is here are rational coefficients and rational linear forms,
    and checking them is multiplying polynomials out.

    `backend` says WHICH search found it -- provenance of the proposal, an
    optional field older readers ignore. The certificate means the same thing
    whichever it was, because the check below is the same.
    """
    payload = {"variables": list(variables), "poly": poly, "terms": terms,
               "squares": len(terms), "basis_size": basis_size,
               "denominator": denom, "title": title}
    if backend is not None:
        payload["backend"] = backend
    return Certificate(
        kind="sos", solver_free=True, payload=payload,
        note_key="cert.note.sos",
    )


def number_certificate(kind, tree, title="") -> Certificate:
    """A Pratt primality tree, or a factorisation whose factors carry one.

    `n.is_prime()` is true, fast and unciteable. This is the same fact with
    the evidence attached, and the evidence is a handful of `pow(a, e, n)`.
    """
    return Certificate(
        kind="number", solver_free=True,
        payload={"question": kind, "tree": tree, "n": tree["n"],
                 "title": title},
        note_key="cert.note.number",
    )



def mixed_design_certificate(assignment, continuous, kinds, system, objective,
                             sense, discrete_gain, conditional, achieved,
                             residual_cert, relaxation_cert, bound, target,
                             globally_optimal, level="conditional_optimum",
                             skeleton_from="CBC", title="",
                             bounds=None) -> Certificate:
    """A discrete skeleton, the exact packing inside it, and what that reaches.

    Three numbers that are not the same number, kept apart on purpose:

      achieved     what this construction attains. Exact, and a genuine LOWER
                   bound on the true optimum, because the thing exists.
      conditional  the best the continuous part can do WITH THIS SKELETON,
                   from the residual LP's exact dual.
      bound        the relaxation over ALL skeletons: an UPPER bound.

    What is certified: the assignment is integral and in range, the full point
    satisfies every original constraint exactly, the residual LP really is the
    original problem with that assignment substituted, and its dual is exact.

    What is NOT certified, unless `achieved` meets `bound`: that this skeleton
    is the best one. The search was CBC and nothing here re-does it. For an
    existence proof that is the right amount to claim -- exhibiting a
    construction that reaches the target is the whole job.
    """
    return Certificate(
        kind="mixed_design", solver_free=True,
        payload={"assignment": assignment, "continuous": continuous,
                 "kinds": kinds, "system": system, "objective": objective,
                 "sense": sense, "discrete_gain": discrete_gain,
                 "conditional": conditional, "achieved": achieved,
                 "residual": residual_cert, "relaxation": relaxation_cert,
                 "bound": bound, "target": target,
                 "globally_optimal": bool(globally_optimal),
                 "level": level, "skeleton_from": skeleton_from,
                 "title": title,
                 # The variables' bounds, which the relaxation also has: the
                 # verifier rebuilds that relaxation from THIS payload.
                 **({"bounds": bounds} if bounds is not None else {})},
        note_key="cert.note.mixed_design",
    )



def gap_certificate(fractional, integral, mu, nu, gap, tight, level,
                    title="") -> Certificate:
    """The integrality gap of a packing, with both sides attached.

    `nu` against `mu*` used to be two runs someone subtracted afterwards --
    two artefacts, and two chances to line up the wrong pair. Here they travel
    together and verification checks they are about THE SAME packing, which a
    folder of certificates cannot say.

    `tight` names the resources carrying positive load in the fractional dual:
    the obstruction, in the language of the problem rather than of the LP.
    """
    return Certificate(
        kind="gap", solver_free=False,
        payload={"fractional": fractional, "integral": integral,
                 "mu": mu, "nu": nu, "gap": gap, "tight": tight,
                 "level": level, "title": title},
        note_key="cert.note.gap",
    )



def farkas_ray_certificate(A, b, y, names) -> Certificate:
    """`Ax <= b, x >= 0` has no solution, and here is why.

    A ray `y >= 0` with `A^T y >= 0` and `b.y < 0`. For any feasible x this
    gives `0 <= (A^T y).x = y.(Ax) <= y.b < 0`, so there is no feasible x.
    Checking it is three dot products in exact rationals -- no solver, and no
    trusting the one that said "infeasible".
    """
    return Certificate(
        kind="farkas_ray", solver_free=True,
        payload={"A": A, "b": b, "y": y, "names": names},
        note_key="cert.note.farkas_ray",
    )


def _tree_is_exact(nodes, incumbent_cert) -> bool:
    """Does every node close by arithmetic alone, and the incumbent with it?"""
    if not incumbent_cert or not incumbent_cert.get("solver_free"):
        return False
    for n in nodes:
        why = n.get("why")
        if why == "branch":
            continue
        if why == "infeasible":
            if not n.get("ray"):
                return False
            continue
        if n.get("dual") is None or n.get("bound") is None:
            return False
    return True


def branch_bound_certificate(incumbent, incumbent_cert, nodes, order, sense,
                             title="", original_sense=None,
                             original_optimum=None, system=None) -> Certificate:
    """The optimum, and the account of every design that was not taken.

    To say "no design does better" you have to account for all of them, and
    each one has to be accounted for BY SOMETHING ABOUT IT. Two halves, and
    the second is the one that is easy to lose:

      COVERAGE. A branching node's children are all present, checked node by
      node. A tree with a missing child is a proof that some designs were
      never looked at, and it reads exactly like a complete one.

      IDENTITY. Each node's linear program is DERIVED from the root system and
      that node's own fixings, and the dual it carries is checked against the
      derived program. It is not stored: a certificate for a node's relaxation
      is a valid certificate for some linear program and says nothing about
      which node it belongs to, so storing one lets a cheap subtree's
      certificate close an expensive subtree. A tree with two node
      certificates exchanged used to verify.

    `system` carries the root problem once, which is where the identity check
    gets its second operand -- and, incidentally, most of the size: what a
    node holds is its fixings, its bound and the two vectors that close it.

    A certificate written before `system` existed has nodes that cannot be
    tied to anything, and `verify` says so in a warning rather than quietly
    checking less than it appears to.
    """
    return Certificate(
        kind="branch_bound",
        # Every node closes by exact rational arithmetic over a system derived
        # from the root, and so does the incumbent. Computed, not declared:
        # a node that could not be closed exactly never reaches here.
        solver_free=bool(system) and _tree_is_exact(nodes, incumbent_cert),
        payload={"incumbent": incumbent, "incumbent_cert": incumbent_cert,
                 "nodes": nodes, "order": order, "sense": sense,
                 "system": system,
                 # Optional, which the frozen schema allows. `sense` is what
                 # was SEARCHED; these say what was ASKED, when the two differ
                 # because a minimisation was negated to get here.
                 "original_sense": original_sense or sense,
                 "original_optimum": original_optimum
                 if original_optimum is not None else incumbent,
                 "title": title},
        note_key="cert.note.branch_bound",
    )



def order_certificate(laurent, orders, var, terms, collected, degree, verdict,
                      expect, cancelled, title="", derived=None) -> Certificate:
    """The exponent of `var`, and the substitution that produced it.

    The Laurent polynomial travels, so re-checking this needs neither z3 nor
    the spec: substitute the orders, collect, read the leading exponent. Pure
    exact arithmetic.

    What it certifies is the EXPONENT, not the constant in front of it. `≍`
    hides a factor, so a Theta(1) term with a coefficient of 1e-9 may be
    perfectly fine in practice. What the certificate says is that it does not
    shrink with `var`, and it says only that.
    """
    return Certificate(
        kind="asymptotic", solver_free=True,
        payload={"laurent": laurent, "orders": orders, "var": var,
                 "terms": terms, "collected": collected, "degree": degree,
                 "verdict": verdict, "expect": expect, "cancelled": cancelled,
                 # Present only when the exponents were DERIVED: the relations
                 # travel so `verify` re-solves them instead of trusting the
                 # numbers they produced.
                 "derived": derived,
                 "title": title},
        note_key="cert.note.asymptotic",
    )


def graph_set_certificate(n: int, filters: list, g6: list) -> Certificate:
    h = hashlib.sha256("\n".join(sorted(g6)).encode()).hexdigest()
    return Certificate(
        kind="graph_set",
        solver_free=True,
        payload={
            "n": n,
            "filters": filters,
            "count": len(g6),
            "sha256": h,
            "graph6": g6,
        },
        note_key="cert.note.graph_set",
    )



# ---------------------------------------------------------------------------
# how much a sweep actually establishes
# ---------------------------------------------------------------------------
#
# Three levels, and the distance between them is the whole point. A sweep
# whose predicate returns a bare `bool` establishes far less than one whose
# predicate returns certificates, and the difference used to be invisible:
# both printed "FINITE CASE VERIFIED". These names exist so it cannot be.

CERTIFIED = "certified"        # every evaluation carries its own certificate
REPRODUCIBLE = "reproducible"  # no certificates, but the run can be replayed
RECORDED = "recorded"          # neither: only the domain and its hash
NO_PREDICATE = "no_predicate"  # a calibration run: nothing to certify


def outcome_code(out) -> str:
    """One character per item. T true, F false, ? inconclusive, E error.

    Lower case means INFERRED from an orbit representative rather than
    computed -- `--by-orbit`. A reader can see at a glance how much of a
    verdict vector was actually run.
    """
    if getattr(out, "errored", False):
        return "E"
    if out.ok is None:
        return "?"
    return "T" if out.ok else "F"


def outcomes_digest(codes: str) -> str:
    """The whole verdict vector in 64 hex characters.

    Storing the vector itself would be megabytes on a large sweep and would
    add nothing: on a mismatch the verifier holds both vectors anyway and can
    name the first item that disagrees.
    """
    return hashlib.sha256(codes.encode()).hexdigest()


def sweep_strength(payload: dict, spec_replayable: bool) -> str:
    """What this certificate establishes about the PREDICATE, right now.

    Deliberately computed rather than stored: `reproducible` depends on the
    spec still being there, which is true at issue time and may not be true at
    verification time. A stored label would quietly become a lie.
    """
    ev = payload.get("evaluations", 0)
    if ev and payload.get("certified", 0) >= ev:
        return CERTIFIED
    if payload.get("outcomes_sha256") and spec_replayable:
        return REPRODUCIBLE
    return RECORDED


def _spec_from(cert):
    """The spec that produced a certificate, if it is still the same file."""
    prov = cert.provenance or {}
    sp, want = prov.get("spec_path"), prov.get("spec_sha256")
    if not sp:
        return None, "no_path"
    p = Path(sp)
    if not p.exists():
        return None, "gone"
    if want and hashlib.sha256(p.read_bytes()).hexdigest() != want:
        return None, "changed"
    return p, ""


# ---------------------------------------------------------------------------
# verificacion
# ---------------------------------------------------------------------------

def _replay(cert, limits, kind):
    """Re-run the predicate and compare the verdict vector.

    This is the honest middle ground between "we checked every evaluation" and
    "we checked nothing about the predicate". It does NOT verify the predicate
    -- it verifies that running it again gives the same answers, which makes
    the sweep reproducible rather than merely recorded. The difference is
    named everywhere it is reported.

    Returns (ok, detail) with ok=None when the replay could not be done at
    all, so that "not checked" never renders as "checked and fine".
    """
    import time

    from .limits import Limits

    p = cert.payload
    want = p.get("outcomes_sha256")
    if not want:
        return None, t("verify.sweep.replay.no_vector")

    path, why = _spec_from(cert)
    if path is None:
        return None, t("verify.sweep.replay." + (why if why else "no_path"))

    lim = limits or Limits()
    t0 = time.perf_counter()
    from .spec import load_spec

    spec = load_spec(path)

    if kind == "sweep":
        from .engines.graphsearch import _evaluate, orbit_codes
        from .graphs import Graph

        items = [Graph.from_graph6(s) for s in p.get("family_graph6", [])]
        ids = list(p.get("family_graph6", []))
        if p.get("by_orbit"):
            from . import orbits as orb

            groups = orb.build(spec, items, ids)
            if groups is None:
                return False, t("verify.sweep.replay.no_symmetry")
            got = "".join(orbit_codes(spec, items, groups)[1])
            if outcomes_digest(got) == want:
                return True, t("verify.sweep.replay.agrees", n=len(got))
            old = p.get("outcomes", "")
            where = next((i for i, c in enumerate(got)
                          if i < len(old) and c != old[i]), 0)
            return False, t("verify.sweep.replay.differs",
                            item=ids[where] if where < len(ids) else "?",
                            index=where)
    else:
        from .engines.domain import _evaluate

        items = spec.enumerate()
        ids = [spec.id_of(i) for i in items]
        if ids != list(p.get("ids", [])):
            return False, t("verify.sweep.replay.domain_moved")

        if p.get("by_orbit"):
            # Reproduce the INFERENCE, not a full evaluation: a --by-orbit run
            # never computed the non-representatives, so re-computing them here
            # would disagree with the stored vector by construction.
            from . import orbits as orb
            from .engines.domain import orbit_codes

            groups = orb.build(spec, items, ids)
            if groups is None:
                return False, t("verify.sweep.replay.no_symmetry")
            got = "".join(orbit_codes(spec, items, groups)[1])
            if outcomes_digest(got) == want:
                return True, t("verify.sweep.replay.agrees", n=len(got))
            old = p.get("outcomes", "")
            where = next((i for i, c in enumerate(got)
                          if i < len(old) and c != old[i]), 0)
            return False, t("verify.sweep.replay.differs",
                            item=ids[where] if where < len(ids) else "?",
                            index=where)

    codes = []
    for item in items:
        codes.append(outcome_code(_evaluate(spec, item)))
        if (time.perf_counter() - t0) * 1000 > lim.timeout_ms:
            return None, t("verify.sweep.replay.timeout", done=len(codes),
                           total=len(items))

    got = "".join(codes)
    if outcomes_digest(got) == want:
        return True, t("verify.sweep.replay.agrees", n=len(got))

    # Both vectors are in hand, so say WHICH item moved rather than "differs".
    old = p.get("outcomes", "")
    where = next((i for i, c in enumerate(got) if i < len(old) and c != old[i]),
                 min(len(got), len(old)))
    name = ids[where] if where < len(ids) else "?"
    return False, t("verify.sweep.replay.differs", item=name, index=where)



def verify(cert, limits=None, source=None) -> VerifyReport:
    """Re-check a certificate. Takes a `Certificate` or its serialised dict.

    THE DICT IS ACCEPTED ON PURPOSE. A user's revalidation adapter read
    certificates back from JSON and passed the dict straight here; what came
    back was `AttributeError: 'dict' object has no attribute 'kind'`, which
    names neither the problem nor the fix, in the one function an adapter is
    certain to call. A dict that round-tripped through JSON is unambiguously a
    serialised certificate, so it is deserialised rather than refused: the
    mistake stops being possible instead of getting a better error message.
    Anything else is refused by name, saying what would have worked.
    """
    if isinstance(cert, dict):
        try:
            cert = Certificate.from_dict(cert)
        except Exception as e:  # noqa: BLE001
            return VerifyReport(
                False, "?", False,
                detail=t("verify.bad_dict", message=e),
            )
    elif not isinstance(cert, Certificate):
        raise TypeError(t("verify.wrong_type", got=type(cert).__name__))

    fn = VERIFIERS.get(cert.kind)
    if cert.kind == "exploration":
        # What `--explore` found is a record of a cheap look, not a claim.
        return VerifyReport(False, cert.kind, False,
                            detail=t("verify.exploration"))
    if fn is None:
        return VerifyReport(
            False, cert.kind, cert.solver_free,
            detail=t("verify.unknown_kind", kind=cert.kind),
        )
    # NAMES ARE UNIQUE. A variable listed twice is two columns with one name,
    # or one ring position read twice; no kind means either, and several
    # read such a list without looking.
    # (Row names are not in the list: `LPSpec.constraint` accepts a name
    # twice, so a legitimate program can repeat one.)
    dup = [k for k in ("variables", "var_names", "parameters", "order")
           if isinstance(cert.payload.get(k), list)
           and len(set(map(str, cert.payload[k]))) != len(cert.payload[k])]
    if dup:
        return VerifyReport(False, cert.kind, cert.solver_free, checks=[(
            t("verify.names_unique"), False, ", ".join(dup))],
            detail=t("verify.names_unique"))
    # A SENSE is `max` or `min`. Anything that is not `min` was read as `max`,
    # so a sense nobody wrote verified as one.
    if "sense" in cert.payload and cert.payload["sense"] not in ("max", "min"):
        return VerifyReport(False, cert.kind, cert.solver_free, checks=[(
            t("verify.sense_known"), False, str(cert.payload["sense"]))],
            detail=t("verify.sense_known"))
    token = _OPEN.set([])
    try:
        rep = fn(cert, limits)
        for name, why in _OPEN.get() or []:
            if all(name != n for n, _r in rep.undecided):
                rep.undecide(name, reason=why)
        if not rep.ok:
            # NO INVALID CERTIFICATE KEEPS AN AFFIRMATIVE SUMMARY. Verifiers
            # build `detail` from the payload's own declarations -- "7 parts
            # covering 20 elements exactly once each", "the claim vanishes on
            # every common root" -- and a rejected certificate kept saying it.
            # The summary is now the first check that failed, and the old one
            # survives only as what the certificate CLAIMED.
            rep.detail = _rejection_summary(rep)
        rep.warnings = _provenance_warnings(cert, source) + list(rep.warnings)
        if cert.schema > SCHEMA_VERSION:
            rep.warnings.insert(0, t("verify.schema.newer", schema=cert.schema,
                                     known=SCHEMA_VERSION))
        return rep
    except Exception as e:  # noqa: BLE001
        from .budget import OutOfTime

        if isinstance(e, OutOfTime):
            # Stopped by the clock: INCONCLUSIVE, never invalid.
            return VerifyReport(False, cert.kind, cert.solver_free,
                                detail=t("verify.out_of_time"), timed_out=True)
        return VerifyReport(
            False, cert.kind, cert.solver_free,
            detail=t("verify.failed", type=type(e).__name__, message=e),
        )
    finally:
        _OPEN.reset(token)



# --- the link between a lemma and its certificate --------------------------


def obligations_of(sub: dict):
    """The formulas a sub-certificate establishes are JOINTLY UNSATISFIABLE.

    This is the only thing `compose` needs from a sub-certificate, and it is
    what makes the link checkable: if the negated statement entails these, and
    these are contradictory, the statement is valid. Returns None for kinds
    that establish something which is not a formula set at all -- a finite
    sweep, a DRAT proof over propositional variables -- and those become
    bridges rather than silent assumptions.
    """
    import z3

    kind, p = sub.get("kind"), sub.get("payload", {})
    if kind in ("unsat_core", "propositional_refutation"):
        return list(z3.parse_smt2_string(p["core_smt2"]))
    if kind == "farkas":
        from fractions import Fraction

        from . import linarith

        rows = linarith.parse_rows(p["rows"])
        lams = [Fraction(x) for x in p["multipliers"]]
        sorts = p.get("sorts") or {}
        return [linarith.row_to_z3(poly, rel, sorts)
                for (_, poly, rel), lam in zip(rows, lams) if lam > 0]
    if kind == "polynomial_nonneg" and p.get("holds") is True:
        # Proved: poly >= 0 on the box, cut by the region. As formulas that
        # cannot hold together: the box (no ceiling on an open end), the
        # region's conditions, and poly < 0. A lemma links when its negation
        # entails all of them -- so a certificate on [0, 1] is NOT one for
        # x >= 0, since `x <= 1` does not follow, and another polynomial or
        # other variables do not link either.
        from fractions import Fraction

        from .polynomials import Poly

        ring = tuple(p["parameters"])
        xs = {v: z3.Real(v) for v in ring}

        def z3_of(poly):
            out = z3.RealVal(0)
            for e, c in poly.terms.items():
                term = z3.RealVal(str(c))
                for v, k in zip(ring, e):
                    for _ in range(k):
                        term = term * xs[v]
                out = out + term
            return z3.simplify(out)

        out = []
        for v in ring:
            lo, hi = p["box"][v]
            out.append(xs[v] >= z3.RealVal(str(Fraction(lo))))
            if hi is not None:
                out.append(xs[v] <= z3.RealVal(str(Fraction(hi))))
        for _name, g in sorted((p.get("region") or {}).items()):
            out.append(z3_of(Poly.parse(ring, g)) >= 0)
        out.append(z3_of(Poly.parse(ring, p["poly"])) < 0)
        return out
    return None


def entails(negated_statement, obligations, limits) -> bool:
    """True only when the implication was PROVED; see `entailment` for the
    three answers."""
    return entailment(negated_statement, obligations, limits)[0] is True


def entailment(negated_statement, obligations, limits):
    """Does `not statement` imply everything the certificate closed?
    `(True | False | None, reason)` -- None when the solver could not decide,
    with its reason. `entails` read that as False, and a composed proof whose
    link z3 left open was refused as if the link were wrong.

    Together with the sub-certificate's own verification (those obligations
    are contradictory) this gives: `not statement` is unsatisfiable, i.e. the
    statement is valid. Checking the implication rather than syntactic
    equality is what lets a certificate be reused for any statement it is
    strong enough to support.
    """
    import z3

    from .limits import Limits

    s = z3.Solver()
    (limits or Limits()).apply_to(s)
    s.add(negated_statement)
    s.add(z3.Not(z3.And(*obligations)) if len(obligations) > 1
          else z3.Not(obligations[0]))
    r = s.check()
    if r == z3.unsat:
        return True, ""
    if r == z3.sat:
        return False, ""
    try:
        why = s.reason_unknown()
    except Exception:  # noqa: BLE001
        why = ""
    return None, why or "unknown"


def _parse_one(smt2: str):
    """An smt2 blob back into a single formula."""
    import z3

    fs = list(z3.parse_smt2_string(smt2))
    if not fs:
        return z3.BoolVal(True)
    return fs[0] if len(fs) == 1 else z3.And(*fs)


def _verify_proof(cert, limits) -> VerifyReport:
    import z3

    p = cert.payload
    checks, warnings = [], []
    statements = []

    used = set(p.get("used") or [])
    for lem in p["lemmas"]:
        name = lem["name"]
        phi = _parse_one(lem["statement_smt2"])
        statements.append(phi)
        sub = lem.get("cert")
        if lem.get("pending"):
            # Declared and unproved: nothing to verify, and said every time.
            checks.append((t("verify.proof.pending_shape", name=name),
                           sub is None and not lem.get("derived"),
                           str(lem.get("pending"))))
            warnings.append(_note("assumed", "verify.proof.pending", name=name,
                                  why=lem["pending"], statement=str(phi)[:160]))
            continue
        if lem.get("cited"):
            # Nothing to verify, by declaration -- and a cited lemma carrying
            # a certificate is not one, so the combination is refused.
            checks.append((t("verify.proof.cited_shape", name=name),
                           sub is None and bool(str(lem["cited"]).strip()),
                           lem.get("cited", "")))
            warnings.append(_note("assumed" if name in used else "",
                                  "verify.proof.cited" if name in used
                                  else "verify.proof.cited_unused",
                              name=name, source=lem["cited"],
                              statement=str(phi)[:160]))
            continue
        if sub is None:
            checks.append((t("verify.proof.lemma", name=name), False,
                           t("verify.bisect.no_cert")))
            continue
        rep = verify(Certificate.from_dict(sub), limits)
        checks.append(_sub_check(t("verify.proof.lemma", name=name), rep,
                                 "{}: {}".format(sub["kind"], rep.detail)))
        warnings.extend(_relay(name + ": ", w) for w in rep.warnings)

        if not lem.get("derived"):
            warnings.append(_note("assumed", "verify.proof.bridge", name=name,
                              why=lem.get("bridge") or sub["kind"]))
            continue
        obl = obligations_of(sub)
        linked = _entailed(t("verify.proof.link", name=name), z3.Not(phi),
                           obl, limits)
        checks.append((t("verify.proof.link", name=name), linked,
                       t("verify.proof.link_detail", n=len(obl or []))))

    # BY CASES: the exhaustiveness certificate verified, and LINKED -- what it
    # refutes must follow from the hypotheses with every case negated, so it
    # is about these cases and these hypotheses, not some other split.
    if p.get("cases") is not None:
        cs = p["cases"]
        sub_c = cs.get("exhaustive")
        whens = [_parse_one(w) for w in cs.get("when_smt2") or []]
        hyps = (list(z3.parse_smt2_string(p["assumptions_smt2"]))
                if p.get("assumptions_smt2") else [])
        ok_cases = bool(sub_c) and len(whens) == len(cs.get("names") or []) > 0
        if ok_cases:
            rep_c = verify(Certificate.from_dict(sub_c), limits)
            neg = z3.And(*(hyps + [z3.Not(z3.Or(*whens) if len(whens) > 1
                                          else whens[0])]))
            obl = obligations_of(sub_c)
            if not rep_c.ok and rep_c.verification == "inconclusive":
                _open(t("verify.proof.cases"), rep_c.reason)
            ok_cases = rep_c.ok and _entailed(t("verify.proof.cases"), neg,
                                              obl, limits)
        checks.append((t("verify.proof.cases"), ok_cases,
                       t("verify.proof.cases_detail",
                         names=", ".join(cs.get("names") or []))))

    # EVERY CROSSING, REPEATED. A lemma about a different object reached the
    # theorem by a map certo did not check and could not -- what it checked is
    # that the map was NAMED. A reader has to be told that on every
    # verification, the way bridges are, or the crossing is visible only to
    # whoever wrote the spec.
    crossings = p.get("crossings") or []
    if p.get("subject"):
        warnings.append(t("verify.proof.subject", kind=p["subject"][0],
                          id=p["subject"][1]))
    if crossings:
        warnings.append(t("verify.proof.crossings", n=len(crossings),
                          names="; ".join(
                              "{} ({}: {} -> {})".format(
                                  c["lemma"], c["map"], c["from"][0],
                                  (c["to"] or ["?"])[0])
                              for c in crossings[:4])))

    # The final step: the lemmas and the theorem's own hypotheses close it.
    ambient = list(z3.parse_smt2_string(p["assumptions_smt2"])) \
        if p.get("assumptions_smt2") else []
    # ONE NAME PER HYPOTHESIS. The names are what a reader sees and the
    # formulas are what the final step uses; only the declared-names check
    # below read the list, and only for names the step itself carries. So a
    # hypothesis the step never names could lose its name -- the formula
    # still in `assumptions_smt2`, still entering the final step -- and the
    # certificate listed one hypothesis fewer than it rests on. Found by
    # putting `proof` through the tamper battery for the first time.
    names = list(p.get("assumptions") or [])
    checks.append((t("verify.proof.assumptions_named"),
                   len(names) == len(ambient) and len(set(names)) == len(names),
                   t("verify.proof.assumptions_count", names=len(names),
                     formulas=len(ambient))))
    theorem = _parse_one(p["theorem_smt2"])
    step = p.get("step")
    if step is None:
        checks.append((t("verify.proof.step"), False, t("verify.bisect.no_cert")))
    else:
        rep = verify(Certificate.from_dict(step), limits)
        checks.append(_sub_check(t("verify.proof.step"), rep, rep.detail))
        premises = statements + ambient
        neg = z3.And(*(premises + [z3.Not(theorem)])) if premises \
            else z3.Not(theorem)
        obl = obligations_of(step)
        linked = _entailed(t("verify.proof.step_link"), neg, obl, limits)
        checks.append((t("verify.proof.step_link"), linked,
                       t("verify.proof.link_detail", n=len(obl or []))))
        # Nothing may enter the final step that was not declared.
        declared = set(p["assumptions"]) | {l["name"] for l in p["lemmas"]}
        smuggled = [n for n in step.get("payload", {}).get("names", [])
                    if n != "__goal__" and n not in declared]
        checks.append((t("verify.proof.declared"), not smuggled,
                       ", ".join(smuggled)))
        # THE LISTS A READER QUOTES, recomputed. `bridges: []` beside a lemma
        # that is a bridge verified, because the warnings came from each
        # lemma's flag and nothing compared the list a reader of the JSON
        # sees -- the same for `used` and `unused`.
        core = {n for n in step.get("payload", {}).get("names", [])
                if n != "__goal__"}
        lemma_names = [l["name"] for l in p["lemmas"]]
        want_bridges = [l["name"] for l in p["lemmas"] if not l.get("derived")]
        off = [k for k, ok in (
            ("bridges", list(p.get("bridges") or []) == want_bridges),
            ("used", set(p.get("used") or []) == core),
            ("unused", sorted(p.get("unused") or [])
             == sorted(n for n in lemma_names if n not in core)))
            if not ok]
        if "not_closed" in p:
            # THE CHAIN, recomputed from the lemmas' `needs` and the core.
            from .engines.compose import not_closed

            names_ok = all(n in lemma_names for l in p["lemmas"]
                           for n in l.get("needs") or [])
            want = not_closed(p["lemmas"], sorted(core))
            if not names_ok or list(p["not_closed"]) != want:
                off.append("not_closed")
            if want:
                warnings.append(_note("assumed", "verify.proof.not_closed",
                                      names=", ".join(o["pending"] for o in want)))
        checks.append((t("verify.proof.summaries"), not off,
                       ", ".join(off) or "-"))
        # EACH NAME IS ITS FORMULA. The step's core lists formulas and the
        # names beside them; a hypothesis or lemma the step names must be the
        # formula of that name here. Reversing `assumptions` relabelled every
        # hypothesis, and only the SET of names was compared.
        try:
            core_f = list(z3.parse_smt2_string(
                step.get("payload", {}).get("core_smt2") or ""))
        except z3.Z3Exception:
            core_f = []
        by_name = dict(zip(names, ambient))
        by_name.update({l["name"]: s for l, s in zip(p["lemmas"], statements)})
        step_names = step.get("payload", {}).get("names", [])
        relabelled = [n for n, f in zip(step_names, core_f)
                      if n in by_name and not f.eq(by_name[n])]
        if len(core_f) != len(step_names):
            relabelled.append("core")
        checks.append((t("verify.proof.labels"), not relabelled,
                       ", ".join(relabelled[:4]) or "-"))

    if p.get("vacuous"):
        warnings.append(t("verify.proof.vacuous"))
    if p.get("unused"):
        warnings.append(t("verify.proof.unused",
                          names=", ".join(p["unused"])))

    return VerifyReport(
        all(c[1] for c in checks), "proof", False, checks=checks,
        warnings=warnings,
        detail=t("verify.proof.detail", lemmas=len(p["lemmas"]),
                 bridges=len(p.get("bridges", []))),
    )



def _induction_definitions(p, k):
    """The certificate's `facts_smt2` (with the induction variable free) and
    `initial_smt2`, parsed -- `(None, [])` when it has none."""
    import z3

    text = p.get("facts_smt2")
    initial = [_parse_one(f) for f in (p.get("initial_smt2") or [])]
    facts = None
    if text:
        # the parsed `k` is the certificate's own variable: the same name and
        # sort, so substitution below meets it
        facts = z3.substitute(_parse_one(text), (z3.Int(str(k)), k))
    return facts, initial


def _verify_parametric_family(cert, limits) -> VerifyReport:
    """A family of bases, re-derived: every piece's formulas multiplied out,
    every sign by Bernstein, and the cover walked (`certo.pfamily`)."""
    from .pfamily import check_family

    p = cert.payload
    try:
        checks = check_family(p)
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as e:
        checks = [(t("verify.pfamily.shape"), False,
                   "{}: {}".format(type(e).__name__, e)[:160])]
    warnings = []
    if p.get("region"):
        warnings.append(_note("partial", "verify.pfamily.region",
                              names=", ".join(sorted(p["region"]))))
    return VerifyReport(
        bool(checks) and all(c[1] for c in checks), "parametric_family", True,
        checks=checks, warnings=warnings,
        detail=t("verify.pfamily.detail", n=len(p.get("pieces") or []),
                 box=", ".join("{} in [{}, {}]".format(n, lo, hi)
                               for n, (lo, hi) in (p.get("box") or {}).items())))


def _verify_ball(cert, limits) -> VerifyReport:
    """Two halves, and they fail differently.

    Whether the interval settles the claim is pure rational arithmetic and
    always runs. Whether the interval is the right interval needs the spec and
    the same backend; when that cannot be redone here it is reported as
    unchecked rather than quietly passed.
    """
    from fractions import Fraction

    from . import numerics

    p = cert.payload
    lo, hi = Fraction(p["lo"]), Fraction(p["hi"])
    claim = tuple(p["claim"]) if p.get("claim") else None
    if claim is not None and len(claim) != (3 if claim[0] == "in" else 2):
        return VerifyReport(False, "ball", True, checks=[(
            t("verify.ball.claim_shape"), False, str(list(claim)))])
    checks, warnings = [], []

    checks.append((t("verify.ball.ordered"), lo <= hi,
                   "[{}, {}]".format(float(lo), float(hi))))
    settled = numerics.settle(claim, lo, hi)
    checks.append((t("verify.ball.settles"), settled is True,
                   numerics.render(claim) or t("verify.ball.no_claim")))

    path = Path(p.get("spec_path") or "")
    if not p.get("spec_path") or not path.exists():
        warnings.append(_note("partial", "verify.ball.no_spec", path=p.get("spec_path") or "-"))
        return VerifyReport(
            all(c[1] for c in checks), "ball", True, checks=checks,
            warnings=warnings,
            detail=t("verify.ball.detail", prec=p["prec"], backend=p["backend"]))

    try:
        from .spec import load_spec

        sp = load_spec(path)
        rig = numerics.Rig(int(p["prec"]), p["backend"])
        got_lo, got_hi = sp.value(rig).enclosure()
        inside = lo <= got_lo and got_hi <= hi
        checks.append((t("verify.ball.reproduced"), inside,
                       "[{}, {}]".format(float(got_lo), float(got_hi))))
    except Exception as e:  # noqa: BLE001
        warnings.append(_note("partial", "verify.ball.not_redone", reason=str(e)))

    return VerifyReport(
        all(c[1] for c in checks), "ball", True, checks=checks,
        warnings=warnings,
        detail=t("verify.ball.detail", prec=p["prec"], backend=p["backend"]))



def _verify_induction(cert, limits) -> VerifyReport:
    import z3

    p = cert.payload
    checks, warnings = [], []
    k0, upto, step_from = p["k0"], p["base_upto"], p["step_from"]

    # --- the chain joins up ------------------------------------------------
    ks = [b["k"] for b in p["base"]]
    want = list(range(k0, upto + 1))
    checks.append((t("verify.induction.covered"), ks == want,
                   t("verify.induction.range", k0=k0, upto=upto,
                     got=len(ks))))
    checks.append((t("verify.induction.joins"), step_from <= upto,
                   t("verify.induction.step_from", step=step_from, upto=upto)))

    # --- every base case ---------------------------------------------------
    for b in p["base"]:
        sub = b.get("cert")
        label = t("verify.induction.base", k=b["k"])
        if sub is None:
            checks.append((label, False, t("verify.bisect.no_cert")))
            continue
        rep = verify(Certificate.from_dict(sub), limits)
        checks.append(_sub_check(label, rep, "{}: {}".format(sub["kind"], rep.detail)))
        warnings.extend(_relay("k={}: ".format(b["k"]), w)
                        for w in rep.warnings)
        if not b.get("derived") and p.get("bridge"):
            warnings.append(_note("assumed", "verify.induction.bridge", k=b["k"],
                              why=p["bridge"]))

    # --- the step ----------------------------------------------------------
    # The statement the chain NEEDS is rebuilt here from the step's own goal
    # P(k+1): (k >= step_from and P(k)) -> P(k+1). Linking the step to the
    # implication it happened to carry accepted a step proved under
    # `k >= 10` as starting at 0. A certificate written before `k` was
    # recorded has its variable read off the goal, the same way.
    from .engines.induct import induction_var, premises_at, required_step

    step = p.get("step")
    pk = None
    facts_pk = None
    if step is None:
        checks.append((t("verify.induction.step"), False,
                       t("verify.bisect.no_cert")))
    else:
        rep = verify(Certificate.from_dict(step), limits)
        checks.append(_sub_check(t("verify.induction.step"), rep, rep.detail))
        phi = _parse_one(p["step_smt2"])
        goal = phi.arg(1) if z3.is_implies(phi) else phi
        k = None
        declared_missing = False
        if p.get("k"):
            from . import z3util

            k = next((c for c in z3util.free_consts(goal)
                      if str(c) == p["k"]), None)
            # A DECLARED variable the goal does not have is an error, not a
            # cue to guess: falling back hid the mismatch.
            declared_missing = k is None
        else:
            k = induction_var(goal)
        obl = obligations_of(step)
        if k is None or declared_missing:
            linked = False
        else:
            needed = required_step(goal, k, step_from)
            defs, initial = _induction_definitions(p, k)
            if defs is not None or initial:
                facts_pk = (defs, initial)
            linked = _entailed(t("verify.induction.step_link"),
                               z3.And(*(premises_at(defs, k, [k, k + 1])
                                        + initial + [z3.Not(needed)])),
                               obl, limits)
            pk = (k, goal)
        checks.append((t("verify.induction.step_link"), linked,
                       t("verify.induction.step_link_from", step=step_from)))

    # --- a base case that is a proof is a proof of P(n) ---------------------
    if pk is not None:
        k, goal = pk
        untied, open_b = [], []
        for b in p["base"]:
            sub = b.get("cert") or {}
            obl_b = obligations_of(sub) if sub else None
            if not obl_b:
                continue                 # a sweep or a DRAT proof: the bridge
            pn = z3.substitute(goal, (k, z3.IntVal(int(b["k"]) - 1)))
            prem = []
            if facts_pk is not None:
                prem = (premises_at(facts_pk[0], k, range(k0, int(b["k"]) + 1))
                        + facts_pk[1])
            got, why = entailment(z3.And(*(prem + [z3.Not(pn)])), obl_b, limits)
            if got is not True:
                untied.append(str(b["k"]))
                if got is None:
                    open_b.append(why)
        if untied and len(open_b) == len(untied):
            _open(t("verify.induction.base_is_p"), open_b[0])
        checks.append((t("verify.induction.base_is_p"), not untied,
                       ", ".join(untied[:4]) or "-"))

    # THE DEFINITIONS ARE HYPOTHESES: consistent, and said every time.
    if facts_pk is not None and pk is not None:
        k = pk[0]
        from .limits import Limits

        s = z3.Solver()
        (limits or Limits()).apply_to(s)
        s.add(*(premises_at(facts_pk[0], k, [k0, k0 + 1]) + facts_pk[1]))
        r = s.check()
        name = t("verify.induction.facts_consistent")
        if r == z3.unknown:
            _open(name, s.reason_unknown())
        checks.append((name, r == z3.sat, str(r)))
        warnings.append(t("verify.induction.facts",
                          facts=str(facts_pk[0])[:200] if facts_pk[0] is not None else "-",
                          initial="; ".join(str(f) for f in facts_pk[1])[:200] or "-"))
    # A STRENGTHENED statement: what was proved, P'(k), implies P(k).
    st = p.get("strengthened")
    if st is not None and pk is not None:
        k, goal = pk
        name = t("verify.induction.strengthened")
        try:
            prop = _parse_one(st["prop_smt2"])
            pprime = z3.substitute(goal, (k, k - 1))
            got, why = entailment(z3.And(pprime, z3.Not(prop)), [z3.BoolVal(False)],
                                  limits)
            if got is None:
                _open(name, why)
            checks.append((name, got is True, str(st.get("q", ""))[:120]))
        except (KeyError, z3.Z3Exception) as e:
            checks.append((name, False, str(e)[:120]))

    warnings.append(t("verify.induction.schema"))
    return VerifyReport(
        all(c[1] for c in checks), "induction", False, checks=checks,
        warnings=warnings,
        detail=t("verify.induction.detail", n=len(ks), k0=k0, upto=upto),
    )



def _verify_orbit_witnesses(cert, limits) -> VerifyReport:
    p = cert.payload
    checks, warnings, free = [], [], True

    sub = p.get("sweep")
    if sub is None:
        checks.append((t("verify.witness.sweep"), False,
                       t("verify.bisect.no_cert")))
    else:
        rep = verify(Certificate.from_dict(sub), limits)
        checks.append(_sub_check(t("verify.witness.sweep"), rep, rep.detail))
        warnings.extend(rep.warnings)
        free = free and rep.solver_free

        # The representatives minimised here must be the representatives the
        # sweep found. Otherwise this is three certificates about three runs.
        want = {row["representative"] for row in (sub["payload"].get("orbits") or [])}
        got = {w["representative"] for w in p["witnesses"]}
        checks.append((t("verify.witness.same_run"), got <= want,
                       t("verify.witness.stray",
                         names=", ".join(sorted(got - want)[:3]) or "-")))

    for w in p["witnesses"]:
        label = t("verify.witness.one", rep=w["representative"])
        wc = w.get("cert")
        if wc is None:
            checks.append((label, False, t("verify.bisect.no_cert")))
            continue
        rep = verify(Certificate.from_dict(wc), limits)
        checks.append(_sub_check(label, rep, "{} -> {}".format(w["minimal"], rep.detail)))
        warnings.extend(_relay("{}: ".format(w["representative"]), x)
                        for x in rep.warnings)
        free = free and rep.solver_free

    return VerifyReport(
        all(c[1] for c in checks), "orbit_witnesses", free, checks=checks,
        warnings=warnings,
        detail=t("verify.witness.detail", labelled=p["labelled"],
                 orbits=p["orbits"]),
    )



def _verify_exact_cover(cert, limits) -> VerifyReport:
    """Recount from the universe and the parts. Nothing here is believed."""
    from .cover import check

    p = cert.payload
    out = check(p["universe"], p["parts"], exact=p.get("exact", True))

    checks = [
        (t("verify.cover.covered"), not out["missed"],
         t("verify.cover.missed", n=len(out["missed"]),
           names=", ".join(map(str, out["missed"][:4])) or "-")),
        (t("verify.cover.foreign"), not out["foreign"],
         t("verify.cover.foreign_detail", n=len(out["foreign"]))),
    ]
    if p.get("exact", True):
        checks.append((t("verify.cover.once"), not out["doubled"],
                       t("verify.cover.doubled", n=len(out["doubled"]),
                         names=", ".join(map(str, out["doubled"][:4])) or "-")))
    checks.append((t("verify.cover.size"), out["parts"] == p["size"],
                   t("verify.cover.size_detail", n=out["parts"],
                     declared=p["size"])))
    # A bound on the number of parts, when one was claimed (a sweep predicate
    # asking "at most k cliques"): recounted, never read.
    if p.get("at_most") is not None:
        checks.append((t("verify.cover.at_most"), out["parts"] <= int(p["at_most"]),
                       t("verify.cover.at_most_detail", n=out["parts"],
                         at_most=p["at_most"])))

    # A clique partition's parts have to BE cliques, and that is a statement
    # about the graph, not about the cover. Re-derived rather than trusted.
    if p.get("cliques"):
        from .cover import _key, edges_of

        present = {_key(e) for e in p["universe"]}
        bad = []
        report = p.get("part_report") or []
        # The report IS the parts: one vertex set per part, and that part's
        # edges exactly the pairs of that set. Without this the cliques were
        # checked and the parts were not -- a report of small cliques could
        # sit beside parts that were anything at all.
        tied = len(report) == len(p["parts"])
        for k, entry in enumerate(report):
            own = edges_of(entry["vertices"])
            if any(_key(e) not in present for e in own):
                bad.append(entry["vertices"])
            elif len(own) != entry["edges"]:
                bad.append(entry["vertices"])
            elif tied and {_key(e) for e in own} != {_key(e) for e in p["parts"][k]}:
                bad.append(entry["vertices"])
        checks.append((t("verify.cover.cliques"), tied and not bad,
                       t("verify.cover.not_cliques", n=len(bad) if tied
                         else abs(len(report) - len(p["parts"])))))
        # The cap on a part's ORDER, when one was claimed: recounted from the
        # vertex sets, never read. It was stored and never checked.
        if p.get("max_size") is not None:
            big = [e["vertices"] for e in report
                   if len(e["vertices"]) > int(p["max_size"])]
            checks.append((t("verify.cover.max_size"), not big,
                           t("verify.cover.max_size_detail", cap=p["max_size"],
                             n=len(big))))

    # A REPAIR is a claim about the change: re-derived from `before`, the
    # withdrawn and the inserted owners, and the final parts tied to it.
    if p.get("repair") is not None:
        from .cover import _key, check_repairs, edges_of, repair_text

        steps = p["repair"] if isinstance(p["repair"], list) else [p["repair"]]
        rep = check_repairs(p["repair"], p["universe"], cliques=p.get("cliques"),
                            each_max=int(p["max_size"])
                            if p.get("max_size_each_step") else None)
        checks.append((t("verify.cover.repair"), rep["ok"],
                       repair_text(rep["problems"]) or t(
                           "verify.cover.repair_detail",
                           out=sum(len(s.get("withdraw") or []) for s in steps),
                           into=sum(len(s.get("insert") or {}) for s in steps))))
        if rep["ok"]:
            def as_set(part):
                es = edges_of(part) if p.get("cliques") else part
                return frozenset(_key(e) for e in es)

            want = [as_set(rep["final"][o]) for o in rep["order"]]
            got = [frozenset(_key(e) for e in part) for part in p["parts"]]
            checks.append((t("verify.cover.repair_parts"),
                           sorted(map(sorted, want)) == sorted(map(sorted, got)),
                           str(len(got))))

    ok = all(c[1] for c in checks)
    return VerifyReport(
        ok, "exact_cover", True, checks=checks,
        warnings=[t("verify.cover.not_minimum")],
        method_key="verify.cover.method",
        detail=t("verify.cover.detail", parts=p["size"],
                 n=out["universe"],
                 kind=t("verify.cover.exactly" if p.get("exact", True)
                        else "verify.cover.atleast")),
    )


def _verify_first_entry(cert, limits) -> VerifyReport:
    """Re-find the crossing in the stored prefix. Exact rationals, no solver."""
    from . import entry

    p = cert.payload
    if p["direction"] not in ("up", "down"):
        return VerifyReport(False, "first_entry", True,
                            detail=t("entry.direction", got=p["direction"]))
    got = entry.check(p)
    checks = [
        (t("verify.entry.crosses"), got["crosses"], got["value"]),
        (t("verify.entry.earliest"), got["earliest"],
         t("verify.entry.early", names=", ".join(got["early"]) or "-")),
        (t("verify.entry.indexed"), got["indexed"], str(p["index"])),
    ]
    if p.get("step_bound") is not None:
        checks.append((t("verify.entry.steps"), got["steps"],
                       str(p["step_bound"])))
        checks.append((t("verify.entry.window"), got["window_ok"],
                       str(p.get("window") or "-")))

    warnings = [t("verify.entry.scope", n=len(p["prefix"]))]
    return VerifyReport(
        all(c[1] for c in checks), "first_entry", True, checks=checks,
        warnings=warnings, method_key="verify.entry.method",
        detail=t("verify.entry.detail_window" if p.get("window")
                 else "verify.entry.detail", index=p["index"],
                 value=got["value"], threshold=str(p["threshold"]),
                 window=str(p.get("window") or "-")),
    )


def _verify_first_moment(cert, limits) -> VerifyReport:
    """Re-add the terms, re-derive the masses, re-make the comparison."""
    from fractions import Fraction

    p = cert.payload
    values = [Fraction(v) for _n, v in p["terms"]]
    checks = []

    out = [n for (n, _v), v in zip(p["terms"], values) if v < 0 or v > 1]
    checks.append((t("verify.moment.probabilities"), not out,
                   t("verify.moment.offenders", n=len(values),
                     names=", ".join(map(str, out[:3])) or "-")))

    if p.get("masses") is not None:
        from .moment import masses_from_tails

        got = masses_from_tails(values)
        want = [Fraction(m) for m in p.get("masses") or []]
        negative = [i for i, m in enumerate(got) if m < 0]
        checks.append((t("verify.moment.masses"),
                       got == want and not negative,
                       t("verify.moment.sum_to_one",
                         total=str(sum(got, Fraction(0))))))

    total = sum(values, Fraction(0))
    declared = Fraction(p["expectation"])
    checks.append((t("verify.moment.expectation"), total == declared,
                   str(declared)))

    threshold = Fraction(p["threshold"])
    if p["relation"] not in ("<", "<="):
        checks.append((t("verify.moment.relation"), False, str(p["relation"])))
        return VerifyReport(False, "first_moment", True, checks=checks,
                            detail=t("moment.relation", rel=p["relation"]))
    holds = total < threshold if p["relation"] == "<" else total <= threshold
    checks.append((t("verify.moment.comparison"), holds,
                   "{} {} {}".format(str(total), p["relation"],
                                     str(threshold))))

    # The existence conclusion is drawn only under conditions that are
    # re-checked here, not taken from the flag.
    earned = bool(p["counts"] and threshold == 1 and p["relation"] == "<"
                  and holds and not out)
    checks.append((t("verify.moment.conclusion"), earned == p["concludes"],
                   t("verify.moment.earned" if earned
                     else "verify.moment.bound_only")))

    warnings = [t("verify.moment.scope")]
    if not p["counts"]:
        warnings.append(t("verify.moment.not_a_count"))
    return VerifyReport(
        all(c[1] for c in checks), "first_moment", True, checks=checks,
        warnings=warnings, method_key="verify.moment.method",
        detail=t("verify.moment.detail_exists" if p["concludes"]
                 else "verify.moment.detail", value=str(declared),
                 rel=p["relation"], threshold=str(threshold)),
    )


def _verify_symmetry_reduction(cert, limits) -> VerifyReport:
    """Re-check the three hypotheses, and rebuild the quotient."""
    from . import symmetry, tree

    p = cert.payload
    root = tree.spec_of(p["system"])
    checks = []

    bad = []
    for name, perm in sorted(p["generators"].items()):
        try:
            symmetry.check_generator(root, name, perm)
        except symmetry.NotSymmetric as e:
            bad.append("{}: {}".format(name, e))
    checks.append((t("verify.symmetry.generators"), not bad,
                   t("verify.symmetry.offenders",
                     n=len(p["generators"]),
                     names="; ".join(bad[:2]) or "-")))

    got = symmetry.orbits(list(root.var_names), p["generators"])
    declared = [sorted(o) for o in p["orbits"]]
    checks.append((t("verify.symmetry.orbits"),
                   sorted(got) == sorted(declared),
                   t("verify.symmetry.counts", n=len(declared),
                     vars=len(root.var_names))))

    # The quotient is REBUILT, not believed.
    want = tree.system_of(symmetry.quotient(root, got))
    checks.append((t("verify.symmetry.quotient"),
                   _same_system(want, p["quotient"]),
                   t("verify.symmetry.reduced",
                     v=len(want["var_names"]), r=len(want["cons"]))))

    return VerifyReport(
        all(c[1] for c in checks), "symmetry_reduction", True, checks=checks,
        warnings=[t("verify.symmetry.scope")],
        method_key="verify.symmetry.method",
        detail=t("verify.symmetry.detail", vars=len(root.var_names),
                 orbits=len(declared)),
    )


def _same_system(a, b) -> bool:
    """Two programs as data, compared where order does not matter."""
    if a["sense"] != b["sense"] or set(a["var_names"]) != set(b["var_names"]):
        return False
    if a["obj"] != b["obj"] or a["bounds"] != b["bounds"]:
        return False
    key = lambda c: (tuple(sorted(c[1].items())), c[2], c[3])  # noqa: E731
    return sorted(map(key, a["cons"])) == sorted(map(key, b["cons"]))


def _verify_parametric_symmetry(cert, limits) -> VerifyReport:
    """Re-derive the symbolic side; the per-instance side was recorded."""
    from fractions import Fraction

    from . import paramsym
    from .polynomials import Poly

    p = cert.payload
    ring = tuple(p["parameters"])
    spec = _paramsym_view(p, ring)
    checks = []

    # 0. AT LEAST ONE POINT. Each check below runs over the points; with
    # none, the symbolic side was compared with nothing and passed.
    checks.append((t("verify.paramsym.some_point"), bool(p["points"]),
                   str(len(p["points"]))))

    # 1. the multiplicities give the orbit sizes recorded at each point
    bad = []
    for row in p["points"]:
        want = {k: Fraction(v) for k, v in
                paramsym.sizes_at(spec, row["point"]).items()}
        got = {k: Fraction(str(v)) for k, v in row["sizes"].items()}
        if want != got:
            bad.append(paramsym._point_text(row["point"]))
    checks.append((t("verify.paramsym.orbits"), not bad,
                   t("verify.paramsym.sizes", n=len(p["points"]),
                     orbits=len(p["orbits"]), params=", ".join(ring))))

    # 2. the rows recorded present are the ones the conditions admit
    wrong = []
    for row in p["points"]:
        if paramsym.live_rows(spec, row["point"]) != list(row["rows"]):
            wrong.append(paramsym._point_text(row["point"]))
    checks.append((t("verify.paramsym.rows"), not wrong,
                   t("verify.paramsym.regimes", n=len(p["regimes"]),
                     names=", ".join(sorted(p["regimes"]))[:80])))

    # 3. the multiplicities account for every object. The count recorded at
    # each point came from the INSTANCE, which was built from the objects, so
    # this is the multiplicities against an independent number -- comparing
    # the polynomial sum against itself would be a check with no content.
    total = Poly(ring)
    for data in p["orbits"].values():
        total = total + Poly.parse(ring, data)
    short = []
    for row in p["points"]:
        recorded = row.get("objects")
        if recorded is None:
            continue
        if paramsym.evaluate(total, row["point"]) != Fraction(recorded):
            short.append(paramsym._point_text(row["point"]))
    checks.append((t("verify.paramsym.objects"),
                   not short and total == Poly.parse(ring, p["objects"]),
                   t("verify.paramsym.total", total=str(total),
                     params=", ".join(ring))))

    # 4. every window point agreed with the family when it was run
    agreed = sum(1 for row in p["points"] if row["ok"])
    checks.append((t("verify.paramsym.agreement"),
                   agreed == len(p["points"]),
                   t("verify.paramsym.points", ok=agreed, n=len(p["points"]))))

    # 5. the summaries a reader quotes, recomputed from the points: how many
    # were checked, which failed, the overall verdict, how many fell in each
    # regime, and the objects polynomial as text.
    regimes = {}
    for row in p["points"]:
        key = ",".join(row["rows"]) or "(none)"
        regimes[key] = regimes.get(key, 0) + 1
    failed = [paramsym._point_text(row["point"]) for row in p["points"]
              if not row["ok"]]
    off = [k for k, ok in (
        ("checked", p.get("checked") == len(p["points"])),
        ("failed", sorted(map(str, p.get("failed") or [])) == sorted(failed)),
        ("ok", p.get("ok") is (agreed == len(p["points"]) and not failed)),
        ("regimes", p.get("regimes") == regimes),
        ("objects_text", p.get("objects_text") == str(Poly.parse(ring, p["objects"]))),
    ) if not ok]
    checks.append((t("verify.paramsym.summaries"), not off,
                   ", ".join(off) or "-"))

    return VerifyReport(
        all(c[1] for c in checks), "parametric_symmetry", True, checks=checks,
        warnings=[t("verify.paramsym.scope", n=len(p["points"])),
                  t("verify.paramsym.window_bridge", n=len(p["points"]))],
        method_key="verify.paramsym.method",
        detail=t("verify.paramsym.detail", params=", ".join(ring),
                 orbits=len(p["orbits"]), regimes=len(p["regimes"]),
                 n=len(p["points"])),
    )


def _paramsym_view(payload, ring):
    """The declaration, rebuilt from the payload so the checks can be redone.

    Deliberately NOT the original spec object: what verification is allowed to
    use is what travelled, and `instance` -- a Python callable -- did not.
    """
    import types

    from .polynomials import Poly

    return types.SimpleNamespace(
        parameters=ring,
        orbits={n: Poly.parse(ring, d) for n, d in payload["orbits"].items()},
        sense=payload["sense"],
        rows=[(r["name"],
               {o: Poly.parse(ring, d) for o, d in r["coefficients"].items()},
               r["sense"], Poly.parse(ring, r["rhs"]),
               [Poly.parse(ring, g) for g in r["when"]])
              for r in payload["rows"]],
        instance=None, window=(), title=payload.get("title", ""),
    )


def _verify_linear_system(cert, limits) -> VerifyReport:
    """One matrix-vector product, and the arithmetic around it."""
    from fractions import Fraction

    from . import linsolve

    p = cert.payload
    A = [[Fraction(v) for v in row] for row in p["matrix"]]
    b = [Fraction(v) for v in p["rhs"]]
    m = p["columns"]
    checks = []
    # Every row has `columns` entries and every row its right-hand side: the
    # products below pair entries with `zip`, which reads a longer row on its
    # first entries and a shorter one as if the rest were zero.
    if any(len(row) != m for row in A) or len(b) != len(A):
        return VerifyReport(False, "linear_system", True, checks=[(
            t("verify.solve.shapes"), False,
            "{} x {} / {}".format(len(A), m, len(b)))])
    # The domain and the status are KNOWN, before any branch reads them. The
    # `none` branch treated every domain but "rational" as the integers, so a
    # certificate edited to say "2x = 1 has no REAL solution" verified, with
    # its integer argument -- and x = 1/2 is one.
    if (p.get("domain") not in ("rational", "integer")
            or p.get("status") not in (linsolve.NONE, linsolve.UNIQUE, linsolve.MANY)):
        return VerifyReport(False, "linear_system", True, checks=[(
            t("verify.solve.status"), False,
            "{} / {}".format(p.get("status"), p.get("domain")))])

    if p["status"] == linsolve.NONE:
        # WHICH argument is required is decided by the DOMAIN, not by which
        # evidence happens to be in the payload. Reading it off the payload
        # let a certificate claiming "no rational solution" verify by an
        # INTEGER argument once the witness was deleted -- and those are
        # different claims, the integer one being strictly weaker.
        if p["domain"] == "rational":
            # `y.A = 0` and `y.b != 0`: the negative result, made checkable.
            y = [Fraction(v) for v in (p.get("witness") or [])]
            ok = False
            if y and len(y) == len(A):
                cols = list(zip(*A))
                ok = (all(sum((a * c for a, c in zip(y, col)), Fraction(0)) == 0
                          for col in cols)
                      and sum((a * c for a, c in zip(y, b)), Fraction(0)) != 0)
            checks.append((t("verify.solve.witness"), ok,
                           t("verify.solve.no_solution")))
        else:
            # Over Z there is no such row vector -- `2x = 1` has no rational
            # obstruction at all -- so the decision rests on the invariant
            # factors, and it is redone rather than believed.
            checks.append((t("verify.solve.integer_blocked"),
                           _integer_unsolvable(A, b),
                           t("verify.solve.blocked",
                             values=", ".join(map(str, p.get("invariants")
                                                  or [])) or "-")))
        return VerifyReport(
            all(c[1] for c in checks), "linear_system", True, checks=checks,
            warnings=[t("verify.solve.scope")],
            method_key="verify.solve.method",
            detail=t("verify.solve.none", rows=len(A), cols=m))

    x = [Fraction(v) for v in p["solution"]]
    checks.append((t("verify.solve.satisfies"),
                   len(x) == m and linsolve.multiply(A, x) == b,
                   t("verify.solve.product", rows=len(A), cols=m)))

    if p["domain"] == "integer":
        checks.append((t("verify.solve.integral"),
                       all(v.denominator == 1 for v in x),
                       t("verify.solve.entries", n=len(x))))

    kernel = [[Fraction(v) for v in k] for k in p["kernel"]]
    zero = [Fraction(0)] * len(A)
    # Each vector has `columns` entries: `multiply` pairs by `zip`, and a
    # short vector was read on its prefix -- `[0, 1]` for a 3-column system.
    checks.append((t("verify.solve.kernel"),
                   all(len(k) == m for k in kernel)
                   and all(linsolve.multiply(A, k) == zero for k in kernel),
                   t("verify.solve.kernel_size", n=len(kernel))))

    # The rank is DERIVED, not read: a payload claiming a smaller rank would
    # be claiming a bigger solution set than the system has.
    rank = _rational_rank(A)
    checks.append((t("verify.solve.rank"), rank == p["rank"],
                   t("verify.solve.rank_is", r=rank, cols=m)))
    # The kernel is a BASIS: as many vectors as the nullity, and independent.
    # Counting them was the whole check, so `[[0,1,0],[0,1,0]]` -- two
    # vectors, one direction -- passed for a nullity of two and the solution
    # set it described was a line where the system has a plane. Over Z it
    # must also be integral and SATURATED: `[[0, 2]]` spans only the even
    # values, and the parametrisation missed every odd one. A full-rank
    # integer sublattice of the kernel lattice is all of it exactly when its
    # Smith invariants are all 1.
    basis_ok = (all(len(k) == m for k in kernel)
                and len(kernel) == m - rank
                and (not kernel or _rational_rank(kernel) == len(kernel)))
    if basis_ok and p["domain"] == "integer" and kernel:
        from .lattice import smith

        basis_ok = (all(v.denominator == 1 for k in kernel for v in k)
                    and all(d == 1 for d in smith(
                        [[int(v) for v in k] for k in kernel])["invariants"]))
    checks.append((t("verify.solve.basis"), basis_ok,
                   t("verify.solve.basis_detail", n=len(kernel),
                     nullity=m - rank)))
    # The words a reader quotes, from what was derived: `unique` exactly when
    # the rank is full -- over Z too, where it was read off the length of the
    # kernel list, so an empty list made any system "unique" -- and a domain
    # the checks above know.
    free = rank < m
    checks.append((t("verify.solve.status"),
                   p["domain"] in ("rational", "integer")
                   and p["status"] == (linsolve.MANY if free else linsolve.UNIQUE),
                   "{} / {}".format(p["status"], p["domain"])))

    warnings = [t("verify.solve.scope")]
    if p["status"] == linsolve.MANY:
        warnings.append(t("verify.solve.many", n=len(kernel)))
    return VerifyReport(
        all(c[1] for c in checks), "linear_system", True, checks=checks,
        warnings=warnings, method_key="verify.solve.method",
        detail=t("verify.solve.detail", status=p["status"], rows=len(A),
                 cols=m, domain=p["domain"]),
    )


def _rational_rank(A) -> int:
    from fractions import Fraction

    from . import linsolve

    _aug, _T, pivots = linsolve._rref(A, [Fraction(0)] * len(A))
    return len(pivots)


def _integer_unsolvable(A, b) -> bool:
    """Redo the Smith decision rather than take the payload's word."""
    from . import linsolve

    try:
        return linsolve.solve_integer(A, b)["status"] == linsolve.NONE
    except linsolve.NotSolvable:
        return False


def _verify_equitable_quotient(cert, limits) -> VerifyReport:
    """Rebuild the quotient from the class data, and redo the double count."""
    from fractions import Fraction

    from . import equitable, tree

    p = cert.payload
    N = {k: int(v) for k, v in p["N"].items()}
    M = {k: int(v) for k, v in p["M"].items()}
    B = {tuple(k.split("|", 1)): Fraction(v) for k, v in p["B"].items()}
    H = {tuple(k.split("|", 1)): Fraction(v) for k, v in p["H"].items()}
    checks = []

    # 1. the double count. Both regularities were established against the
    # physical matrix when this was produced; that they COHERE is arithmetic,
    # and it is what catches one of them having been used as the other.
    # THE CLASSES ARE THE SIZES the double count uses: each class has N[i]
    # (or M[j]) members, none in two classes, and the physical totals are the
    # sums. They were carried as the partition and compared with nothing.
    def _classes_ok(classes, sizes, total):
        members = [m for ms in (classes or {}).values() for m in ms]
        return (sorted(classes or {}) == sorted(sizes)
                and all(len(classes[k]) == sizes[k] for k in sizes)
                and len(set(members)) == len(members) == total
                and sum(sizes.values()) == total)

    checks.append((t("verify.quotient.classes"),
                   _classes_ok(p.get("row_classes"), N, p.get("physical_rows"))
                   and _classes_ok(p.get("column_classes"), M,
                                   p.get("physical_columns")),
                   "{} / {}".format(p.get("physical_rows"), p.get("physical_columns"))))

    off = [(i, j) for (i, j) in set(B) | set(H)
           if N[i] * H.get((i, j), Fraction(0))
           != M[j] * B.get((i, j), Fraction(0))]
    checks.append((t("verify.quotient.double_count"), not off,
                   t("verify.quotient.identities",
                     n=len(set(B) | set(H)),
                     bad=", ".join("{}|{}".format(*x) for x in off[:2]) or "-")))

    # 2. the quotient is REBUILT from B, N, the capacities and the weights,
    # not read from the payload.
    data = {"rows": {i: [None] * n for i, n in N.items()},
            "columns": {j: [None] * m for j, m in M.items()},
            "B": B, "N": N, "M": M,
            "capacities": {i: Fraction(v)
                           for i, v in p["capacities"].items()},
            "weights": {j: Fraction(v) for j, v in p["weights"].items()},
            "senses": p["senses"],
            "bounds": {j: tuple(v) if v else None
                       for j, v in (p.get("bounds") or {}).items()}}
    for j in data["columns"]:
        data["bounds"].setdefault(j, None)
    want = equitable.quotient(_sense_holder(p["sense"]), data)
    checks.append((t("verify.quotient.rebuilt"),
                   _same_system(tree.system_of(want), p["quotient"]),
                   t("verify.quotient.shape",
                     rows=len(N), cols=len(M),
                     prows=p["physical_rows"], pcols=p["physical_columns"])))

    # 3. `Proj(Lift(z)) = z` is an identity about the fibre sizes, and a
    # class of size zero would make lifting a division by nothing.
    empty = sorted(j for j, m in M.items() if m <= 0)
    checks.append((t("verify.quotient.roundtrip"),
                   not empty and not p.get("roundtrip_failures"),
                   t("verify.quotient.fibres", n=len(M),
                     bad=", ".join(empty[:3]) or "-")))

    return VerifyReport(
        all(c[1] for c in checks), "equitable_quotient", True, checks=checks,
        warnings=[t("verify.quotient.scope"),
                  t("verify.quotient.integrality")],
        method_key="verify.quotient.method",
        detail=t("verify.quotient.detail", rows=len(N), cols=len(M),
                 prows=p["physical_rows"], pcols=p["physical_columns"]),
    )


class _sense_holder:
    """The two fields `equitable.quotient` reads off the physical program."""

    def __init__(self, sense):
        self.sense = sense
        self.title = ""


def _verify_toric_cone(cert, limits) -> VerifyReport:
    """Redo every number from the generators: none of it needs a solver."""
    from fractions import Fraction

    from . import toric

    p = cert.payload
    rays = {n: list(map(int, v)) for n, v in p["rays"].items()}
    order = list(p["order"])
    basis = p.get("lattice")
    checks = []
    # One length for every vector in the lattice's space.
    dims = {len(v) for v in rays.values()}
    dims |= {len(v) for v in (basis or [])}
    if p.get("height_functional") is not None:
        dims.add(len(p["height_functional"]))
    if len(dims) > 1 or sorted(order) != sorted(rays):
        return VerifyReport(False, "toric_cone", True, checks=[(
            t("verify.toric.shapes"), False, ", ".join(map(str, sorted(dims))))])

    # 1. the multiplicity, in the lattice the payload says it is about
    try:
        mult = toric.multiplicity(rays, order, basis)
        ok = str(mult["value"]) == str(p["multiplicity"])
    except toric.NotToric:
        # No multiplicity is a legitimate answer -- a non-simplicial cone has
        # none in this sense -- and the certificate has to have SAID so.
        ok = p.get("multiplicity") is None
    checks.append((t("verify.toric.multiplicity"), ok,
                   t("verify.toric.index", value=str(p["multiplicity"]),
                     where=p.get("multiplicity_in", "?"))))

    # 2. primitivity, per generator, in that same lattice -- and the relative
    # matrix comes out of the same coordinates, so it is recomputed here
    # rather than read back. A stored matrix nobody recomputes is a matrix
    # anybody can edit, and this one is what a change of basis is built from.
    bad, recomputed = [], []
    for name in order:
        coords = toric.in_lattice(rays[name], basis)
        recomputed.append(None if coords is None
                          else [Fraction(c) for c in coords])
        got = None if coords is None else int(toric.content(
            [Fraction(c).numerator for c in coords]))
        if got != p["primitive"].get(name):
            bad.append(name)
    checks.append((t("verify.toric.primitive"), not bad,
                   t("verify.toric.contents",
                     n=sum(1 for v in p["primitive"].values() if v == 1),
                     total=len(order))))

    rel = p.get("relative")
    if rel is not None:
        want = (None if any(r is None for r in recomputed)
                else [[str(c) for c in row] for row in recomputed])
        checks.append((t("verify.toric.relative"), rel.get("matrix") == want,
                       t("verify.toric.relative_detail",
                         rows=len(rel.get("matrix") or []),
                         cols=len((rel.get("matrix") or [[]])[0]))))

    # 3. the height functional, and the pairing it has to satisfy
    u = p.get("height_functional")
    if u is None:
        checks.append((t("verify.toric.no_height"),
                       toric.height_functional(rays, order) is None,
                       t("verify.toric.height_absent")))
    else:
        vec = [Fraction(v) for v in u]
        ones = all(toric.pairing(vec, rays[n]) == 1 for n in order)
        checks.append((t("verify.toric.height"), ones,
                       t("verify.toric.height_is",
                         values=", ".join(u[:4]))))

        # 4. every discrepancy is the pairing minus one, recomputed
        wrong = [n for n in order
                 if str(toric.pairing(vec, rays[n]) - 1)
                 != str(p["discrepancies"].get(n))]
        for name, entry in (p.get("subdivision") or {}).items():
            if "discrepancy" in entry:
                got = toric.pairing(vec, [int(c) for c in entry["coords"]]) - 1
                if str(got) != str(entry["discrepancy"]):
                    wrong.append(name)
        checks.append((t("verify.toric.discrepancy"), not wrong,
                       t("verify.toric.discrepancies",
                         n=len(p["discrepancies"]) + len(p.get("subdivision")
                                                         or {}),
                         bad=", ".join(wrong[:3]) or "-")))

    # THE CONCLUSIONS, recomputed. `regular`, `height_one`, `crepant`, the
    # heights, the determinant and the rest are what a reader quotes -- and
    # several are what a formalisation of smoothness rests on -- and they
    # were carried beside the checks above and compared with nothing. The
    # whole report is rebuilt by the producer's own `certify` and compared
    # field by field.
    from types import SimpleNamespace

    try:
        again = toric.certify(SimpleNamespace(
            rays=p["rays"], order=order, lattice=basis,
            subdivision={n: e["coords"] for n, e in
                         (p.get("subdivision") or {}).items()}))
        fields = ("dimension", "multiplicity", "determinant",
                  "multiplicity_in", "regular", "height_one", "height_unique",
                  "heights", "discrepancies", "crepant",
                  "generators_at_height_one", "outside_lattice", "primitive",
                  "height_functional")
        off = [f for f in fields
               if json.loads(json.dumps(again.get(f))) != p.get(f)]
        sub_off = [n for n, e in (again.get("subdivision") or {}).items()
                   if json.loads(json.dumps(e)) != (p.get("subdivision") or {}).get(n)]
        if sorted(again.get("subdivision") or {}) != sorted(p.get("subdivision") or {}):
            sub_off.append("subdivision")
        off += sub_off
    except toric.NotToric as e:
        off = ["{}: {}".format(type(e).__name__, e)]
    checks.append((t("verify.toric.summaries"), not off,
                   ", ".join(off[:4]) or "-"))

    return VerifyReport(
        all(c[1] for c in checks), "toric_cone", True, checks=checks,
        warnings=[t("verify.toric.scope"), t("verify.toric.lattice",
                                             where=p.get("multiplicity_in",
                                                         "?"))],
        method_key="verify.toric.method",
        detail=t("verify.toric.detail", n=len(order),
                 dim=p["dimension"], mult=str(p["multiplicity"])),
    )


def _verify_capacity_profile(cert, limits) -> VerifyReport:
    """Redo the whole profile from the columns. No solver, and no belief.

    The payload carries duals and sources; both are re-checked against the
    columns, the segment arithmetic is recomputed, and coverage is re-derived.
    A profile that no longer holds is refused, and so is one whose stated
    piecewise form disagrees with what its own duals give.
    """
    from fractions import Fraction
    from types import SimpleNamespace

    from . import profile as pr

    p = cert.payload
    rebuilt = SimpleNamespace(
        columns=p["columns"], gain=p["gain"], capacity=p["capacity"],
        parameter=p["parameter"],
        domain=(p["domain"]["lo"], p["domain"]["hi"]),
        segments=[{"from": s["from"], "to": s["to"], "dual": s["dual"]}
                  for s in p["segments"]],
        sources={at: e["mass"] for at, e in (p.get("sources") or {}).items()},
        title="")
    try:
        got = pr.certify(rebuilt)
    except pr.NotAProfile as e:
        return VerifyReport(False, "capacity_profile", True,
                            detail=str(e))

    # Each segment's stated line -- what a reader quotes -- is the one its
    # dual gives, recomputed: it was carried and compared with nothing.
    stated = sorted(p["segments"], key=lambda s: Fraction(s["from"]))
    keys = ("alpha", "beta", "at_from", "at_to")
    lines_ok = len(stated) == len(got["segments"]) and all(
        all(str(a.get(k)) == str(b.get(k)) for k in keys)
        for a, b in zip(stated, got["segments"]))

    checks = [
        (t("verify.profile.lines"), lines_ok, str(len(stated))),
        (t("verify.profile.dual"),
         all(f["why"] not in ("dual_infeasible", "negative_price")
             for f in got["failures"]),
         t("verify.profile.columns", n=len(p["columns"]),
           s=len(p["segments"]))),
        (t("verify.profile.sources"),
         all(f["why"] != "source_infeasible" for f in got["failures"]),
         t("verify.profile.at", n=len(p.get("sources") or {}))),
        (t("verify.profile.meet"),
         all(f["why"] not in ("bound_and_source_disagree", "no_source_at")
             for f in got["failures"]),
         t("verify.profile.equality")),
        (t("verify.profile.cover"),
         all(f["why"] != "not_covered" for f in got["failures"]),
         t("verify.profile.domain", lo=p["domain"]["lo"],
           hi=p["domain"]["hi"])),
        (t("verify.profile.concave"),
         all(f["why"] != "not_concave" for f in got["failures"]),
         t("verify.profile.slopes",
           values=", ".join(s["beta"] for s in p["segments"][:4]))),
        # And the stated shape has to be the shape the duals actually give.
        (t("verify.profile.stated"),
         got["piecewise"] == p["piecewise"] and got["holds"]
         and p.get("holds") is True,
         t("verify.profile.pieces", n=len(p["piecewise"]))),
        # THE BOOKKEEPING, recomputed. Each of these was found by the
        # adversarial suite: a derived list that nobody re-derives, and a
        # source whose own `at` need not match the capacity it is filed under.
        # Both are edits that leave every other number looking right.
        # `value` and `parameter_load` of each source too: derived from the
        # masses, shown to the reader, and editable to anything -- 108/5
        # changed to 0 verified as complete.
        (t("verify.profile.bookkeeping"),
         got["breakpoints"] == p.get("breakpoints")
         and all(e.get("at") == at
                 and str(e.get("value")) == str(got["sources"].get(at, {}).get("value"))
                 and str(e.get("parameter_load"))
                 == str(got["sources"].get(at, {}).get("parameter_load"))
                 for at, e in (p.get("sources") or {}).items()),
         t("verify.profile.derived", n=len(p.get("breakpoints") or []))),
    ]

    return VerifyReport(
        all(c[1] for c in checks), "capacity_profile", True, checks=checks,
        warnings=[t("verify.profile.scope")],
        method_key="verify.profile.method",
        detail=t("verify.profile.detail", param=p["parameter"],
                 lo=p["domain"]["lo"], hi=p["domain"]["hi"],
                 n=len(p["segments"])),
    )


def _zero_combination(A, c) -> bool:
    """Non-negative integers, not all zero, with `sum c_i a_i = 0`."""
    try:
        c = [int(x) for x in c]
    except (TypeError, ValueError):
        return False
    if len(c) != len(A) or any(x < 0 for x in c) or not any(c):
        return False
    return all(sum(c[j] * A[j][r] for j in range(len(A))) == 0
               for r in range(len(A[0]) if A else 0))


def _verify_state_closure(cert, limits) -> VerifyReport:
    """Build the model from its data, list its targets, and play every
    exclusion again. What the certificate says of itself -- closed, the
    residual, the counts -- is compared with that and never read."""
    from . import closure as C

    p = cert.payload
    checks = []

    def report(ok, detail, warnings=()):
        return VerifyReport(ok, "state_closure", True, checks=checks,
                            warnings=list(warnings),
                            method_key="verify.closure.method", detail=detail)

    try:
        model = C.model_of(p["model"])
        targets = model.targets()
        same = model.data == p["model"]
        rounds = C.read_rounds(p["rounds"])
    except C.BadModel as e:
        checks.append((t("verify.closure.model"), False, str(e)))
        return report(False, str(e))
    checks.append((t("verify.closure.model"), same,
                   t("verify.closure.model_detail", n=len(targets))))
    rep = C.replay(model, rounds)
    n = rep["counts"]
    checks.append((t("verify.closure.rounds"), rep["problem"] is None,
                   rep["problem"] or t("verify.closure.rounds_detail",
                                       k=n["exclusions"], rounds=len(rounds),
                                       responses=n["responses"])))
    left = [s for s in targets if s not in rep["excluded"]]
    closed = rep["problem"] is None and not left
    checks.append((t("verify.closure.coverage"),
                   p.get("closed") is closed and p.get("residual") == left,
                   t("verify.closure.coverage_detail", left=len(left),
                     n=len(targets))))
    if p.get("closed") is not True:
        # NOT CLOSED is a claim too: a set of states that keeps the residual
        # ones in, whatever the move.
        live = p.get("live")
        why = C.check_live(model, live, rep["excluded"])
        if not why and not (left and set(left) <= set(live)):
            why = t("closure.live.targets")
        checks.append((t("verify.closure.live"), not why,
                       why or t("verify.closure.live_detail", n=len(live))))
    else:
        checks.append((t("verify.closure.live"), p.get("live") == {}, "-"))
    checks.append((t("verify.closure.counts"), p.get("counts") == n,
                   t("verify.closure.counts_detail", **n)))
    warnings = []
    if getattr(model, "assumed", False):
        warnings.append(_note("assumed", "verify.closure.table"))
    return report(all(c[1] for c in checks),
                  t("verify.closure.closed" if closed else "verify.closure.open",
                    n=len(targets), left=len(left)), warnings)


def _verify_assignment(cert, limits) -> VerifyReport:
    """Every item to an allowed receiver, no receiver over capacity, and the
    Hall bound of `U` recounted and met. Counting only."""
    from . import assignment

    p = cert.payload
    got = assignment.check(p)
    b = got["bound"] or {}
    checks = [
        (t("verify.assign.legal"), not got["legal"],
         "; ".join(got["legal"][:3]) or t("verify.assign.placed", n=got["size"])),
        (t("verify.assign.hall"), not got["hall"],
         "; ".join(got["hall"][:2]) or t(
             "verify.assign.hall_detail", cap=b.get("capacity"),
             free=b.get("not_confined"), value=b.get("value"))),
    ]
    size = got["size"]
    if "resources" in p:
        # PHYSICAL: the assignment that counts is the one with no resource
        # repeated on a receiver; the relaxation's (above) only bounds it.
        phys = assignment.check_physical(p)
        size = int((p.get("physical") or {}).get("size", 0) or 0)
        checks.append((t("verify.assign.physical"), not phys,
                       "; ".join(phys[:3]) or t("verify.assign.physical_detail",
                                                n=size, bound=b.get("value"))))
        try:
            items, _allow, _caps = assignment.normalise(
                p["items"], p["allowed"], p["capacities"])
            res = assignment.normalise_resources(items, p.get("resources"))
            relax = {str(k): str(v) for k, v in (p.get("assignment") or {}).items()}
            clash = [[r, s, its] for r, s, its in assignment.collisions(relax, res)]
            declared = [[str(c[0]), str(c[1]), sorted(map(str, c[2]))] for c in
                        (p.get("physical") or {}).get("relaxation_collisions") or []]
            same = declared == clash
        except (assignment.NotAnAssignment, KeyError, TypeError, IndexError) as e:
            clash, same = [str(e)], False
        checks.append((t("verify.assign.relaxation_collisions"), same,
                       str(len(clash))))
    target = p.get("target")
    if target is not None:
        met = size >= int(target)
        checks.append((t("verify.assign.target"),
                       bool(p.get("reached")) == met,
                       t("verify.assign.target_detail", size=size,
                         target=target)))
    ok = got["ok"] and all(c[1] for c in checks)
    return VerifyReport(ok, "assignment", True, checks=checks,
                        method_key="verify.assign.method",
                        detail=t("verify.assign.detail", n=size,
                                 items=len(p.get("items") or [])))


def _verify_construction(cert, limits) -> VerifyReport:
    """Every step re-derived from the data the certificate carries, in
    order, each able to use only what the steps before it established."""
    from . import construction as C

    p = cert.payload
    steps, report = C.run(p.get("graphs") or {}, p.get("steps") or [], limits,
                          None, prepare=False)
    checks, warnings = [], []
    for r in report:
        for label, ok, detail in r["rows"]:
            checks.append(("[{}] {}".format(r["id"], label), ok, detail))
        if r["degree"] == "relative" and r["ok"]:
            warnings.append(_note("assumed", "verify.construction.relative", step=r["id"],
                                  why=(r["outputs"] or {}).get("relative_because") or "-"))
    # THE SUMMARY IS RECOMPUTED, not read: each step's contract, verdict,
    # degree and what it established, as the checks above found them.
    from .engines.construction import _plain

    # A later version may establish MORE per step (0.35.1 added the typed
    # `established` and the binding's status): every output the summary
    # declares must be recomputed equal; one it does not declare is new.
    declared = p.get("summary") or []
    same = len(declared) == len(report)
    for d, r in zip(declared, report):
        again = _plain(r["outputs"])
        outs = d.get("outputs") if isinstance(d, dict) else None
        same = same and isinstance(outs, dict) and all(
            [d.get(k) for k in ("id", "contract", "ok", "degree")]
            == [r["id"], r["contract"], r["ok"], r["degree"]] for _ in [0]) and all(
            k in again and again[k] == v for k, v in outs.items())
    checks.append((t("verify.construction.steps"), same, str(len(report))))
    warnings.append(t("verify.construction.meaning"))
    degree = C.degree_of(report)
    ok = all(c[1] for c in checks)
    return VerifyReport(ok, "construction", degree == "complete", checks=checks,
                        warnings=warnings, method_key="verify.construction.method",
                        detail=t("verify.construction.detail", n=len(report),
                                 conclusion=p.get("conclusion") or "-"))


def _verify_pinned_value(cert, limits) -> VerifyReport:
    """Both halves re-verified, both about the payload's graph, and the
    bounds recomputed from what they certify."""
    from . import pin as P

    p = cert.payload
    labels = {"upper": "verify.pin.upper", "lower": "verify.pin.lower",
              "same_graph": "verify.pin.same_graph",
              "assumption": "verify.pin.assumption",
              "bounds": "verify.pin.bounds", "pinned": "verify.pin.pinned"}
    try:
        rows = P.check(p, limits)
    except (P.NotAPin, KeyError, TypeError, ValueError, ZeroDivisionError) as e:
        return VerifyReport(False, "pinned_value", True, checks=[(
            t("verify.pin.readable"), False, "{}: {}".format(type(e).__name__, e))])
    checks = [(t(labels[k]), ok, str(d)) for k, ok, d in rows]
    warnings = []
    if (p.get("lower") or {}).get("kind") == "lp_dual":
        warnings.append(_note("assumed", "verify.pin.assumed",
                              text=p.get("assumption") or "-"))
    sub_free = all(Certificate.from_dict(p[k]).solver_free for k in ("upper", "lower"))
    b = p.get("bounds") or {}
    return VerifyReport(
        all(c[1] for c in checks), "pinned_value", sub_free, checks=checks,
        warnings=warnings, method_key="verify.pin.method",
        detail=t("verify.pin.detail_pinned" if p.get("pinned") else "verify.pin.detail_range",
                 value=b.get("upper"), lower=b.get("lower"), upper=b.get("upper"),
                 n=len(p.get("edges") or []),
                 r="" if p.get("max_size") is None else "_{}".format(p["max_size"])))


def _verify_bound_step(cert, limits) -> VerifyReport:
    """The chain recomputed from the bound and the substitutions; every sign
    re-verified and tied to the rational function it must be about."""
    from fractions import Fraction

    from . import boundstep as BS
    from .polynomials import Poly

    p = cert.payload
    checks = []
    try:
        ring = tuple(p["parameters"])
        box = {n: [str(Fraction(lo)), str(Fraction(hi))] for n, (lo, hi) in p["box"].items()}
        one = Poly.const(ring, 1)
        cur = BS.normal(BS.parse(ring, p["bound"]))
        region = {n: Poly.parse(ring, g) for n, g in (p.get("conditions") or {}).items()}

        def tied(sub_cert, want, with_region):
            d = sub_cert if isinstance(sub_cert, dict) else {}
            sp = d.get("payload") or {}
            rep = verify(Certificate.from_dict(d), limits)
            same_box = {n: [str(Fraction(lo)), None if hi is None else str(Fraction(hi))]
                        for n, (lo, hi) in (sp.get("box") or {}).items()} == box
            want_region = region if with_region else {}
            same_region = {n: Poly.parse(ring, g) for n, g in
                           (sp.get("region") or {}).items()} == want_region
            return (d.get("kind") == "polynomial_nonneg" and rep.ok and same_box
                    and same_region and BS.same_rat(BS.rat_of_nonneg(sp), BS.normal(want)),
                    sp.get("holds"))

        for st in p["steps"]:
            var = st["var"]
            if var not in ring:
                raise ValueError(var)
            u = BS.normal(BS.parse(ring, st["upper"]))
            ok_m, holds_m = tied(st["monotone"], BS.diff(cur, var), False)
            lo, hi = (Fraction(x) for x in p["box"][var])
            if len(st["within"]) != 2:
                raise ValueError("within")
            ok_lo, h_lo = tied(st["within"][0], BS.sub(u, (Poly.const(ring, lo), one)), False)
            ok_hi, h_hi = tied(st["within"][1], BS.sub((Poly.const(ring, hi), one), u), False)
            checks.append((t("verify.step.substitution", var=var),
                           ok_m and ok_lo and ok_hi and holds_m is True
                           and h_lo is True and h_hi is True, var))
            cur = BS.normal(BS.subst(cur, var, u))
        checks.append((t("verify.step.follows"),
                       BS.same_rat(cur, BS.normal(BS.parse(ring, p["follows"]))), ""))
        concl = BS.normal(BS.parse(ring, p["conclude"]))
        ok_c, holds_c = tied(p["comparison"], BS.sub(concl, cur), True)
        checks.append((t("verify.step.comparison"), ok_c and holds_c is p.get("holds")
                       and isinstance(p.get("holds"), bool), str(p.get("holds"))))
    except (KeyError, TypeError, ValueError, IndexError, ZeroDivisionError) as e:
        checks.append((t("verify.step.shape"), False, "{}: {}".format(type(e).__name__, e)))
    return VerifyReport(all(c[1] for c in checks), "bound_step", True, checks=checks,
                        detail=t("verify.step.detail", n=len(p.get("steps") or []),
                                 holds=str(p.get("holds"))))


def _verify_role_transport(cert, limits) -> VerifyReport:
    """Every part redone from the edges, the roles and the permutation."""
    from . import roles as R

    p = cert.payload
    try:
        E, V, before, after, sigma, props = R.normalise(
            p["edges"], p["vertices"], p["roles"], p["roles_after"],
            p["mapping"], p["properties"])
        got = R.check(E, V, before, after, sigma, props)
    except (KeyError, TypeError, ValueError, R.NotRoles) as e:
        return VerifyReport(False, "role_transport", True, checks=[(
            t("verify.roles.shape"), False, "{}: {}".format(type(e).__name__, e))])
    # THE GRAPH AS THE ENGINE WROTE IT: each edge once, sorted, and exactly
    # the vertices the edges and roles name. A duplicated edge or a vertex
    # renamed in one list only read as the same graph and verified.
    canonical = (p["edges"] == sorted(sorted(e) for e in E)
                 and p["vertices"] == V
                 and p["roles"] == before and p["roles_after"] == after
                 and p["properties"] == props
                 and len({json.dumps(x) for x in props}) == len(props))
    checks = [
        (t("verify.roles.canonical"), canonical, str(len(E))),
        (t("verify.roles.bijective"), got["bijective"], str(len(V))),
        (t("verify.roles.automorphism"), got["automorphism"],
         t("verify.roles.edges", n=len(E))),
        (t("verify.roles.onto"), got["roles_onto"], ", ".join(sorted(before))),
    ]
    for r in got["properties"]:
        checks.append((t("verify.roles.property", prop=" ".join(
            x if isinstance(x, str) else "[" + ", ".join(x) + "]" for x in r["property"])),
            r["before"] is True and r["after"] is True, ""))
    claimed = p.get("results")
    checks.append((t("verify.roles.results"), claimed == got["properties"], ""))
    return VerifyReport(all(c[1] for c in checks), "role_transport", True,
                        checks=checks,
                        detail=t("verify.roles.detail", n=len(V), m=len(E),
                                 k=len(props)))


def _verify_conditioned_cover(cert, limits) -> VerifyReport:
    """The tiling, every leaf's reason, and the counterexample, redone."""
    from fractions import Fraction

    from . import covering as C
    from .parametric import evaluate
    from .polynomials import Poly

    p = cert.payload
    checks, warnings = [], []
    try:
        ring = tuple(p["parameters"])
        domain = C._box(p["domain"], ring)
        conds = [(n, Poly.parse(ring, g)) for n, g in sorted((p.get("conditions") or {}).items())]
        obls = [(n, o["relation"], Poly.parse(ring, o["poly"]))
                for n, o in sorted((p.get("obligations") or {}).items())]
        if any(rel not in (">", ">=") for _n, rel, _p in obls) or not obls:
            raise ValueError("relation")
        leaves = [(C._box(l["box"], ring), l["by"], l.get("name")) for l in p["leaves"]]
    except (KeyError, TypeError, ValueError, ZeroDivisionError, C.NotACovering) as e:
        return VerifyReport(False, "conditioned_cover", True, checks=[(
            t("verify.covering.shape"), False, "{}: {}".format(type(e).__name__, e))])
    ok_t, why = C.tiles(domain, [b for b, _by, _n in leaves])
    checks.append((t("verify.covering.tiles"), ok_t, why or str(len(leaves))))
    by_o = {n: (rel, q) for n, rel, q in obls}
    by_c = dict(conds)
    bad, unresolved = [], 0
    for b, by, name in leaves:
        if by == "obligation":
            ok = name in by_o and C.holds(by_o[name][1], by_o[name][0], b)
        elif by == "excluded":
            ok = name in by_c and C.excludes(by_c[name], b)
        elif by == "unresolved":
            ok, unresolved = name is None, unresolved + 1
        else:
            ok = False
        if not ok:
            bad.append(str(C._text(b)))
    checks.append((t("verify.covering.reasons"), not bad,
                   ", ".join(bad[:2]) or t("verify.covering.counts", n=len(leaves),
                                           unresolved=unresolved)))
    ce = p.get("counterexample")
    if ce is not None:
        try:
            pt = {n: Fraction(ce["point"][n]) for n in ring}
            inside = all(domain[n][0] <= pt[n] <= domain[n][1] for n in ring)
            meets = all(evaluate(g, pt) >= 0 for _n, g in conds)
            fails = all((evaluate(q, pt) <= 0) if rel == ">" else (evaluate(q, pt) < 0)
                        for _n, rel, q in obls)
            ok_ce = inside and meets and fails
        except (KeyError, TypeError, ValueError, ZeroDivisionError):
            ok_ce = False
        checks.append((t("verify.covering.counterexample"), ok_ce, str(ce.get("point"))))
    want = False if ce is not None else (None if unresolved else True)
    checks.append((t("verify.covering.holds"), p.get("holds") is want, str(want)))
    if unresolved and ce is None:
        warnings.append(_note("partial", "verify.covering.unresolved", n=unresolved))
    return VerifyReport(all(c[1] for c in checks), "conditioned_cover", True,
                        checks=checks, warnings=warnings,
                        detail=t("verify.covering.detail", n=len(leaves),
                                 obligations=", ".join(n for n, _r, _q in obls)))


def _verify_polynomial_nonneg(cert, limits) -> VerifyReport:
    """The tree's leaves recomputed, or the counterexample evaluated."""
    from fractions import Fraction

    from . import bernstein
    from .parametric import evaluate
    from .polynomials import Poly

    p = cert.payload
    checks, warnings = [], []
    try:
        ring = tuple(p["parameters"])
        poly = Poly.parse(ring, p["poly"])
        if any(len(p["box"][n]) != 2 for n in ring):
            raise ValueError("box")
        box = {n: (Fraction(p["box"][n][0]),
                   None if p["box"][n][1] is None else Fraction(p["box"][n][1]))
               for n in ring}
        if set(p["box"]) != set(ring) or any(
                hi is not None and hi < lo for lo, hi in box.values()):
            raise ValueError("box")
        conditions = [(n, Poly.parse(ring, g))
                      for n, g in sorted((p.get("region") or {}).items())]
        holds = p["holds"]
        if not isinstance(holds, bool):
            raise ValueError("holds")
        open_end = any(hi is None for _lo, hi in box.values())
        cl = p.get("cleared")
        if cl is not None:
            # N / D, cleared: the certified polynomial IS the orientation
            # times N, and the orientation times D is > 0 on the whole box,
            # leaf by leaf.
            num = Poly.parse(ring, cl["numerator"])
            den = Poly.parse(ring, cl["denominator"])
            o = cl.get("orientation")
            ok_c = (o in (1, -1) and not open_end and den.degree > 0
                    and poly == num.scaled(o)
                    and bernstein.check_positive(den.scaled(o), box,
                                                 cl.get("denominator_tree")))
            checks.append((t("verify.nonneg.cleared"), ok_c,
                           "{} {} 0".format(den, ">" if o == 1 else "<")))
        if holds and open_end:
            # The shift test re-derived: no tree can cover an infinite box,
            # and a tree offered for one is not read.
            from .parametric import ray_check

            ray = p.get("ray")
            if not isinstance(ray, dict) or not isinstance(
                    ray.get("multipliers"), dict):
                raise ValueError("ray")
            ok, why = ray_check(poly, box, conditions, ray["multipliers"])
            checks.append((t("verify.nonneg.ray"), ok, why))
        elif holds:
            terms = dict(bernstein.region_terms(conditions)) if conditions else None
            ok = bernstein.check(poly, box, p.get("tree"), terms=terms)
            checks.append((t("verify.nonneg.tree"), ok,
                           t("verify.nonneg.tree_detail",
                             leaves=_tree_leaves(p.get("tree")))))
        else:
            pt = {n: Fraction(p["point"][n]) for n in ring}
            in_box = set(p["point"]) == set(ring) and all(
                box[n][0] <= pt[n] and (box[n][1] is None or pt[n] <= box[n][1])
                for n in ring)
            checks.append((t("verify.nonneg.in_box"), in_box,
                           ", ".join("{} = {}".format(n, x) for n, x in pt.items())))
            vals = {n: evaluate(g, pt) for n, g in conditions}
            checks.append((t("verify.nonneg.in_region"),
                           all(v >= 0 for v in vals.values()),
                           ", ".join("{} = {}".format(n, v) for n, v in vals.items())
                           or "-"))
            v = evaluate(poly, pt)
            checks.append((t("verify.nonneg.negative"),
                           v < 0 and Fraction(p["value"]) == v, str(v)))
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as e:
        return VerifyReport(False, "polynomial_nonneg", True, checks=checks + [(
            t("verify.nonneg.readable"), False, "{}: {}".format(type(e).__name__, e))])
    return VerifyReport(
        all(c[1] for c in checks), "polynomial_nonneg", True, checks=checks,
        warnings=warnings, method_key="verify.nonneg.method",
        detail=t("verify.nonneg.detail" if p["holds"] else "verify.nonneg.detail_refuted",
                 poly=str(poly) or "0",
                 box=", ".join("{} in [{}, +inf)".format(n, lo) if hi is None
                               else "{} in [{}, {}]".format(n, lo, hi)
                               for n, (lo, hi) in box.items()),
                 region="".join("; {} >= 0".format(g) for _n, g in conditions)))


def _tree_leaves(tree) -> int:
    if isinstance(tree, list) and len(tree) == 3:
        return _tree_leaves(tree[1]) + _tree_leaves(tree[2])
    return 1


def _verify_parametric_atlas(cert, limits) -> VerifyReport:
    """Every piece resolved and verified, all about one program and one
    claim, and the covering of the domain recomputed cell by cell."""
    from . import atlas as A

    p = cert.payload
    checks, warnings = [], []
    try:
        ring = tuple(p["parameters"])
        domain = A._box(p["domain"], ring)
        certs, missing = [], []
        for k, rec in enumerate(p["pieces"]):
            c, why = A.resolve(rec)
            certs.append(c)
            if c is None:
                missing.append("{}: {}".format(k, why))
        checks.append((t("verify.atlas.resolved"), not missing,
                       "; ".join(missing[:3]) or str(len(certs))))
        # Each piece's box as recorded must be the box its certificate is on.
        boxes_ok = all(c is None or A._text(A.piece_box(c.payload, ring))
                       == rec.get("box")
                       for c, rec in zip(certs, p["pieces"]))
        checks.append((t("verify.atlas.boxes"), boxes_ok, str(len(certs))))
        labels = {"kind": "verify.atlas.kind", "verified": "verify.atlas.verified",
                  "program": "verify.atlas.program", "claim": "verify.atlas.claim",
                  "region": "verify.atlas.region"}
        for label, ok, detail in A.check_pieces(p, certs, limits):
            checks.append((t(labels[label]), ok, detail))
        cov = A.cover(domain, A.boxes_of(p, certs), A.conditions_of(p))
        declared = p.get("coverage") or {}
        checks.append((t("verify.atlas.covered"),
                       cov["gaps"] == 0 and declared.get("cells") == cov["cells"]
                       and declared.get("excluded") == cov["excluded"],
                       t("verify.atlas.cells", cells=cov["cells"],
                         excluded=cov["excluded"], gaps=cov["gaps"])))
    except (A.NotAnAtlas, KeyError, TypeError, ValueError,
            ZeroDivisionError) as e:
        return VerifyReport(False, "parametric_atlas", True, checks=checks + [(
            t("verify.atlas.readable"), False,
            "{}: {}".format(type(e).__name__, e))])
    except A.CoverBudget:
        checks.append((t("verify.atlas.covered"), False, "budget"))
    for c in p.get("cited") or []:
        warnings.append(_note("assumed", "verify.atlas.cited", box=json.dumps(c["box"]),
                          source=c["source"]))
    if p.get("region"):
        warnings.append(t("verify.atlas.region_scope", n=len(p["region"])))
    return VerifyReport(
        all(c[1] for c in checks), "parametric_atlas", True, checks=checks,
        warnings=warnings, method_key="verify.atlas.method",
        detail=t("verify.atlas.detail", n=len(p.get("pieces") or []),
                 relation=p["claim"]["relation"],
                 domain=", ".join("{} in [{}, {}]".format(n, lo, hi)
                                  for n, (lo, hi) in p["domain"].items())))


def _verify_clique_lp(cert, limits) -> VerifyReport:
    """The support, the dual and the pricing search, all recomputed."""
    from . import colgen

    p = cert.payload
    try:
        rows = colgen.check(p)
    except (colgen.NotACliqueLP, KeyError, TypeError, ValueError,
            ZeroDivisionError) as e:
        return VerifyReport(False, "clique_lp", True, checks=[(
            t("verify.colgen.readable"), False, "{}: {}".format(
                type(e).__name__, e))])
    labels = {"shape": "verify.colgen.shape",
              "columns": "verify.colgen.columns",
              "primal": "verify.colgen.primal",
              "objective": "verify.colgen.objective",
              "dual_sign": "verify.colgen.dual_sign",
              "strong": "verify.colgen.strong",
              "pricing": "verify.colgen.pricing",
              "farkas_value": "verify.colgen.farkas_value",
              "farkas_pricing": "verify.colgen.farkas_pricing"}
    checks = [(t(labels[k]), ok, str(detail)) for k, ok, detail in rows]
    infeasible = "farkas" in p
    return VerifyReport(
        all(c[1] for c in checks), "clique_lp", True, checks=checks,
        warnings=[t("verify.colgen.scope")],
        method_key="verify.colgen.method",
        detail=t("verify.colgen.detail_infeasible" if infeasible
                 else "verify.colgen.detail",
                 n=len(p.get("vertices") or []),
                 m=len(p.get("edges") or []), problem=p.get("problem")),
    )


def _verify_affine_semigroup(cert, limits) -> VerifyReport:
    """Redo every claim from the generators. None of it needs a solver.

    The asymmetry worth knowing about: a POSITIVE membership claim is checked
    by one multiplication, and a NEGATIVE one is checked by redoing the search
    the certificate says was exhaustive. The second costs what the original
    cost -- which is the price of a negative that means anything.
    """
    from fractions import Fraction

    from . import semigroup as sg

    p = cert.payload
    order = list(p["order"])
    gens = {n: list(map(int, v)) for n, v in p["generators"].items()}
    A = [gens[n] for n in order]
    checks = []

    # 0. EVERY VECTOR HAS THE LENGTH ITS ROLE GIVES IT. The products below
    # pair entries with `zip`, which stops at the shorter of the two, so a
    # point with a coordinate dropped was checked on the coordinates it kept.
    d = len(A[0]) if A else 0
    k = len(A)
    wrong_len = [n for n in order if len(gens[n]) != d]
    if sorted(order) != sorted(gens) or len(set(order)) != len(order):
        wrong_len.append("order")
    if p.get("grading") is not None and len(p["grading"]) != d:
        wrong_len.append("grading")
    if p.get("not_pointed_witness") is not None \
            and len(p["not_pointed_witness"]) != k:
        wrong_len.append("not_pointed_witness")
    for name, e in sorted((p.get("points") or {}).items()):
        if len(e.get("point") or []) != d:
            wrong_len.append(name)
        if e.get("separating") is not None and len(e["separating"]) != d:
            wrong_len.append(name)
        for key in ("cone_coefficients", "group_coefficients",
                    "semigroup_coefficients"):
            if e.get(key) is not None and len(e[key]) != k:
                wrong_len.append(name)
        # A positive answer carries what shows it, or it is not one.
        if (e.get("in_semigroup") is True and e.get("semigroup_coefficients") is None) \
                or (e.get("in_cone") is True and e.get("cone_coefficients") is None
                    and e.get("semigroup_coefficients") is None) \
                or (e.get("in_group") is True and e.get("group_coefficients") is None
                    and e.get("semigroup_coefficients") is None):
            wrong_len.append(name)
    for name, e in sorted(((p.get("hilbert") or {}).get("elements") or {}).items()):
        if len(e.get("element") or []) != d:
            wrong_len.append(name)
    checks.append((t("verify.semigroup.shapes"), not wrong_len,
                   ", ".join(sorted(set(wrong_len))[:4]) or "-"))

    # 1. the grading, which is what makes every search below terminate
    u = p.get("grading")
    wit = p.get("not_pointed_witness")
    if u is None:
        # Not pointed is a claim and is checked like one: non-negative
        # integers, not all zero, combining the generators to zero. A
        # certificate from before 0.17 says False with no witness; it is
        # accepted, and the warning says what was never shown.
        pointed = p.get("pointed")
        if wit is not None:
            ok = pointed is False and _zero_combination(A, wit)
            detail = t("verify.semigroup.not_pointed_is",
                       values=", ".join(map(str, wit[:6])))
        else:
            ok = pointed in (None, False)
            detail = t("verify.semigroup.no_grading" if pointed is False
                       else "verify.semigroup.pointed_undecided")
        checks.append((t("verify.semigroup.grading"), ok, detail))
        vec = None
    else:
        vec = [Fraction(x) for x in u]
        ok = bool(A) and all(sg.dot(vec, a) >= 1 for a in A)
        checks.append((t("verify.semigroup.grading"), ok,
                       t("verify.semigroup.grading_is",
                         values=", ".join(map(str, u[:4])))))

    # 2. every coefficient vector is redone by arithmetic
    bad = []
    for name, e in sorted((p.get("points") or {}).items()):
        v = [int(x) for x in e["point"]]
        cone = e.get("cone_coefficients")
        if cone is not None:
            lam = [Fraction(x) for x in cone]
            if any(c < 0 for c in lam) or not _combines(A, lam, v):
                bad.append(name)
        grp = e.get("group_coefficients")
        if grp is not None:
            if not _combines(A, [Fraction(c) for c in grp], v):
                bad.append(name)
        sgc = e.get("semigroup_coefficients")
        if sgc is not None:
            if (any(int(c) < 0 for c in sgc)
                    or not _combines(A, [Fraction(c) for c in sgc], v)):
                bad.append(name)
    checks.append((t("verify.semigroup.coefficients"), not bad,
                   t("verify.semigroup.points", n=len(p.get("points") or {}),
                     bad=", ".join(sorted(set(bad))[:3]) or "-")))

    # 3. every separating functional actually separates
    unsep = []
    for name, e in sorted((p.get("points") or {}).items()):
        y = e.get("separating")
        if y is None:
            continue
        v = [int(x) for x in e["point"]]
        if not (all(sg.dot(y, a) <= 0 for a in A) and sg.dot(y, v) > 0):
            unsep.append(name)
    checks.append((t("verify.semigroup.separating"), not unsep,
                   t("verify.semigroup.separators",
                     n=sum(1 for e in (p.get("points") or {}).values()
                           if e.get("separating")),
                     bad=", ".join(unsep[:3]) or "-")))

    # 3b. "Not in the cone" WITHOUT a separator is a negative too, and it was
    # read rather than redone. It arises only without cddlib, when the subset
    # search found no separator; the claim then rests on Caratheodory having
    # exhausted every independent subset, so that search is run again.
    unproved = []
    for name, e in sorted((p.get("points") or {}).items()):
        if e.get("in_cone") is False and not e.get("separating"):
            again = sg.in_cone(A, [int(x) for x in e["point"]])
            if not again.get("exhausted") or again.get("coefficients") is not None:
                unproved.append(name)
    checks.append((t("verify.semigroup.cone_absence"), not unproved,
                   ", ".join(unproved[:3]) or "-"))

    # 4. THE NEGATIVES, redone rather than believed. A point the certificate
    # says is not in the semigroup is searched for again, under the bound the
    # certificate itself states.
    wrong, out_of_time = [], False
    if vec is not None:
        for name, e in sorted((p.get("points") or {}).items()):
            if e.get("in_semigroup") is not False:
                continue
            got = sg.in_semigroup(A, [int(x) for x in e["point"]], vec)
            if got.get("why") == "time":
                out_of_time = True       # not redone: said, not counted wrong
                continue
            if got.get("coefficients") is not None or got.get("gave_up"):
                wrong.append(name)
    checks.append((t("verify.semigroup.absence"), not wrong,
                   t("verify.semigroup.absences",
                     n=sum(1 for e in (p.get("points") or {}).values()
                           if e.get("in_semigroup") is False),
                     bad=", ".join(wrong[:3]) or "-")))

    # 5. a refutation of normality is the three parts together, or it is not
    # a refutation
    forged = [n for n, e in sorted((p.get("points") or {}).items())
              if e.get("refutes_normality")
              and not (e.get("in_cone") and e.get("in_group")
                       and e.get("in_semigroup") is False)]
    checks.append((t("verify.semigroup.witness"), not forged,
                   t("verify.semigroup.witnesses",
                     n=len(p.get("normality_witnesses") or []),
                     bad=", ".join(forged[:3]) or "-")))

    # 5b. A PROFILE is its points: every k from `from` to the minimum is
    # there, with the template's coordinates; each below is an absence
    # (redone in 4), the minimum a membership (multiplied out in 2).
    bad_prof = []
    for name, pr in sorted((p.get("profiles") or {}).items()):
        tmpl, i = pr.get("point") or [], pr.get("free")
        lo, top, k = pr.get("from", 0), pr.get("up_to"), pr.get("minimum")
        und = pr.get("undecided")
        ok = (isinstance(i, int) and 0 <= i < d and len(tmpl) == d
              and isinstance(lo, int) and isinstance(top, int)
              and (k is None or (isinstance(k, int) and lo <= k <= top))
              and (und is None or (isinstance(und, int) and k is None)))
        if ok:
            want_ex = list(range(lo, k if k is not None else
                                 (pr["undecided"] if pr.get("undecided") is not None
                                  else top + 1)))
            ok = list(pr.get("excluded") or []) == want_ex
            for kk in want_ex + ([k] if k is not None else []):
                e = (p.get("points") or {}).get("{}[{}]".format(name, kk))
                v = [kk if j == i else tmpl[j] for j in range(len(tmpl))]
                if e is None or [int(x) for x in e["point"]] != v or \
                        e.get("in_semigroup") is not (kk == k):
                    ok = False
        if not ok:
            bad_prof.append(name)
    if p.get("profiles"):
        checks.append((t("verify.semigroup.profiles"), not bad_prof,
                       ", ".join(bad_prof[:3]) or str(len(p["profiles"]))))

    # 6. normality is never asserted, and a payload claiming it is refused
    checks.append((t("verify.semigroup.never_normal"),
                   p.get("normal") is None,
                   t("verify.semigroup.scope_note")))

    # 7. THE SUMMARIES, recomputed from the parts they summarise. Every one of
    # these was found by the adversarial suite: each is a field that states a
    # conclusion, and a stated conclusion nothing recomputes is a field anyone
    # can edit. `pointed` is the existence of the grading, `minimal` is the
    # emptiness of `redundant`, and the normality summary is the set of points
    # that carry all three parts of a refutation.
    want_w = sorted(n for n, e in (p.get("points") or {}).items()
                    if e.get("refutes_normality"))
    summaries = [
        ((p.get("pointed") is True) if u is not None
         else (p.get("pointed") is not True), "pointed"),
        # a grading and a zero combination cannot both be right
        (u is None or wit is None, "not_pointed_witness"),
        (p.get("dimension") == (len(A[0]) if A else 0), "dimension"),
        (p.get("rank") == sg._rank(A) if A else True, "rank"),
        (sorted(p.get("normality_witnesses") or []) == want_w, "witnesses"),
        (bool(p.get("not_normal")) == bool(want_w), "not_normal"),
        (p.get("minimal") is (None if u is None
                              else not p.get("redundant")), "minimal"),
    ]
    if u is not None:
        want_d = {n: str(sg.dot(vec, gens[n])) for n in order}
        summaries.append(((p.get("degrees") or {}) == want_d, "degrees"))
    off = [name for ok, name in summaries if not ok]
    checks.append((t("verify.semigroup.summaries"), not off,
                   t("verify.semigroup.summaries_off",
                     bad=", ".join(off[:4]) or "-")))

    # 8. every generator the payload calls redundant really is reachable from
    # the others, and no generator it leaves out is.
    wrong_r = []
    if u is not None:
        claimed = dict(p.get("redundant") or {})
        for i, name in enumerate(order):
            others = [a for j, a in enumerate(A) if j != i]
            if not others:
                continue
            got = sg.in_semigroup(others, gens[name], vec)
            reachable = got.get("coefficients") is not None
            if reachable != (name in claimed):
                wrong_r.append(name)
    checks.append((t("verify.semigroup.redundancy"), not wrong_r,
                   t("verify.semigroup.redundancies",
                     n=len(p.get("redundant") or {}),
                     bad=", ".join(wrong_r[:3]) or "-")))

    # 9. A PROPOSED minimal generating set, decided again. This is the one
    # claim here that is settled rather than merely refuted, so the verifier
    # cannot lean on a witness: it redoes all three questions.
    hb = p.get("hilbert")
    if hb is not None and u is not None:
        pairs = [(n, [int(x) for x in e["element"]])
                 for n, e in sorted((hb.get("elements") or {}).items())]
        want = sg.check_hilbert(A, pairs, vec, gen_names=order)
        same = (want["is_minimal_generating_set"]
                == hb.get("is_minimal_generating_set")
                and want["decided"] == hb.get("decided")
                and want["generates"] == hb.get("generates")
                and sorted(want["why_not"]) == sorted(hb.get("why_not") or [])
                and sorted(want["unreachable_generators"])
                == sorted(hb.get("unreachable_generators") or []))
        # And each element's WHOLE entry -- its answers, its coefficients and
        # how it reduces -- not only the two flags: evidence carried beside a
        # recomputed verdict and compared with nothing could say anything.
        for name, got in want["elements"].items():
            claimed = (hb.get("elements") or {}).get(name) or {}
            if json.loads(json.dumps(got)) != claimed:
                same = False
        checks.append((t("verify.semigroup.hilbert"), same,
                       t("verify.semigroup.hilbert_is",
                         n=len(pairs),
                         verdict=str(hb.get("is_minimal_generating_set")))))

    warnings = [t("verify.semigroup.scope"), t("verify.semigroup.counts")]
    if out_of_time:
        warnings.append(_note("partial", "verify.semigroup.out_of_time"))
    if u is None and wit is None and p.get("pointed") is False:
        warnings.append(_note("partial", "verify.semigroup.legacy_not_pointed"))
    return VerifyReport(
        all(c[1] for c in checks), "affine_semigroup", True, checks=checks,
        warnings=warnings,
        method_key="verify.semigroup.method",
        detail=t("verify.semigroup.detail", n=len(order),
                 dim=p.get("dimension"), rank=p.get("rank"),
                 witnesses=len(p.get("normality_witnesses") or [])),
    )


def _combines(A, coeffs, v) -> bool:
    """Does `sum coeffs[i] A[i]` equal `v`? One multiplication per entry."""
    from fractions import Fraction

    if len(coeffs) != len(A):
        return False
    for i in range(len(v)):
        got = sum((Fraction(c) * Fraction(A[j][i])
                   for j, c in enumerate(coeffs)), Fraction(0))
        if got != Fraction(v[i]):
            return False
    return True


def _verify_variable_range(cert, limits) -> VerifyReport:
    """Redo both ends from the rows: multipliers are checked, never believed."""
    from . import rangebound

    p = cert.payload
    got = rangebound.check(p)
    checks = []
    for side, key in (("upper", "verify.varrange.upper"),
                      ("lower", "verify.varrange.lower")):
        end, res = p[side], got[side]
        if end["bound"] is None:
            # A refusal has to say what is missing. "no bound in this
            # direction" told a reader nothing about WHY the check failed,
            # which is half of what a failed check is for.
            checks.append((t(key), res["ok"],
                           t("verify.varrange.open", why=end.get("why", "?"))
                           if res["ok"] else
                           t("verify.varrange.unproven",
                             reason=res.get("reason", "?"))))
        else:
            checks.append((t(key), res["ok"],
                           t("verify.varrange.combines",
                             value=end["bound"],
                             rows=", ".join(sorted(end["multipliers"]))[:48]
                             or "-")))

    # The interval a reader quotes, and the word `empty`, from the two ends.
    # EMPTY is a claim -- the regime has no point. Since 0.24 it carries the
    # Farkas combination that shows it, re-derived here; a certificate from
    # before has none, and is consistent or refused, reported as partial.
    from . import rangebound as _rb

    if p.get("empty") and "farkas" in p:
        ok, reason = _rb.check_empty(p)
        checks.append((t("verify.varrange.empty_farkas"), ok, reason))

    ends_empty = all(p[s].get("bound") is None and p[s].get("why") == _rb.EMPTY
                     for s in ("lower", "upper"))
    want_interval = "(empty)" if p.get("empty") else _rb._interval(p["lower"], p["upper"])
    checks.append((t("verify.varrange.interval"),
                   bool(p.get("empty")) == ends_empty
                   and p.get("interval") == want_interval,
                   str(p.get("interval"))))

    warnings = [t("verify.varrange.regime_only")]
    if p.get("empty"):
        warnings.append(t("verify.varrange.empty_scope"))
        if "farkas" not in p:
            warnings.append(_note("partial", "verify.varrange.empty_unproved"))
    for side in ("lower", "upper"):
        if p[side].get("strict"):
            warnings.append(t("verify.varrange.strict", side=side))

    return VerifyReport(
        all(c[1] for c in checks), "variable_range", True, checks=checks,
        warnings=warnings, method_key="verify.varrange.method",
        detail=t("verify.varrange.detail", var=p["variable"],
                 interval=p["interval"]),
    )


def _verify_dependency_cycle(cert, limits) -> VerifyReport:
    """Redo every composition and the closing comparison from the steps."""
    from . import cycles

    p = cert.payload
    got = cycles.check(p)
    c = p["closes"]
    checks = [
        (t("verify.cycle.steps"), got["steps_ok"],
         t("verify.cycle.recomposed", n=len(p["steps"]),
           bad=", ".join(got["bad"][:3]) or "-")),
        (t("verify.cycle.tied"), got["tied"],
         "{} / {}".format(c.get("left"), c.get("right"))),
        (t("verify.cycle.comparison"), got["comparison_ok"],
         t("verify.cycle.compared", left=c["left"], rel=c["rel"],
           right=c["right"], cmp=got["comparison"])),
        (t("verify.cycle.verdict"), got["empty_ok"],
         t("verify.cycle.empty" if p["empty"] else "verify.cycle.open")),
    ]
    warnings = [t("verify.cycle.declared_classes")]
    if not p["empty"]:
        warnings.append(t("verify.cycle.not_refuted", why=p.get("why") or "-"))
    return VerifyReport(
        all(x[1] for x in checks), "dependency_cycle", True, checks=checks,
        warnings=warnings, method_key="verify.cycle.method",
        detail=t("verify.cycle.detail",
                 cycle=" -> ".join(p["cycle"]), empty=str(p["empty"])),
    )


class _StatesMode(Exception):
    """A binding that states its certificate discharges no hypothesis."""


def _verify_lean_binding(cert, limits) -> VerifyReport:
    """Re-ask the entailment from the formulas the payload carries."""
    from . import binding

    p = cert.payload
    states = p.get("mode") == "states"
    if states:
        # No entailment: the binding is "this declaration states that
        # certificate", decided by Lean. `covers` must be what was recorded.
        lean0 = p.get("lean") or {}
        checks = [(t("verify.bind.states"),
                   bool(p.get("covers")) == (lean0.get("correspondence") == "kernel_checked"),
                   lean0.get("correspondence") or "-")]
    else:
        got = binding.check(p, limits)
        if got.get("undecided"):
            _open(t("verify.bind.entails"), got["undecided"])
        checks = [
            (t("verify.bind.entails"), got["agrees"],
             t("verify.bind.covers" if got["covers"] else "verify.bind.gap",
               name=p["discharges"], decl=p["declaration"] or "-")),
        ]
    lean_notes = []
    lean = p.get("lean")
    kc = False
    if isinstance(lean, dict):
        from . import leanbind

        kc = lean.get("correspondence") == "kernel_checked"
        # What was recorded is consistent with what it claims...
        consistent = (not kc) or (lean.get("compared_with_export") and
                                  lean.get("axioms") is not None and
                                  "sorryAx" not in (lean.get("axioms") or []))
        checks.append((t("verify.bind.lean_recorded"), bool(consistent),
                       "{} -- {}".format(lean.get("correspondence"),
                                         (lean.get("elaborated_type") or "?")[:120])))
        # ... and, when asked, Lean says it again.
        if leanbind.wanted():
            export = binding.export_for_check(p["source"]) if isinstance(
                p.get("source"), dict) else None
            res = leanbind.elaborate(lean.get("project") or ".", p["declaration"],
                                     lean_file=lean.get("file") or None,
                                     module=lean.get("module") or None,
                                     export_text=export)
            if res.get("ran"):
                same = (res.get("type_sha256") == lean.get("type_sha256") and
                        leanbind.correspondence(res) == lean.get("correspondence"))
                checks.append((t("verify.bind.lean_again"), same,
                               (res.get("type") or "?")[:120]))
            else:
                lean_notes.append(t("verify.bind.lean_not_run",
                                    reason=res.get("reason", "")))
        else:
            lean_notes.append(t("verify.bind.lean_not_reread"))
        if not kc:
            lean_notes.append(_note("assumed", "verify.bind.user_asserted",
                                    decl=p["declaration"] or "-"))
    # The certificate this binding is ABOUT, when it travelled. Without it the
    # payload named a path and nothing else: a binding pointing at a file that
    # does not exist, of a kind it never was, verified exactly like an honest
    # one. Optional, so a binding written before this carries one check fewer
    # rather than failing.
    src = p.get("source")
    if isinstance(src, dict):
        try:
            inner = Certificate.from_dict(src)
            sub = verify(inner, limits)
        except (KeyError, TypeError, ValueError):
            inner, sub = None, None
        # The key is `spec_sha256`, which is what a certificate's provenance
        # calls it -- `binding` normalises it to `sha256` on the way in, and
        # reading the normalised name here found nothing and failed the
        # honest case. A check that rejects the truthful artefact is worse
        # than no check: it teaches people to ignore the one that fires.
        prov = (src.get("provenance") or {})
        recorded = p.get("spec") or {}
        agrees = (
            inner is not None and sub is not None and sub.ok
            and src.get("kind") == p.get("certificate_kind")
            and (not recorded.get("sha256_then")
                 or prov.get("spec_sha256") == recorded["sha256_then"])
        )
        checks.append((
            t("verify.bind.source"), bool(agrees),
            t("verify.bind.source_detail",
              kind=str(src.get("kind")), digest=(inner.digest() if inner
                                                 else "-"))))
        # WHAT IT DISCHARGES is a hypothesis of that certificate, and the
        # formula the binding was checked against is that hypothesis's. The
        # name was carried beside `needed_smt2` and compared with nothing.
        import z3

        try:
            if states:
                raise _StatesMode()
            sp = src.get("payload") or {}
            names = list(sp.get("names") or [])
            core = list(z3.parse_smt2_string(sp.get("core_smt2") or ""))
            needed = list(z3.parse_smt2_string(p.get("needed_smt2") or ""))
            i = names.index(p["discharges"])
            named = (len(core) == len(names) and len(needed) == 1
                     and core[i].eq(needed[0]))
        except _StatesMode:
            named = None
        except (ValueError, KeyError, IndexError, z3.Z3Exception):
            named = False
        if named is not None:
            checks.append((t("verify.bind.discharges"), named, p.get("discharges")))

    # A bridge -- unless Lean established that the declaration's type IS the
    # export of this certificate, in which case it is said as that.
    warnings = [t("verify.bind.kernel_checked", decl=p["declaration"] or "-")
                if kc else t("verify.bind.bridge", decl=p["declaration"] or "-")]
    warnings += lean_notes
    if p["spec"].get("stale"):
        warnings.append(_note("partial", "verify.bind.stale", path=p["spec"]["path"]))
    if not p["covers"]:
        warnings.append(t("verify.bind.does_not_state", decl=p["declaration"] or "-")
                        if states else
                        t("verify.bind.does_not_cover", name=p["discharges"]))
    return VerifyReport(
        all(x[1] for x in checks), "lean_binding", False, checks=checks,
        warnings=warnings, method_key="verify.bind.method",
        detail=(t("verify.bind.detail_states", decl=p["declaration"] or "-",
                  states=str(p["covers"])) if states else
                t("verify.bind.detail", decl=p["declaration"] or "-",
                  name=p["discharges"], covers=str(p["covers"]))),
    )


def _verify_symmetric_inertia(cert, limits) -> VerifyReport:
    """Two rational products and a diagonal. Nothing is re-eliminated."""
    from fractions import Fraction

    from . import inertia as inr

    p = cert.payload
    checks = []
    try:
        A = inr.parse(p["matrix"])
        S = [[Fraction(x) for x in r] for r in p["S"]]
        Si = [[Fraction(x) for x in r] for r in p["S_inv"]]
        D = [Fraction(x) for x in p["D"]]
        n = len(A)
        shaped = (len(S) == len(Si) == len(D) == n
                  and all(len(r) == n for r in S + Si))
    except (inr.NotSymmetric, KeyError, TypeError, ValueError,
            ZeroDivisionError):
        return VerifyReport(False, "symmetric_inertia", True,
                            checks=[(t("verify.inertia.readable"), False,
                                     t("verify.inertia.unreadable"))])
    checks.append((t("verify.inertia.readable"), shaped,
                   t("verify.inertia.shape", n=n)))
    if shaped:
        got = inr.check(A, S, Si, D)
        checks.append((t("verify.inertia.invertible"), got["invertible"],
                       t("verify.inertia.inverse", n=n)))
        checks.append((t("verify.inertia.congruent"), got["congruent"],
                       t("verify.inertia.equation")))
    # The counts and every summary of them, recomputed from D: each is a
    # field that states a conclusion, and a stated conclusion nothing
    # recomputes is a field anyone can edit.
    c = inr.counts(D)
    want = dict(c, rank=c["n_plus"] + c["n_minus"], psd=c["n_minus"] == 0,
                pd=c["n_minus"] == 0 and c["n_zero"] == 0)
    off = [k for k, v in want.items() if p.get(k) != v]
    checks.append((t("verify.inertia.counts"), not off,
                   t("verify.inertia.counts_are", plus=c["n_plus"],
                     minus=c["n_minus"], zero=c["n_zero"],
                     bad=", ".join(off) or "-")))
    # The refutation of PSD, on its own: one quadratic form.
    w = p.get("witness")
    if w is not None or not want["psd"]:
        ok = False
        if w is not None:
            try:
                x = [Fraction(v) for v in w]
                ok = len(x) == n and inr.quadratic(A, x) < 0
            except (TypeError, ValueError, ZeroDivisionError):
                ok = False
        checks.append((t("verify.inertia.witness"), ok,
                       t("verify.inertia.witness_is")))
    return VerifyReport(
        all(ch[1] for ch in checks), "symmetric_inertia", True, checks=checks,
        warnings=[t("verify.inertia.scope")],
        method_key="verify.inertia.method",
        detail=t("verify.inertia.detail", n=n),
    )


def _verify_integer_matrix(cert, limits) -> VerifyReport:
    """Every claim as integer multiplication, and the one sign as a modulus."""
    from . import lattice

    p = cert.payload
    A = lattice.parse(p["matrix"])
    n, m = lattice.shape(A)
    smith = p["question"] == "smith"
    checks = []

    U, U_inv = lattice.parse(p["u"]), lattice.parse(p["u_inv"])
    checks.append((t("verify.lattice.unimodular"),
                   lattice.is_identity(lattice.multiply(U, U_inv))
                   and lattice.is_identity(lattice.multiply(U_inv, U)),
                   t("verify.lattice.inverse", n=lattice.shape(U)[0])))

    sign = lattice.unimodular_sign(U)
    if smith:
        V, V_inv = lattice.parse(p["v"]), lattice.parse(p["v_inv"])
        checks.append((t("verify.lattice.unimodular_v"),
                       lattice.is_identity(lattice.multiply(V, V_inv))
                       and lattice.is_identity(lattice.multiply(V_inv, V)),
                       t("verify.lattice.inverse", n=lattice.shape(V)[0])))
        normal = lattice.parse(p["s"])
        checks.append((t("verify.lattice.transform_two"),
                       lattice.multiply(lattice.multiply(U, A), V) == normal,
                       t("verify.lattice.equation", eq="U.A.V = S")))
        checks.append((t("verify.lattice.smith_shape"),
                       lattice.is_smith(normal, p["invariants"]),
                       t("verify.lattice.invariants",
                         values=", ".join(map(str, p["invariants"])) or "-")))
        sign *= lattice.unimodular_sign(V)
        diag = [normal[i][i] for i in range(min(n, m))]
        rank = sum(1 for d in diag if d)
    else:
        normal = lattice.parse(p["h"])
        checks.append((t("verify.lattice.transform"),
                       lattice.multiply(U, A) == normal,
                       t("verify.lattice.equation", eq="U.A = H")))
        checks.append((t("verify.lattice.hermite_shape"),
                       lattice.is_hermite(normal, p["pivots"]),
                       t("verify.lattice.pivots", n=len(p["pivots"]))))
        diag = [normal[i][i] for i in range(min(n, m))]
        rank = len(p["pivots"])

    checks.append((t("verify.lattice.sign"), sign in (1, -1)
                   and sign == p["det_u"] * (p.get("det_v", 1) if smith else 1),
                   t("verify.lattice.sign_is", sign=sign)))

    checks.append((t("verify.lattice.rank"), rank == p["rank"],
                   t("verify.lattice.rank_is", r=rank, n=n, m=m)))

    # The fingerprint is recomputed from the matrix in the payload, so a
    # certificate whose matrix was edited after the fact disagrees with its
    # own number -- and so does one whose number was edited to match somebody
    # else's matrix.
    if p.get("fingerprint") is not None:
        from . import interchange

        checks.append((t("verify.lattice.fingerprint"),
                       str(interchange.fingerprint(A)) == str(p["fingerprint"]),
                       t("verify.lattice.fingerprint_is",
                         value=str(p["fingerprint"]))))

    if n == m:
        want = sign
        for d in diag:
            want *= d
        checks.append((t("verify.lattice.determinant"), want == p["det"],
                       t("verify.lattice.det_is", d=want)))

    return VerifyReport(
        all(c[1] for c in checks), "integer_matrix", True, checks=checks,
        warnings=([t("verify.lattice.scope")] if not p.get("fingerprint")
                  else [t("verify.lattice.scope_fingerprinted",
                          value=str(p["fingerprint"])),
                        t("verify.lattice.scope")]),
        method_key="verify.lattice.method",
        detail=t("verify.lattice.detail", question=p["question"], n=n, m=m),
    )


def _verify_hypothesis_audit(cert, limits) -> VerifyReport:
    """Re-run every witness against the formulas it claims to break."""
    from . import audit as _audit

    p = cert.payload
    rows = p["rows"]
    counts = {v: sum(1 for r in rows if r["verdict"] == v)
              for v in _audit.VERDICTS}
    # A certificate written before `domain` existed declares three counts, not
    # four. Comparing on the keys it declares keeps those verifying, and the
    # verdicts check below is what stops a forger from deleting a key to hide
    # a row.
    declared = {k: counts.get(k, 0) for k in p["counts"]}
    checks = [(t("verify.audit.counts"), declared == p["counts"],
               t("verify.audit.tally", needed=counts["needed"],
                 redundant=counts["redundant"], domain=counts["domain"],
                 unknown=counts["unknown"]))]

    stray = sorted({r["verdict"] for r in rows} - set(p["counts"]))
    checks.append((t("verify.audit.verdicts"), not stray,
                   ", ".join(stray) or "-"))

    # One row per hypothesis the formulas name, each once: a formula removed
    # from `hypotheses_smt2` left its row, and every check below ran with one
    # hypothesis fewer than the verdicts were about.
    named = [r["hypothesis"] for r in rows]
    checks.append((t("verify.audit.rows_are_hypotheses"),
                   sorted(named) == sorted(p.get("hypotheses_smt2") or {})
                   and len(set(named)) == len(named),
                   "{} / {}".format(len(named), len(p.get("hypotheses_smt2") or {}))))

    got = _audit.recheck(p, limits)
    checks.append((t("verify.audit.witnesses"), not got["bad"],
                   t("verify.audit.reapplied", n=got["checked"],
                     bad=", ".join(got["bad"][:3]) or "-")))
    checks.append((t("verify.audit.positive"), not got["unproved"],
                   ", ".join(got["unproved"][:3]) or "-"))

    # Every `needed` verdict must actually carry its witness: one without is a
    # claim with nothing behind it.
    missing = [r["hypothesis"] for r in rows
               if r["verdict"] == "needed" and not r.get("witness")]
    checks.append((t("verify.audit.every_witness"), not missing,
                   ", ".join(missing[:3]) or "-"))

    # The obligations are DERIVED, not believed: a certificate that listed
    # fewer divisors than the formulas contain would be one whose searches ran
    # unguarded, which is exactly the defect this check exists for.
    duties = _audit.declared_obligations(p)
    checks.append((t("verify.audit.obligations"), duties["ok"],
                   t("verify.audit.divisors",
                     n=len(duties["found"]),
                     values=", ".join(duties["found"][:4]) or "-",
                     missing=", ".join(duties["missing"][:3]) or "-")))

    # And a `domain` verdict must name an obligation the kept hypotheses no
    # longer force -- otherwise it is `redundant` wearing a kinder label.
    bare = [r["hypothesis"] for r in rows
            if r["verdict"] == "domain" and not r.get("obligations")]
    checks.append((t("verify.audit.every_obligation"), not bare,
                   ", ".join(bare[:3]) or "-"))

    warnings = [t("verify.audit.not_minimal")]
    if counts["unknown"]:
        warnings.append(_note("partial", "verify.audit.unknown", n=counts["unknown"]))
    if counts["domain"]:
        warnings.append(t("verify.audit.domain_scope", n=counts["domain"]))
    return VerifyReport(
        all(c[1] for c in checks), "hypothesis_audit", False, checks=checks,
        warnings=warnings, method_key="verify.audit.method",
        detail=t("verify.audit.detail", needed=counts["needed"],
                 redundant=counts["redundant"], domain=counts["domain"],
                 unknown=counts["unknown"]),
    )


def _verify_ratio_bound(cert, limits) -> VerifyReport:
    """Re-multiply, re-shift, re-read the signs. Nothing is trusted."""
    from .parametric import nonneg_on_region, region_terms
    from .polynomials import Poly
    from .ratio import positive_on_ray

    p = cert.payload
    ring = tuple(p["parameters"])
    lows = p["parameters"]
    ln, ld = (Poly.parse(ring, x) for x in p["left"])
    rn, rd = (Poly.parse(ring, x) for x in p["right"])
    region = [(n, Poly.parse(ring, g))
              for n, g in sorted(p.get("region", {}).items())]
    terms = region_terms(region, lows)

    left_ok, _ls = positive_on_ray(ld, lows, terms)
    right_ok, _rs = positive_on_ray(rd, lows, terms)
    checks = [(t("verify.ratio.denominators"), left_ok and right_ok,
               t("verify.ratio.which", left=str(ld) or "0",
                 right=str(rd) or "0"))]

    # The difference is REBUILT from the two sides, not read from the payload.
    want = Poly.parse(ring, p["difference"])
    got = rn * ld - ln * rd
    checks.append((t("verify.ratio.expanded"), not (got - want),
                   str(want) or "0"))

    # An unrecognised relation must not fall back to the weaker reading: a
    # payload saying something this verifier does not understand has to be
    # refused, or every future spelling silently means `<=`.
    if p["relation"] not in ("<=", "<"):
        checks.append((t("verify.ratio.relation"), False, str(p["relation"])))
        return VerifyReport(False, "ratio_bound", True, checks=checks,
                            detail=t("ratio.relation", rel=p["relation"]))
    strict = p["relation"] == "<"
    if strict:
        sign_ok, _sh = positive_on_ray(got, lows, terms)
    else:
        sign_ok, _sh, _u, _r = nonneg_on_region(got, lows, terms)
    checks.append((t("verify.ratio.sign_strict" if strict
                     else "verify.ratio.sign"), bool(sign_ok),
                   str(got) or "0"))

    floor = ", ".join("{} >= {}".format(k, v) for k, v in lows.items())
    warnings = [t("verify.ratio.scope", floor=floor)]
    if region:
        warnings.append(t("verify.param.region", n=len(region),
                          conditions="; ".join("{} >= 0".format(g)
                                               for _n, g in region)))
    return VerifyReport(
        all(c[1] for c in checks), "ratio_bound", True, checks=checks,
        warnings=warnings, method_key="verify.ratio.method",
        detail=t("verify.ratio.detail", left=_ratio_text(ln, ld),
                 rel=p["relation"], right=_ratio_text(rn, rd), floor=floor),
    )


def _ratio_text(num, den) -> str:
    text = str(num) or "0"
    return text if str(den) == "1" else "({}) / ({})".format(text, str(den))


def _verify_family_extremum(cert, limits) -> VerifyReport:
    """Re-derive every item's program and re-check the vector stored for it."""
    from . import family

    p = cert.payload
    checks, warnings = [], []

    got = _digest_of(p["ids"])
    checks.append((t("verify.family_max.ids"), got == p["ids_sha256"],
                   got[:16]))
    covered = 1 + len(p["bounds"])
    checks.append((t("verify.family_max.every_item"),
                   covered == p["count"] == len(p["ids"]),
                   t("verify.family_max.counts", n=covered,
                     total=p["count"])))

    path, why = _spec_from(cert)
    if path is None:
        # Without the spec there is no way to rebuild the programs, and the
        # stored vectors are numbers about nothing. Said, not skipped.
        warnings.append(_note("partial", "verify.family_max.no_spec",
                          reason=t("verify.sweep.replay."
                                   + (why if why else "no_path"))))
        return VerifyReport(
            False, "family_extremum", False, checks=checks, warnings=warnings,
            detail=t("verify.family_max.unverified", value=p["value"]))

    from .spec import load_spec

    spec = load_spec(path)
    try:
        ok_argmax, bad, missing = family.check(p, spec, limits)
    except (family.NotAFamily, KeyError, TypeError, ValueError) as e:
        return VerifyReport(False, "family_extremum", False, checks=checks,
                            warnings=warnings,
                            detail=t("verify.failed", type=type(e).__name__,
                                     message=e))

    checks.append((t("verify.family_max.attained"), ok_argmax,
                   t("verify.lp.declared", value=p["value"])))
    checks.append((t("verify.family_max.bounded"), not bad and not missing,
                   t("verify.family_max.offenders",
                     n=len(p["bounds"]),
                     bad=", ".join(map(str, bad[:3])) or "-",
                     missing=", ".join(map(str, missing[:3])) or "-")))
    warnings.append(t("verify.family_max.scope"))
    return VerifyReport(
        all(c[1] for c in checks), "family_extremum", False, checks=checks,
        warnings=warnings, method_key="verify.family_max.method",
        detail=t("verify.family_max.detail", value=p["value"],
                 argmax=p["argmax"], n=p["count"]),
    )


def _verify_integer_peak(cert, limits) -> VerifyReport:
    """Re-derive the coefficients from the objective, and re-read the signs."""
    from fractions import Fraction

    from .parametric import nonneg_on_region, region_terms
    from .peak import split
    from .polynomials import Poly

    p = cert.payload
    params = tuple(p["parameters"])
    lows = p["parameters"]
    full = tuple(list(params) + [p["variable"]])
    objective = Poly.parse(full, p["objective"])
    star = Poly.parse(params, p["argmax"])

    # From the objective itself, not from what the payload says they are.
    A, B, C = split(objective, p["variable"])
    neg_a = A.scaled(-1)
    region = [(n, Poly.parse(params, g))
              for n, g in sorted(p.get("region", {}).items())]
    terms = region_terms(region, lows)

    shape, _sh, _u, _r = nonneg_on_region(neg_a, lows, terms)
    const = neg_a.terms.get((0,) * len(params), Fraction(0))
    concave = shape and const > 0
    checks = [(t("verify.peak.concave"), concave, str(A) or "0")]

    integral = all(co.denominator == 1 for co in star.terms.values())
    checks.append((t("verify.peak.integral"), integral, str(star) or "0"))

    slope = A.scaled(2) * star + B
    up_ok, _s1, _m1, _r1 = nonneg_on_region(neg_a - slope, lows, terms)
    low_ok, _s2, _m2, _r2 = nonneg_on_region(slope - A, lows, terms)
    checks.append((t("verify.peak.step"), up_ok and low_ok, str(slope) or "0"))

    want = Poly.parse(params, p["value"])
    got = A * star * star + B * star + C
    matches = not (got - want)
    checks.append((t("verify.peak.value"), matches, str(want) or "0"))

    floor = ", ".join("{} >= {}".format(k, v) for k, v in lows.items())
    warnings = [t("verify.peak.scope", floor=floor)]
    if region:
        warnings.append(t("verify.param.region", n=len(region),
                          conditions="; ".join("{} >= 0".format(g)
                                               for _n, g in region)))
    return VerifyReport(
        concave and integral and up_ok and low_ok and matches,
        "integer_peak", True, checks=checks, warnings=warnings,
        method_key="verify.peak.method",
        detail=t("verify.peak.detail", value=str(want) or "0",
                 argmax=str(star) or "0", floor=floor),
    )


def _verify_parametric_bound(cert, limits) -> VerifyReport:
    """Re-derive every residual and re-read the signs. No solver, no search."""
    from fractions import Fraction

    from .parametric import (dual_text, nonneg_on_region, region_terms)
    from .polynomials import Poly

    p = cert.payload
    ring = tuple(p["parameters"])
    lows = p["parameters"]
    minimising = p.get("sense", "max") == "min"
    if p.get("witness") == "primal":
        return _verify_parametric_primal(cert, limits)
    if p.get("witness") == "pieces":
        return _verify_parametric_pieces(cert, limits)
    free = set(p.get("free") or [])
    senses = {row[0]: row[2] for row in p["constraints"]}
    if "dual_poly" in p:
        y = {n: Poly.parse(ring, v) for n, v in p["dual_poly"].items()}
    else:
        y = {n: Poly.const(ring, Fraction(v)) for n, v in p["dual"].items()}

    # `y >= 0`. Constant or not, it is the same shift test; a constant just
    # shifts to itself.
    region = [(n, Poly.parse(ring, g))
              for n, g in sorted(p.get("region", {}).items())]
    terms = region_terms(region, lows)
    nn = _param_nonneg(p, ring, lows, terms)
    off = sorted(n for n, poly in y.items() if senses.get(n) != "=="
                 and not nn("dual", n, poly))
    nonneg = not off
    checks = [(t("verify.param.nonneg"), nonneg,
               t("verify.param.offenders", names=", ".join(off) or "-"))]

    # When the dual is carried twice -- once to be read, once to be recomputed
    # from -- the readable copy is checked against the other. A field nobody
    # checks is a field that can say anything.
    if "dual_poly" in p:
        drift = sorted(n for n, poly in y.items()
                       if p["dual"].get(n) != dual_text(poly))
        checks.append((t("verify.param.dual_text"), not drift,
                       t("verify.param.differing",
                         names=", ".join(drift) or "-")))
        nonneg = nonneg and not drift

    # EVERY COLUMN IS CHECKED. The loop below is over `variables`; emptied, it
    # checked no column, and any `y >= 0` "proved" any bound. Every variable
    # the objective or a constraint mentions must be one of them.
    mentioned = set(p["objective"]) | {v for _n, row, _s, _r in p["constraints"]
                                       for v in row}
    unlisted = sorted(mentioned - set(p["variables"]))
    checks.append((t("verify.param.columns_listed"), not unlisted,
                   ", ".join(unlisted[:4]) or "-"))
    nonneg = nonneg and not unlisted

    # The residual, rebuilt from the payload rather than trusted from it.
    bad = []
    for var in p["variables"]:
        acc = Poly(ring)
        for name, row, _sense, _rhs in p["constraints"]:
            if var in row and y.get(name) and y[name].terms:
                acc = acc + Poly.parse(ring, row[var]) * y[name]
        obj = Poly.parse(ring, p["objective"].get(var, {}))
        residual = (obj - acc) if minimising else (acc - obj)
        if var in free:
            ok = not residual.terms          # a free column must balance
        else:
            ok = nn("columns", var, residual)
        if not ok:
            bad.append(var)
    checks.append((t("verify.param.feasible"), not bad,
                   t("verify.param.columns", n=len(p["variables"]),
                     bad=", ".join(bad[:4]) or "-")))

    # and the bound itself
    want = Poly.parse(ring, p["bound"])
    got = Poly(ring)
    for name, _row, _sense, rhs in p["constraints"]:
        if y.get(name) and y[name].terms:
            got = got + Poly.parse(ring, rhs) * y[name]
    matches = not (got - want)
    checks.append((t("verify.param.bound"), matches, str(want) or "0"))
    claim_ok = _param_claim_check(p, want, lows, terms, ring, minimising,
                                  checks, witness="dual")

    floor = ", ".join("{} >= {}".format(k, v) for k, v in lows.items())
    if p.get("box"):
        floor = ", ".join("{} in [{}, {}]".format(n, lo, hi)
                          for n, (lo, hi) in p["box"].items())
    detail_key = "verify.param.detail_min" if minimising \
        else "verify.param.detail"
    warnings = [t("verify.param.scope", floor=floor)]
    if region:
        # Louder than the floor, because a floor looks like scope and a
        # polynomial side condition can be mistaken for something proved.
        warnings.append(t("verify.param.region", n=len(region),
                          conditions="; ".join("{} >= 0".format(g)
                                               for _n, g in region)))
        floor = floor + ", " + ", ".join("{} >= 0".format(g)
                                         for _n, g in region)
    return VerifyReport(
        nonneg and not bad and matches and claim_ok, "parametric_bound", True,
        checks=checks,
        warnings=warnings,
        method_key="verify.param.method",
        detail=t(detail_key, bound=str(want) or "0", floor=floor),
    )


def _param_nonneg(p, ring, lows, terms):
    """The non-negativity test a parametric payload asks for: Bernstein on the
    recorded box -- with the recorded splits and degrees, recomputed -- or the
    shift test on the ray. Returns `nn(kind, name, poly) -> bool`."""
    from fractions import Fraction

    from .parametric import nonneg_on_region

    raw = p.get("box")
    if raw is None:
        return lambda kind, name, poly: nonneg_on_region(poly, lows, terms)[0]
    from . import bernstein

    box = {n: (Fraction(lo), Fraction(hi)) for n, (lo, hi) in raw.items()}
    if set(box) != set(ring):
        return lambda kind, name, poly: False
    trees = p.get("box_trees") or {}
    # A box cut by a region: the conditions, unshifted, with their products
    # -- rebuilt from the payload's own `region`, never read from a leaf.
    from .polynomials import Poly

    cut = dict(bernstein.region_terms(
        [(n, Poly.parse(ring, g))
         for n, g in sorted((p.get("region") or {}).items())])) or None

    def nn(kind, name, poly):
        tree = (trees.get("claim") if kind == "claim"
                else (trees.get(kind) or {}).get(name))
        return bernstein.check(poly, box, tree, terms=cut)
    return nn


def _param_claim_check(p, bound, lows, terms, ring, minimising, checks,
                       witness):
    """A claimed target, recomputed: its `holds` must be what the shift test
    says, in the direction the witness bounds."""
    from .parametric import nonneg_on_region
    from .polynomials import Poly

    c = p.get("claim")
    if c is None:
        return True
    target = Poly.parse(ring, c["target"])
    upper = (witness == "dual") != minimising     # does `bound` bound above?
    diff = (target - bound) if upper else (bound - target)
    holds = _param_nonneg(p, ring, lows, terms)("claim", None, diff)
    want_rel = "<=" if upper else ">="
    ok = holds == bool(c.get("holds")) and c.get("relation") == want_rel
    checks.append((t("verify.param.claim"), ok,
                   "{} {} {}".format("bound", want_rel, target or "0")))
    return ok


def _verify_parametric_pieces(cert, limits) -> VerifyReport:
    """The leaves tile the box, and every piece verifies on its own leaf."""
    from fractions import Fraction

    from . import bernstein

    p = cert.payload
    checks = []
    try:
        box = {n: (Fraction(lo), Fraction(hi)) for n, (lo, hi) in p["box"].items()}
        pieces = list(p["pieces"])
    except (KeyError, TypeError, ValueError, ZeroDivisionError):
        return VerifyReport(False, "parametric_bound", True,
                            checks=[(t("verify.param.tiling"), False, "-")])

    # The tiling, recomputed: the split tree's leaves, in order, must be
    # exactly the pieces' boxes -- halves of halves of the declared box.
    leaves = []

    def walk(b, node, depth=0):
        if depth > 64:
            raise ValueError("split too deep")
        if node is None:
            leaves.append(b)
            return
        if not isinstance(node, list) or len(node) != 3 or node[0] not in b:
            raise ValueError("malformed split")
        left, right = bernstein.halves(b, node[0])
        walk(left, node[1], depth + 1)
        walk(right, node[2], depth + 1)

    try:
        walk(box, p.get("split"))
        declared = [{n: (Fraction(lo), Fraction(hi))
                     for n, (lo, hi) in pc["box"].items()} for pc in pieces]
        tiles = leaves == declared
    except (ValueError, KeyError, TypeError):
        tiles = False
    checks.append((t("verify.param.tiling"), tiles,
                   t("verify.param.tiles", n=len(pieces))))

    # Every piece, as the certificate it would be on its own leaf.
    bad = []
    claim = p.get("claim")
    for k, pc in enumerate(pieces):
        sub_payload = {k2: p[k2] for k2 in ("parameters", "variables",
                                            "objective", "constraints",
                                            "title") if k2 in p}
        sub_payload.update({"dual": pc.get("dual") or {},
                            "bound": pc.get("bound"), "rows": [],
                            "box": pc.get("box")})
        for k2 in ("sense", "free"):
            if k2 in p:
                sub_payload[k2] = p[k2]
        if pc.get("dual_poly") is not None:
            sub_payload["dual_poly"] = pc["dual_poly"]
        if pc.get("box_trees"):
            sub_payload["box_trees"] = pc["box_trees"]
        if claim is not None:
            sub_payload["claim"] = pc.get("claim") or {}
        rep = _verify_parametric_bound(
            Certificate(kind="parametric_bound", solver_free=True,
                        payload=sub_payload), limits)
        ok = rep.ok
        if claim is not None:
            pcl = pc.get("claim") or {}
            ok = ok and pcl.get("holds") is True \
                and pcl.get("target") == claim.get("target")
        if not ok:
            bad.append(str(k))
    checks.append((t("verify.param.pieces"), not bad,
                   t("verify.param.pieces_bad", n=len(pieces),
                     bad=", ".join(bad[:4]) or "-")))
    if claim is not None:
        checks.append((t("verify.param.claim"),
                       bool(claim.get("holds")) == (not bad and tiles),
                       str(claim.get("target"))))
    # The stated bound of the whole is the claim, or nothing: a piecewise
    # bound lives in the pieces, and a top-level number would be unchecked.
    want = claim.get("target") if claim is not None else {}
    checks.append((t("verify.param.bound"), p.get("bound") == want,
                   str(p.get("bound"))))
    floor = ", ".join("{} in [{}, {}]".format(n, lo, hi)
                      for n, (lo, hi) in p["box"].items())
    return VerifyReport(
        all(c[1] for c in checks), "parametric_bound", True, checks=checks,
        warnings=[t("verify.param.scope", floor=floor)],
        method_key="verify.param.method",
        detail=t("verify.param.detail_pieces", n=len(pieces), floor=floor))


def _verify_parametric_primal(cert, limits) -> VerifyReport:
    """A feasible x(p): signs, rows and the objective, all recomputed."""
    from .parametric import nonneg_on_region, region_terms
    from .polynomials import Poly

    p = cert.payload
    ring = tuple(p["parameters"])
    lows = p["parameters"]
    minimising = p.get("sense", "max") == "min"
    free = set(p.get("free") or [])
    region = [(n, Poly.parse(ring, g))
              for n, g in sorted(p.get("region", {}).items())]
    terms = region_terms(region, lows)
    x = {v: Poly.parse(ring, e) for v, e in (p.get("primal") or {}).items()}
    nn = _param_nonneg(p, ring, lows, terms)
    checks = []
    neg = sorted(v for v, e in x.items() if v not in free
                 and not nn("primal", v, e))
    checks.append((t("verify.param.primal_nonneg"), not neg,
                   ", ".join(neg[:4]) or "-"))
    bad = []
    for name, row, sense, rhs in p["constraints"]:
        lhs = Poly(ring)
        for var, coef in row.items():
            if var in x and x[var].terms:
                lhs = lhs + Poly.parse(ring, coef) * x[var]
        r = Poly.parse(ring, rhs)
        if sense == "==":
            ok = not (lhs - r)
        else:
            slack = (r - lhs) if sense == "<=" else (lhs - r)
            ok = nn("rows", name, slack)
        if not ok:
            bad.append(name)
    checks.append((t("verify.param.primal_rows"), not bad,
                   ", ".join(bad[:4]) or "-"))
    got = Poly(ring)
    for var, coef in p["objective"].items():
        if var in x and x[var].terms:
            got = got + Poly.parse(ring, coef) * x[var]
    want = Poly.parse(ring, p["bound"])
    matches = not (got - want)
    checks.append((t("verify.param.bound"), matches, str(want) or "0"))
    claim_ok = _param_claim_check(p, want, lows, terms, ring, minimising,
                                  checks, witness="primal")
    floor = ", ".join("{} >= {}".format(k, v) for k, v in lows.items())
    if p.get("box"):
        floor = ", ".join("{} in [{}, {}]".format(n, lo, hi)
                          for n, (lo, hi) in p["box"].items())
    warnings = [t("verify.param.scope", floor=floor)]
    if region:
        warnings.append(t("verify.param.region", n=len(region),
                          conditions="; ".join("{} >= 0".format(g)
                                               for _n, g in region)))
    return VerifyReport(
        not neg and not bad and matches and claim_ok, "parametric_bound", True,
        checks=checks, warnings=warnings, method_key="verify.param.method",
        detail=t("verify.param.detail_primal_min" if minimising
                 else "verify.param.detail_primal_max",
                 bound=str(want) or "0", floor=floor))


def _verify_resultant(cert, limits) -> VerifyReport:
    """Expand `A*f + B*g` and compare with the resultant. That is the whole check."""
    from .polynomials import Poly

    p = cert.payload
    variables = tuple(p["variables"])
    f = Poly.parse(variables, p["f"])
    g = Poly.parse(variables, p["g"])
    A = Poly.parse(variables, p["A"])
    B = Poly.parse(variables, p["B"])
    res = Poly.parse(variables, p["resultant"])

    ok = not (A * f + B * g - res)
    checks = [(t("verify.resultant.identity"), ok,
               t("verify.resultant.res", res=str(res) or "0"))]

    # THE RESULTANT, BY DEFINITION: the determinant of the Sylvester matrix,
    # recomputed. The identity above is necessary and not sufficient --
    # `0 = 0*f + 0*g` satisfies it and its degree bounds for any f and g, so a
    # "resultant 0" for `t` and `t - 1`, which have no common root anywhere,
    # verified. The degrees come from f and g, not from the payload.
    from . import resultants

    try:
        k0 = variables.index(p["eliminated"])
        fc = resultants.coefficients_in(f, k0)
        gc = resultants.coefficients_in(g, k0)
        n0, m0 = len(fc) - 1, len(gc) - 1
        is_res = (n0 >= 1 and m0 >= 1 and n0 == p["deg_f"] and m0 == p["deg_g"]
                  and not (resultants.determinant(resultants.sylvester(fc, gc))
                           - res))
    except (ValueError, KeyError, resultants.Budget):
        is_res = False
    checks.append((t("verify.resultant.sylvester"), is_res,
                   t("verify.resultant.sylvester_detail")))
    ok = ok and is_res

    # The Bezout normalisation. Not needed for soundness -- the identity above
    # is the whole claim -- but a construction that broke it produced these
    # cofactors by some other route, and that is worth knowing.
    k = variables.index(p["eliminated"]) if p["eliminated"] in variables else None
    if k is not None:
        da = max((e[k] for e in A.terms), default=-1)
        db = max((e[k] for e in B.terms), default=-1)
        shaped = da < p["deg_g"] and db < p["deg_f"]
        checks.append((t("verify.resultant.degrees"), shaped,
                       t("verify.resultant.deg_detail", da=da, db=db,
                         m=p["deg_g"], n=p["deg_f"])))
        ok = ok and shaped

    warnings = []
    if not p.get("lead_f_constant") and not p.get("lead_g_constant"):
        # Both leading coefficients can vanish, and there sufficiency goes.
        warnings.append(t("verify.resultant.leading"))
    warnings.append(t("verify.resultant.closed_field"))

    return VerifyReport(
        ok, "resultant", True, checks=checks, warnings=warnings,
        method_key="verify.resultant.method",
        detail=t("verify.resultant.detail", var=p["eliminated"],
                 n=p["deg_f"], m=p["deg_g"]),
    )


def _verify_ideal(cert, limits) -> VerifyReport:
    """Expand the combination and compare. No solver, no algebra system."""
    from .polynomials import Poly, combination

    p = cert.payload
    variables = tuple(p["variables"])
    gs = [Poly.parse(variables, g) for g in p["equations"]]
    hs = [Poly.parse(variables, h) for h in p["cofactors"]]
    lhs = (Poly.const(variables, 1) if p["inconsistent"]
           else Poly.parse(variables, p["claim"]))

    checks = [(t("verify.ideal.count"), len(hs) == len(gs),
               t("verify.ideal.n", h=len(hs), g=len(gs)))]
    if len(hs) == len(gs):
        got = combination(hs, gs, variables)
        checks.append((t("verify.ideal.expands"), got == lhs,
                       t("verify.ideal.difference", d=str(got - lhs)[:60])))

    # The substitutions, replayed: each must be the definition its equation
    # IS at that point, so an edited one is refused even though the
    # cofactors -- on the original equations -- would still expand.
    if p.get("eliminated"):
        from .polynomials import linear_definition, substitute

        cur, ok_steps, active = list(gs), True, set(range(len(gs)))
        for step in p["eliminated"]:
            k, var = step.get("equation"), step.get("var")
            if not isinstance(k, int) or k not in active or var not in variables:
                ok_steps = False
                break
            r = Poly.parse(variables, step.get("by"))
            d = linear_definition(cur[k]) if cur[k] else None
            if d is None or d[0] != var or d[2] != r:
                ok_steps = False
                break
            active.discard(k)
            for j in active:
                cur[j] = substitute(cur[j], var, r)
        checks.append((t("verify.ideal.eliminated"), ok_steps,
                       ", ".join(str(s.get("var")) for s in p["eliminated"])))

    # What was cleared, from where: each denominator is ASSUMED non-zero, so
    # a cleared one missing from `nonzero` would be an assumption unsaid.
    if p.get("cleared") is not None:
        nzs = [Poly.parse(variables, z) for z in p.get("nonzero") or []]
        ok_clear, bad = True, []
        for c in p["cleared"]:
            what = c.get("of") if isinstance(c, dict) else None
            known = (what == "claim" and not p["inconsistent"]) or (
                isinstance(what, int) and not isinstance(what, bool)
                and 0 <= what < len(gs))
            d = Poly.parse(variables, c.get("denominator")) if known else None
            if not known or d is None or d.degree <= 0 or d not in nzs:
                ok_clear = False
                bad.append(str(what))
        checks.append((t("verify.ideal.cleared"), ok_clear,
                       ", ".join(bad) or str(len(p["cleared"]))))

    warnings = []
    if p["inconsistent"]:
        warnings.append(t("verify.ideal.field"))
    if p.get("nonzero"):
        nz = [str(Poly.parse(variables, z)) for z in p["nonzero"]]
        warnings.append(_note("assumed", "verify.ideal.nonzero",
                              polys="; ".join(n + " != 0" for n in nz)[:300]))
    return VerifyReport(
        all(c[1] for c in checks), "ideal", True, checks=checks,
        warnings=warnings,
        detail=t("verify.ideal.detail", n=len(gs),
                 what=t("verify.ideal.inconsistent") if p["inconsistent"]
                 else t("verify.ideal.member")),
    )


def _verify_sos(cert, limits) -> VerifyReport:
    """Square the forms, add them up, compare coefficients."""
    from . import sos as sosmod
    from .polynomials import Poly

    p = cert.payload
    variables = tuple(p["variables"])
    target = Poly.parse(variables, p["poly"])
    terms = sosmod.parse(variables, p["terms"])

    checks = [(t("verify.sos.nonneg"), all(d >= 0 for d, _ in terms),
               t("verify.sos.count", n=len(terms)))]
    got = sosmod.expand(terms, variables)
    checks.append((t("verify.sos.expands"), got == target,
                   t("verify.ideal.difference", d=str(got - target)[:60])))
    return VerifyReport(
        all(c[1] for c in checks), "sos", True, checks=checks,
        detail=t("verify.sos.detail", n=len(terms)),
    )


def _verify_number(cert, limits) -> VerifyReport:
    """Modular exponentiation, and nothing else."""
    from . import numbers

    p = cert.payload
    tree = p["tree"]

    # The tree has to be about the number the certificate NAMES. Without this,
    # a perfectly good Pratt tree for 2^31 - 1 relabelled as 2^31 verified --
    # and 2^31 is even. The tree was never wrong; nothing tied it to the claim.
    claimed = p.get("n")
    root = tree.get("n") if isinstance(tree, dict) else None
    tied = root is not None and claimed is not None and root == claimed
    checks = [(t("verify.number.same_n"), tied,
               t("verify.number.n_detail", claimed=claimed, root=root))]

    if p["question"] == "factor":
        checks += numbers.verify_factorisation(tree)
    else:
        checks += numbers.verify_pratt(tree)
    return VerifyReport(
        all(c[1] for c in checks), "number", True, checks=checks,
        detail=t("verify.number.detail", n=p["n"], checks=len(checks)),
    )



def _verify_mixed_design(cert, limits) -> VerifyReport:
    """The construction, checked; the optimality, not claimed."""
    from fractions import Fraction

    from . import exact

    p = cert.payload
    kinds = p["kinds"]
    assign = {k: exact.to_fraction(v) for k, v in p["assignment"].items()}
    cont = {k: exact.to_fraction(v) for k, v in p["continuous"].items()}
    point = dict(assign)
    point.update(cont)
    checks, warnings = [], []

    # 1. the discrete part really is discrete
    off = [k for k, v in assign.items() if v.denominator != 1]
    binary_off = [k for k, v in assign.items()
                  if kinds.get(k) == "binary" and v not in (0, 1)]
    checks.append((t("verify.mixed.integral"), not off and not binary_off,
                   t("verify.mixed.offenders",
                     names=", ".join((off + binary_off)[:3]) or "-")))

    # 2. every ORIGINAL constraint, at the full point
    bad = []
    for row in p["system"]:
        lhs = sum((exact.to_fraction(c) * point.get(v, Fraction(0))
                   for v, c in row["coeffs"].items()), Fraction(0))
        rhs = exact.to_fraction(row["rhs"])
        ok = (lhs <= rhs if row["sense"] == "<=" else
              lhs >= rhs if row["sense"] == ">=" else lhs == rhs)
        if not ok:
            bad.append(row["name"])
    checks.append((t("verify.mixed.feasible"), not bad,
                   t("verify.mixed.violated", names=", ".join(bad[:3]) or "-",
                     n=len(p["system"]))))

    # 3. the value it claims to attain
    got = sum((exact.to_fraction(c) * point.get(v, Fraction(0))
               for v, c in p["objective"].items()), Fraction(0))
    checks.append((t("verify.mixed.value"),
                   got == exact.to_fraction(p["achieved"]),
                   t("verify.lp.declared", value=p["achieved"])))

    # 4. the residual LP is the original with THIS assignment substituted.
    #    Without this the sub-certificate could be about a different problem,
    #    which is the same gap `compose` closes between a lemma and its use.
    sub = p.get("residual")
    if sub is None:
        checks.append((t("verify.mixed.residual"), False,
                       t("verify.bisect.no_cert")))
    else:
        rep = verify(Certificate.from_dict(sub), limits)
        checks.append(_sub_check(t("verify.mixed.residual"), rep, rep.detail))
        warnings.extend(rep.warnings)
        checks.append((t("verify.mixed.substituted"),
                       _residual_matches(p, assign, sub), ""))
        # CONDITIONAL OPTIMALITY is the residual's certified optimum being
        # what the continuous part reaches -- recomputed, with the discrete
        # part's contribution, rather than read from `conditional`.
        try:
            gain = sum((exact.to_fraction(p["objective"].get(v, 0)) * x
                        for v, x in assign.items()), Fraction(0))
            sp_ = sub.get("payload") or {}
            res_val = _lp_value(sp_) if sp_.get("exact") is True else None
            tied = (res_val is not None
                    and res_val == exact.to_fraction(p["achieved"]) - gain
                    and exact.to_fraction(p["conditional"]) == res_val
                    and exact.to_fraction(p["discrete_gain"]) == gain)
        except (KeyError, TypeError, ValueError, ZeroDivisionError):
            tied = False
        checks.append((t("verify.mixed.conditional"), tied,
                       t("verify.lp.declared", value=p.get("conditional"))))

    # 5. the target, compared exactly.
    #    A design that falls short is not an INVALID certificate -- it is a
    #    valid certificate for a design that falls short, and saying otherwise
    #    would read as "something is broken" when nothing is. So the shortfall
    #    is a warning and what gets CHECKED is that the arithmetic is right.
    if p.get("target") is not None:
        want = exact.to_fraction(p["target"])
        got = exact.to_fraction(p["achieved"])
        if got < want:
            warnings.append(t("verify.mixed.short",
                              value=p["achieved"], target=p["target"],
                              deficit=exact.serialize(want - got)))
        else:
            checks.append((t("verify.mixed.target"), True,
                           t("verify.mixed.margin", value=p["achieved"],
                             target=p["target"],
                             margin=exact.serialize(got - want))))

    # 6. the bound, DERIVED. It is the optimum of the relaxation carried in
    #    the payload -- verified, and shown to be this problem with every
    #    variable continuous and the same bounds. Comparing the declared
    #    `bound` with `achieved` certified nothing: editing both fields made a
    #    design worth 1 "globally optimal" where 3 was attainable.
    derived = None
    relax = p.get("relaxation")
    if relax is not None:
        rrep = verify(Certificate.from_dict(relax), limits)
        rp = relax.get("payload") or {}
        try:
            var_names = list(kinds)
            if p.get("bounds") is not None:
                if any(len(b) != 2 for b in p["bounds"].values()):
                    raise ValueError("bounds")
                bounds = {v: (b[0], b[1]) for v, b in p["bounds"].items()}
            else:
                # Written before `bounds` was recorded: the kinds say only
                # that a binary is at most 1, so that is all that is assumed.
                bounds = {v: (0, 1 if kinds.get(v) == "binary" else None)
                          for v in var_names}
            A, b, c, names = _system_leq(p["system"], p["objective"],
                                         p.get("sense", "max"), var_names,
                                         bounds)
            same = _lp_is(rp, A, b, c, names, var_names)
        except (KeyError, TypeError, ValueError):
            same = False
        ok = rrep.ok and same and rp.get("exact") is True
        checks.append((t("verify.mixed.relaxation"), ok,
                       t("verify.mixed.relaxation_detail")))
        if ok:
            derived = _lp_value(rp)
    if p.get("bound") is not None:
        checks.append((t("verify.mixed.bound_derived"),
                       derived is not None
                       and exact.to_fraction(p["bound"]) == derived,
                       t("verify.lp.declared", value=p.get("bound"))))
    reached = derived is not None and derived == exact.to_fraction(p["achieved"])
    if p.get("level") == "global_optimum" and not p.get("globally_optimal"):
        checks.append((t("verify.mixed.optimal"), False, "level"))
    if p.get("globally_optimal"):
        checks.append((t("verify.mixed.optimal"), reached,
                       t("verify.lp.declared", value=p.get("bound") or "-")))
    else:
        warnings.append(t("verify.mixed.not_optimal",
                          bound=p.get("bound") or "-"))
    if p.get("skeleton_from") == "external":
        warnings.append(t("verify.mixed.external"))

    level = p.get("level", "conditional_optimum")
    return VerifyReport(
        all(c[1] for c in checks), "mixed_design", True, checks=checks,
        warnings=warnings,
        detail=t("verify.mixed.level." + level) + " -- "
        + t("verify.mixed.detail", value=p["achieved"],
            n=len([k for k, v in assign.items() if v])),
    )


#: How `LPSpec.as_leq_system` renames and flips a row when it normalises to
#: `A x <= b`. Reading this wrong is how a certificate for a perfectly good
#: design came out INVALID: the check looked up the original name in a table
#: keyed by the normalised one, missed, and reported a mismatch that was not
#: there. Every consumer of a normalised row set needs this mapping, so it
#: lives in one place and is used by name.
def normalised_rows(name, sense):
    """The rows `as_leq_system` produces for one declared constraint.

    Returns [(row name, sign)], where the sign is what the original
    coefficients were multiplied by. An equality becomes TWO rows and both
    have to agree, which is the case the old code did not have at all.
    """
    if sense == "<=":
        return [(name, 1)]
    if sense == ">=":
        return [(name + "_geq", -1)]
    return [(name + "_le", 1), (name + "_ge", -1)]


def _residual_matches(p, assign, sub) -> bool:
    """Is the sub-certificate's system the original one, frozen at `assign`?

    With `bounds` recorded, the residual is REBUILT the way `LPSpec.frozen`
    builds it -- the discrete variables substituted, the rows' right-hand
    sides moved, the objective restricted to the continuous part, the
    continuous bounds -- and compared exactly, rows, objective and columns.
    The comparison it replaces looped over the residual's own `var_names`:
    emptied, it compared no coefficient at all, and rows it did not know
    about -- a constraint added to shrink the residual -- were never read."""
    from fractions import Fraction

    from . import exact

    kinds = p["kinds"]
    discrete = [v for v in kinds if kinds[v] != "continuous"]
    continuous = [v for v in kinds if kinds[v] == "continuous"]
    if sorted(assign) != sorted(discrete):
        return False
    if p.get("bounds") is not None:
        try:
            rows = []
            for row in p["system"]:
                moved = sum((exact.to_fraction(c) * assign[v]
                             for v, c in row["coeffs"].items() if v in assign),
                            Fraction(0))
                rows.append({"name": row["name"], "sense": row["sense"],
                             "rhs": exact.to_fraction(row["rhs"]) - moved,
                             "coeffs": {v: c for v, c in row["coeffs"].items()
                                        if v not in assign}})
            obj = {v: c for v, c in p["objective"].items() if v in continuous}
            bounds = {v: (p["bounds"][v][0], p["bounds"][v][1])
                      for v in continuous}
            A, b, c, names = _system_leq(rows, obj, p.get("sense", "max"),
                                         continuous, bounds)
        except (KeyError, TypeError, ValueError, IndexError):
            return False
        return _lp_is(sub["payload"], A, b, c, names, continuous)

    # Written before `bounds` was recorded: the original rows are checked
    # coefficient by coefficient over EVERY continuous column, and the
    # columns must be exactly the continuous variables.
    if list(sub["payload"].get("var_names") or []) != continuous:
        return False
    names = sub["payload"].get("names") or []
    var_names = sub["payload"].get("var_names") or []
    A = [exact.parse_all(r) for r in sub["payload"]["A"]]
    b = exact.parse_all(sub["payload"]["b"])
    by_name = dict(zip(names, zip(A, b)))

    for row in p["system"]:
        moved = sum((exact.to_fraction(c) * assign[v]
                     for v, c in row["coeffs"].items() if v in assign),
                    Fraction(0))
        want_rhs = exact.to_fraction(row["rhs"]) - moved
        for rname, flip in normalised_rows(row["name"],
                                           row.get("sense", "<=")):
            if rname not in by_name:
                return False
            got_row, got_rhs = by_name[rname]
            if got_rhs != flip * want_rhs:
                return False
            for j, v in enumerate(var_names):
                if got_row[j] != exact.to_fraction(row["coeffs"].get(v, 0)) * flip:
                    return False
    return True



def _verify_gap(cert, limits) -> VerifyReport:
    from . import exact

    p = cert.payload
    checks, warnings = [], []

    for key, label in (("fractional", t("verify.gap.fractional")),
                       ("integral", t("verify.gap.integral"))):
        sub = p.get(key)
        if sub is None:
            checks.append((label, False, t("verify.bisect.no_cert")))
            continue
        rep = verify(Certificate.from_dict(sub), limits)
        checks.append(_sub_check(label, rep, rep.detail))
        warnings.extend(rep.warnings)

    # The two halves must be about the SAME packing. Without this the gap is
    # a subtraction of two numbers that were never compared.
    same = _same_packing(p)
    checks.append((t("verify.gap.same"), same, ""))

    mu, nu = exact.to_fraction(p["mu"]), exact.to_fraction(p["nu"])
    # mu and nu ARE the two halves' numbers, recomputed from what was
    # verified. Checking only `mu - nu = gap` accepted a gap of 99 beside two
    # sub-certificates that both said 1.
    frac = (p.get("fractional") or {}).get("payload") or {}
    whole = (p.get("integral") or {}).get("payload") or {}
    try:
        tied = (frac.get("exact") is True and _lp_value(frac) == mu
                and exact.to_fraction(whole["achieved"]) == nu
                and p.get("level") == whole.get("level"))
    except (KeyError, TypeError, ValueError, ZeroDivisionError):
        tied = False
    checks.append((t("verify.gap.tied"), tied,
                   t("verify.gap.tied_detail", mu=p["mu"], nu=p["nu"])))
    checks.append((t("verify.gap.arithmetic"),
                   mu - nu == exact.to_fraction(p["gap"]),
                   "{} - {} = {}".format(p["mu"], p["nu"], p["gap"])))
    checks.append((t("verify.gap.order"), nu <= mu,
                   t("verify.gap.relaxation")))

    if p.get("level") != "global_optimum":
        warnings.append(t("verify.gap.nu_not_optimal"))

    return VerifyReport(
        all(c[1] for c in checks), "gap", False, checks=checks,
        warnings=warnings,
        detail=t("verify.gap.detail", mu=p["mu"], nu=p["nu"], gap=p["gap"]),
    )


def _system_leq(system, objective, sense, var_names, bounds=None):
    """The `A x <= b` an `LPSpec` with these rows, this objective and these
    variable bounds normalises to -- the same `as_leq_system` the producer
    used, so a sub-certificate can be compared with it EXACTLY."""
    from . import exact
    from .spec import LPSpec

    F = exact.to_fraction
    s = LPSpec(sense=sense)
    for v in var_names:
        lo, hi = (bounds or {}).get(v, (0, None))
        s.variable(v, F(0) if lo is None else F(lo),
                   None if hi is None else F(hi))
    s.objective({v: F(c) for v, c in dict(objective).items()})
    for row in system:
        s.constraint({v: F(c) for v, c in dict(row["coeffs"]).items()},
                     row["sense"], F(row["rhs"]), name=row["name"])
    return s.as_leq_system()


def _lp_is(sub_payload, A, b, c, names, var_names) -> bool:
    """Is this `lp_dual` payload about exactly this system?"""
    from . import exact

    try:
        return ([exact.parse_all(r) for r in sub_payload["A"]] == A
                and exact.parse_all(sub_payload["b"]) == list(b)
                and exact.parse_all(sub_payload["c"]) == list(c)
                and list(sub_payload.get("names") or []) == list(names)
                and list(sub_payload.get("var_names") or []) == list(var_names))
    except (KeyError, TypeError, ValueError, ZeroDivisionError):
        return False


def _lp_value(sub_payload):
    """The optimum an exact `lp_dual` payload certifies, in its declared
    sense -- the number a composite certificate may use, recomputed rather
    than read from wherever else it was written down."""
    from . import exact

    v = exact.to_fraction(sub_payload["objective"])
    return -v if sub_payload.get("sense") == "min" else v


def _same_packing(p) -> bool:
    """Both sides are about the same packing: the fractional LP IS the
    integral side's system and objective, row for row and coefficient for
    coefficient -- not merely the same row names, which was all this used to
    compare."""
    frac = (p.get("fractional") or {}).get("payload") or {}
    whole = (p.get("integral") or {}).get("payload") or {}
    system = whole.get("system")
    if not system or not frac.get("names"):
        return False
    try:
        var_names = list(whole["kinds"])
        A, b, c, names = _system_leq(system, whole["objective"],
                                     whole.get("sense", "max"), var_names)
    except (KeyError, TypeError, ValueError):
        return False
    return _lp_is(frac, A, b, c, names, var_names)



def _verify_farkas_ray(cert, limits) -> VerifyReport:
    """Three dot products. That is the whole thing."""
    from fractions import Fraction

    from . import exact

    p = cert.payload
    A = [exact.parse_all(r) for r in p["A"]]
    b, y = exact.parse_all(p["b"]), exact.parse_all(p["y"])
    cols = len(A[0]) if A else 0
    # One multiplier and one right-hand side per row, every row one length:
    # `zip` below would read a shorter system on its prefix.
    if not (len(y) == len(A) == len(b) and all(len(r) == cols for r in A)):
        return VerifyReport(False, "farkas_ray", True, checks=[(
            t("verify.lp.shapes"), False,
            "{} rows, {} rhs, {} multipliers".format(len(A), len(b), len(y)))])

    checks = [
        (t("verify.ray.nonneg"), all(v >= 0 for v in y),
         "min(y) = {}".format(exact.serialize(min(y)) if y else "-")),
        (t("verify.ray.columns"),
         all(sum(A[i][j] * y[i] for i in range(len(A))) >= 0
             for j in range(cols)), "A^T y >= 0"),
    ]
    dot = sum(bi * yi for bi, yi in zip(b, y))
    checks.append((t("verify.ray.negative"), dot < 0,
                   "b.y = {}".format(exact.serialize(dot))))
    return VerifyReport(
        all(c[1] for c in checks), "farkas_ray", True, checks=checks,
        detail=t("verify.ray.detail", n=len(y)),
    )


def _node_closes(root, node, incumbent):
    """Does this node close ITS OWN problem? Returns (ok, reason).

    The node's linear program is rebuilt from the root system and the node's
    fixings -- by the same function the producer used, so there is no second
    reading of it -- and then the stored vectors are checked against THAT.
    A dual belonging to another node no longer fits, because the matrix it is
    checked against is not the one it came from.
    """
    from . import exact, tree

    fixed = tree.fixings(node["fixed"])
    try:
        node_spec, const = tree.restrict(root, fixed)
        A, b, c = _leq_parts(node_spec)
    except (KeyError, ValueError, TypeError):
        return False, "bad"

    if node["why"] == "infeasible":
        ray = node.get("ray")
        if ray is None:
            return False, "open"
        y = exact.parse_all(ray)
        if len(y) != len(A):
            return False, "bad"
        # y >= 0, A^T y >= 0, b.y < 0: the subtree is empty.
        if any(v < 0 for v in y):
            return False, "bad"
        for j in range(len(c)):
            if sum(A[i][j] * y[i] for i in range(len(A))) < 0:
                return False, "bad"
        return (sum(bi * yi for bi, yi in zip(b, y)) < 0), "bad"

    if node.get("dual") is None or node.get("bound") is None:
        return False, "open"
    x = exact.parse_all(node.get("primal") or [])
    y = exact.parse_all(node["dual"])
    if len(y) != len(A) or len(x) != len(c):
        return False, "bad"
    if any(v < 0 for v in y) or any(v < 0 for v in x):
        return False, "bad"
    # dual feasible: A^T y >= c, so b.y bounds the relaxation from above
    for j in range(len(c)):
        if sum(A[i][j] * y[i] for i in range(len(A))) < c[j]:
            return False, "bad"
    # primal feasible, so the two values bracket the optimum
    for i in range(len(A)):
        if sum(A[i][j] * x[j] for j in range(len(c))) > b[i]:
            return False, "bad"
    value = sum(bi * yi for bi, yi in zip(b, y))
    if sum(cj * xj for cj, xj in zip(c, x)) != value:
        return False, "bad"
    # and the bound the node claims is that value plus what the fixings pay
    if const + value != exact.to_fraction(node["bound"]):
        return False, "bad"
    # closing on a bound means the subtree cannot beat what is already held
    return exact.to_fraction(node["bound"]) <= incumbent, "bad"


def _node_bound_holds(root, node) -> bool:
    """Is the node's declared bound an upper bound for ITS OWN subproblem?

    The same arithmetic `_node_closes` performs, without the last question.
    Closing asks two things -- the bound is real, AND it does not beat the
    incumbent -- and a frontier needs only the first: an OPEN node has not
    been closed, and the point of carrying its dual is that its subtree still
    cannot exceed the number it declares.
    """
    from . import exact

    if node.get("dual") is None or node.get("bound") is None:
        return False
    fake = dict(node, why="bound")
    ok, _why = _node_closes(root, fake,
                            exact.to_fraction(node["bound"]))
    return ok


def _leq_parts(node_spec):
    """`max c.x, A x <= b, x >= 0` for a node, the same way the producer saw it."""
    from . import exact

    A, b, c, _names = node_spec.as_leq_system()
    return ([[exact.to_fraction(v) for v in row] for row in A],
            [exact.to_fraction(v) for v in b],
            [exact.to_fraction(v) for v in c])


def branch_frontier_certificate(incumbent, incumbent_cert, nodes, open_nodes,
                                bound, order, sense, system, reason,
                                original_sense=None, original_optimum=None,
                                title="") -> Certificate:
    """A search that ran out of budget, as an artefact instead of a log.

    `bb` used to return `RESOURCE_EXHAUSTED` with no certificate at all, and
    its own status report said so in as many words: "Not a certificate -- a
    status report". It also discarded the stack of nodes it had not opened.
    So hours of search left nothing that could be verified, archived, resumed
    or combined, which is the whole of what a user meant by asking for a
    frontier.

    WHAT IT CLAIMS, and it is an interval rather than a number:

        the optimum lies in [incumbent, bound]
        this design attains `incumbent`
        these OPEN subproblems are everything that remains

    The third clause is the one that makes it a certificate rather than a
    log. It is checked the way `branch_bound` checks completeness -- every
    branching node has all its children, and every child is closed, branching
    or declared open -- so a frontier that quietly dropped a subtree fails
    exactly as a tree that dropped one does.

    WHAT IT DOES NOT CLAIM: that `incumbent` is optimal. That is the point.

    An open node carries its own dual. Inheriting the parent's bound would
    have been free, and would have inherited a number nothing checks: a
    branching node's `bound` is not verified anywhere, because in a completed
    tree no claim rests on it. Here one does.
    """
    return Certificate(
        kind="branch_frontier",
        solver_free=True,
        payload={
            "incumbent": incumbent, "incumbent_cert": incumbent_cert,
            "nodes": nodes, "open": open_nodes, "bound": bound,
            "order": list(order), "sense": sense, "system": system,
            "reason": reason,
            "original_sense": original_sense or sense,
            "original_optimum": original_optimum,
            "title": title,
        },
        note_key="cert.note.branch_frontier",
    )


def _verify_branch_frontier(cert, limits) -> VerifyReport:
    """An interval, a design that reaches its lower end, and a frontier that
    accounts for everything still open."""
    from . import exact, tree

    p = cert.payload
    incumbent = exact.to_fraction(p["incumbent"])
    claimed = exact.to_fraction(p["bound"])
    nodes, opens = p["nodes"], p["open"]
    checks, warnings = [], []

    by_key = {_node_id(n["fixed"]): n for n in nodes}
    open_by_key = {_node_id(o["fixed"]): o for o in opens}
    both = set(by_key) & set(open_by_key)
    checks.append((t("verify.bb.unique"),
                   len(by_key) == len(nodes)
                   and len(open_by_key) == len(opens) and not both,
                   t("verify.bb.duplicates",
                     n=len(nodes) - len(by_key) + len(opens)
                     - len(open_by_key) + len(both))))

    sub = p.get("incumbent_cert")
    if sub is None:
        checks.append((t("verify.bb.incumbent"), False,
                       t("verify.bisect.no_cert")))
    else:
        rep = verify(Certificate.from_dict(sub), limits)
        reached = exact.to_fraction(
            (sub.get("payload") or {}).get("achieved") or p["incumbent"])
        checks.append((t("verify.bb.incumbent"),
                       rep.ok and reached == incumbent,
                       t("verify.lp.declared", value=p["incumbent"])))

    system = p.get("system")
    root = tree.spec_of(system) if system else None
    if root is None:
        # Without it a node's dual is a dual for SOME linear program and
        # nothing says which, so nothing below can be tied down.
        checks.append((t("verify.bb.tied"), False, t("verify.bb.untied")))
        return VerifyReport(False, "branch_frontier", True, checks=checks,
                            detail=t("verify.frontier.detail",
                                     lo=p["incumbent"], hi=p["bound"],
                                     n=len(opens)))

    # Every branching node has all its children, and each child is accounted
    # for: closed, branching, or open. A frontier that dropped a subtree
    # reads exactly like one that explored it.
    # The root is there -- explored or still open -- and a branch lists every
    # value its variable can take: the two holes `branch_bound` had in 0.22.
    from .engines.bb import _values

    checks.append((t("verify.bb.root"), "" in by_key or "" in open_by_key,
                   str(len(nodes) + len(opens))))
    short = []
    for n in nodes:
        if n["why"] != "branch":
            continue
        on = n.get("on")
        want = (_values(root, on) if on in root.bounds
                and root.kinds.get(on) in ("integer", "binary") else None)
        if want is None or on in {v for v, _x in n["fixed"]} or \
                sorted(n.get("values") or []) != sorted(want):
            short.append("{}@{}".format(on, _node_id(n["fixed"]) or "root"))
    checks.append((t("verify.bb.domain"), not short, ", ".join(short[:3]) or "-"))
    missing = []
    for n in nodes:
        if n["why"] != "branch":
            continue
        for val in n["values"]:
            child = _node_id(list(n["fixed"]) + [[n["on"], val]])
            if child not in by_key and child not in open_by_key:
                missing.append("{}={}".format(n["on"], val))
    checks.append((t("verify.bb.covered"), not missing,
                   t("verify.bb.missing", names=", ".join(missing[:3]) or "-",
                     n=len(missing))))

    bad_close = []
    for n in nodes:
        if n["why"] == "branch":
            continue
        ok, _why = _node_closes(root, n, incumbent)
        if not ok:
            bad_close.append(_node_id(n["fixed"]) or "root")
    checks.append((t("verify.bb.closed"), not bad_close,
                   t("verify.bb.open", names=", ".join(bad_close[:3]) or "-",
                     n=len(bad_close))))

    # An OPEN node carries its own dual, and the interval's upper end is the
    # largest of them. A node whose dual does not hold is worse than an
    # unexplored one: it claims a limit it cannot support.
    bad_open, worst = [], incumbent
    for o in opens:
        # The dual belongs to the PARENT's program, and the open node is a
        # restriction of it: fixing one more variable can only shrink the
        # feasible set, so the parent's bound bounds the child too. Both
        # halves are checked -- the dual against the parent's derived matrix,
        # and that the child really does extend the parent.
        parent = dict(o, fixed=o.get("from") or [], why="bound")
        extends = (list(o.get("from") or [])
                   == list(o["fixed"])[:len(o.get("from") or [])])
        if not extends or not _node_bound_holds(root, parent):
            bad_open.append(_node_id(o["fixed"]) or "root")
            continue
        worst = max(worst, exact.to_fraction(o["bound"]))
    checks.append((t("verify.frontier.bounded"), not bad_open,
                   t("verify.frontier.unbounded",
                     names=", ".join(bad_open[:3]) or "-", n=len(bad_open))))

    checks.append((t("verify.frontier.interval"),
                   not bad_open and worst == claimed and incumbent <= claimed,
                   t("verify.frontier.range", lo=exact.serialize(incumbent),
                     hi=exact.serialize(worst))))

    warnings.append(t("verify.frontier.scope"))
    return VerifyReport(
        all(c[1] for c in checks), "branch_frontier", True, checks=checks,
        warnings=warnings,
        detail=t("verify.frontier.detail", lo=p["incumbent"], hi=p["bound"],
                 n=len(opens)),
    )


def _verify_branch_bound(cert, limits) -> VerifyReport:
    """Every leaf closed, and the tree covering everything it should."""
    from fractions import Fraction

    from . import exact, tree

    p = cert.payload
    incumbent = exact.to_fraction(p["incumbent"])
    nodes = p["nodes"]
    checks, warnings = [], []

    by_key = {_node_id(n["fixed"]): n for n in nodes}
    checks.append((t("verify.bb.unique"), len(by_key) == len(nodes),
                   t("verify.bb.duplicates", n=len(nodes) - len(by_key))))

    # The incumbent is a design that exists and attains the claimed value.
    sub = p.get("incumbent_cert")
    if sub is None:
        checks.append((t("verify.bb.incumbent"), False,
                       t("verify.bisect.no_cert")))
    else:
        rep = verify(Certificate.from_dict(sub), limits)
        reached = exact.to_fraction(
            (sub.get("payload") or {}).get("achieved") or p["incumbent"])
        checks.append((t("verify.bb.incumbent"), rep.ok and reached == incumbent,
                       t("verify.lp.declared", value=p["incumbent"])))

    # The root problem, from which every node's problem is DERIVED. Without
    # it a node's certificate is a certificate for some linear program and
    # nothing says which -- so an easy subtree's dual closes a hard one.
    system = p.get("system")
    root = tree.spec_of(system) if system else None
    if root is None:
        warnings.append(_note("partial", "verify.bb.untied"))

    # THE ROOT, AND EVERY VALUE OF A BRANCH. A tree with no nodes had nothing
    # missing and nothing open, and verified; a branch listing only `x = 0`
    # never examined `x = 1`. The root must be there, and a branch on `x`
    # must list exactly the values `x` can take -- by the producer's own
    # function, from the root system's bounds, not by a second reading.
    checks.append((t("verify.bb.root"), "" in by_key, str(len(nodes))))
    if root is not None:
        from .engines.bb import _values

        short = []
        for n in nodes:
            if n["why"] != "branch":
                continue
            on = n.get("on")
            fixed_vars = {v for v, _x in n["fixed"]}
            want = (_values(root, on) if on in root.bounds
                    and root.kinds.get(on) in ("integer", "binary") else None)
            if want is None or on in fixed_vars or \
                    sorted(n.get("values") or []) != sorted(want):
                short.append("{}@{}".format(on, _node_id(n["fixed"]) or "root"))
        checks.append((t("verify.bb.domain"), not short,
                       ", ".join(short[:3]) or "-"))
    else:
        empty = [_node_id(n["fixed"]) or "root" for n in nodes
                 if n["why"] == "branch" and not n.get("values")]
        checks.append((t("verify.bb.domain"), not empty,
                       ", ".join(empty[:3]) or "-"))

    # Every node is closed, or branches and its children are all present.
    bad_close, missing, open_nodes = [], [], []
    for n in nodes:
        why = n["why"]
        if why == "branch":
            for val in n["values"]:
                child = list(n["fixed"]) + [[n["on"], val]]
                if _node_id(child) not in by_key:
                    missing.append("{}={}".format(n["on"], val))
            continue

        where = _node_id(n["fixed"]) or "root"
        if root is not None:
            ok, why_not = _node_closes(root, n, incumbent)
            if why_not == "open":
                open_nodes.append(where)
            elif not ok:
                bad_close.append(where)
            continue

        # Older certificates: the nested form, checked on its own terms. The
        # warning above says what that does not establish.
        if n.get("cert") is None or (why != "infeasible"
                                     and n.get("bound") is None):
            open_nodes.append(where)
            continue
        r = verify(Certificate.from_dict(n["cert"]), limits)
        if not r.ok or (why != "infeasible"
                        and exact.to_fraction(n["bound"]) > incumbent):
            bad_close.append(where)

    checks.append((t("verify.bb.covered"), not missing,
                   t("verify.bb.missing", names=", ".join(missing[:3]) or "-",
                     n=len(missing))))
    if root is not None:
        checks.append((t("verify.bb.tied"), not bad_close,
                       t("verify.bb.derived", n=sum(
                           1 for n in nodes if n["why"] != "branch"))))
    checks.append((t("verify.bb.closed"), not bad_close and not open_nodes,
                   t("verify.bb.open", names=", ".join(
                       (bad_close + open_nodes)[:3]) or "-",
                     n=len(bad_close) + len(open_nodes))))

    kinds = {}
    for n in nodes:
        kinds[n["why"]] = kinds.get(n["why"], 0) + 1
    return VerifyReport(
        all(c[1] for c in checks), "branch_bound",
        # Not hardcoded any more. A tied tree closes every node by exact
        # rational arithmetic over a system it derives itself, which is the
        # whole point of carrying the root system.
        bool(cert.solver_free), checks=checks,
        warnings=warnings,
        detail=t("verify.bb.detail", value=p["incumbent"], n=len(nodes),
                 bound=kinds.get("bound", 0), inf=kinds.get("infeasible", 0),
                 leaf=kinds.get("leaf", 0)),
    )


def _node_id(fixed) -> str:
    return ",".join("{}={}".format(v, x) for v, x in fixed)



def _verify_asymptotic(cert, limits) -> VerifyReport:
    """Substitute, collect, read off the exponent. No solver, no spec."""
    from fractions import Fraction

    from . import asymptotics

    p = cert.payload
    orders = {k: Fraction(v) for k, v in p["orders"].items()}
    poly = asymptotics.Laurent({
        tuple((s, int(e)) for s, e in row["monomial"]): Fraction(row["coefficient"])
        for row in p["laurent"]})

    checks, warnings = [], []
    try:
        got = asymptotics.order(poly, orders, p["var"])
    except asymptotics.NotAsymptotic as e:
        return VerifyReport(False, "asymptotic", True,
                            detail=str(e))

    checks.append((t("verify.order.degree"), got["degree"] == p["degree"],
                   t("verify.order.recomputed", degree=got["degree"] or "-",
                     declared=p["degree"] or "-")))
    checks.append((t("verify.order.verdict"), got["verdict"] == p["verdict"],
                   t("order." + got["verdict"])))
    checks.append((t("verify.order.cancelled"),
                   got["cancelled"] == p.get("cancelled", 0),
                   t("verify.order.cancelled_n", n=got["cancelled"])))

    if p.get("expect") is not None and p["expect"] != p["verdict"]:
        warnings.append(t("verify.order.disagrees",
                          want=t("order." + p["expect"]),
                          got=t("order." + p["verdict"])))
    # Said every time, because it is the one thing a reader will forget.
    warnings.append(t("verify.order.constants", var=p["var"]))

    return VerifyReport(
        all(c[1] for c in checks), "asymptotic", True, checks=checks,
        warnings=warnings,
        detail=t("verify.order.detail", degree=p["degree"] or "-",
                 var=p["var"], verdict=t("order." + p["verdict"])),
    )


def _verify_model(cert, limits) -> VerifyReport:
    import z3

    p = cert.payload
    formula = z3.And(*z3.parse_smt2_string(p["smt2"]))
    subs = []
    for name, pair in p["assignment"].items():
        sort, val = pair
        subs.append((_const(z3, name, sort), _value(z3, sort, val)))
    got = z3.simplify(z3.substitute(formula, *subs)) if subs else z3.simplify(formula)
    ok = z3.is_true(got)
    return VerifyReport(
        ok, "model", True,
        checks=[(t("verify.model.satisfies"), ok, str(got))],
        detail="" if ok else t("verify.model.fails"),
    )


def _verify_unsat_core(cert, limits) -> VerifyReport:
    # With Farkas multipliers attached the core needs no solver at all: expand
    # the combination and read off the contradiction. That is the difference
    # between "z3 says so again" and "here is the arithmetic".
    if cert.payload.get("multipliers"):
        return _verify_core_by_farkas(cert)
    return _verify_core_by_solver(cert, limits)


def _verify_core_by_farkas(cert) -> VerifyReport:
    """`sum lambda_i * row_i` is a contradiction, in exact rationals."""
    from fractions import Fraction

    from . import linarith

    p = cert.payload
    rows = linarith.parse_rows(p["rows"])
    lams = [Fraction(x) for x in p["multipliers"]]
    nonneg = all(l >= 0 for l in lams)
    ok, const, strict = linarith.is_contradiction(rows, lams)

    # The rows have to BE the core. Both forms are in the payload and only one
    # was being read, so a certificate could carry a bogus `core_smt2` beside
    # a valid multiplier set -- and `compose` reads the SMT2 for its entailment
    # check, so the two disagreeing is exactly the gap `compose` exists to
    # close, reopened one level down.
    tied = _rows_match_smt2(rows, p.get("core_smt2") or "")

    used = [n for (n, _, _), l in zip(rows, lams) if l]
    # THE NAMES ARE THE ROWS'. `names` is what a reader quotes and what
    # `compose` reads to see which hypotheses a step used; reversed or cut
    # short, it named other hypotheses than the rows the combination closes.
    # An EQUALITY is two rows, `X` and `X_rev` (its negation), and one
    # hypothesis: `names` has `X` once. Requiring a name per row refused
    # every core with an equality in it -- `prove` failed its own self-check
    # on `2 nu = l - 5`.
    named = (len(lams) == len(rows)
             and list(p.get("names") or []) == _hypothesis_names(rows))
    tied = tied and named
    checks = [
        (t("verify.core.rows_match"), tied, ""),
        (t("verify.farkas.nonneg"), nonneg, ""),
        (t("verify.core.combination"), ok,
         t("verify.core.closes", const=str(const),
           rel="<" if strict else "<=")),
    ]
    good = nonneg and ok and tied
    return VerifyReport(
        good, "unsat_core", True,
        checks=checks,
        warnings=_core_warnings(cert),
        method_key="verify.core.by_farkas",
        detail=t("verify.core.detail_farkas", n=len(used),
                 names=", ".join(n for n in used if n != "__goal__")),
    )


def _hypothesis_names(rows) -> list:
    """The hypotheses the rows come from: a row `X_rev` that is the negation
    of the row `X` just before it is the other half of the equality `X`."""
    out = []
    for i, (name, poly, rel) in enumerate(rows):
        prev = rows[i - 1] if i else None
        if prev and name == prev[0] + "_rev" and rel == prev[2] \
                and poly == {m: -c for m, c in prev[1].items()}:
            continue
        out.append(name)
    return out


def _rows_match_smt2(rows, smt2: str) -> bool:
    """Are the stored rows the same system as the stored SMT-LIB2?

    Re-parsed and re-normalised rather than compared as text: the same
    inequality has many spellings, and a check that only caught a different
    spelling would be a check on formatting.
    """
    import z3

    from . import linarith

    if not smt2.strip():
        return False
    try:
        formulas = list(z3.parse_smt2_string(smt2))
    except z3.Z3Exception:
        return False

    want = []
    for _n, f in linarith._flat([("", g) for g in formulas]):
        try:
            poly, rel = linarith.as_row(f)
        except Exception:
            return False
        if rel == "=":
            want.append((poly, "<="))
            want.append(({m: -c for m, c in poly.items()}, "<="))
        else:
            want.append((poly, rel))
    got = [(poly, rel) for _, poly, rel in rows]
    if len(got) != len(want):
        return False
    return all(any(p == q and r == s for q, s in want) for p, r in got)


def _core_warnings(cert) -> list:
    out = []
    if cert.payload.get("clash"):
        out.append(t("verify.core.vacuous_named",
                     names=", ".join(cert.payload["clash"])))
    elif cert.payload.get("vacuous"):
        out.append(t("verify.core.vacuous"))
    # Cited hypotheses are SAID, not graded: the certificate proves the
    # implication from them, completely, and that is what its degree is
    # about. Whether the cited result is true is outside it -- and has to be
    # visible every time it is verified.
    for name, source in sorted((cert.payload.get("citations") or {}).items()):
        out.append(t("verify.core.cited", name=name, source=source))
    return out


def _verify_core_by_solver(cert, limits) -> VerifyReport:
    import z3

    from .limits import Limits

    from . import isolated

    lim = limits or Limits()
    fs = list(z3.parse_smt2_string(cert.payload["core_smt2"]))
    if isolated.risky(fs):
        # z3 does not look at its clock here: a check that stops on time
        # needs a process that can be stopped.
        s = isolated.decide(fs, lim)
        r = {"sat": z3.sat, "unsat": z3.unsat}.get(s.status, z3.unknown)
    else:
        s = z3.Solver()
        lim.apply_to(s)
        for f in fs:
            s.add(f)
        r = s.check()
    ok = r == z3.unsat
    n = len(cert.payload["names"])
    # One name per formula of the core, each once.
    formulas = len(list(z3.parse_smt2_string(cert.payload["core_smt2"])))
    named = n == formulas and len(set(cert.payload["names"])) == n
    ok = ok and named
    rep = VerifyReport(
        ok, "unsat_core", False,
        checks=[(t("verify.core.unsat"), r == z3.unsat, str(r)),
                (t("verify.core.named"), named,
                 t("verify.proof.assumptions_count", names=n,
                   formulas=formulas))],
        warnings=_core_warnings(cert) + [t("verify.core.resolved")],
        detail=t("verify.core.detail", n=n),
    )
    if r == z3.unknown:
        rep.undecide(t("verify.core.unsat"), s)
    return rep


def _verify_lp_dual(cert, limits) -> VerifyReport:
    p = cert.payload
    if p.get("exact"):
        return _verify_lp_dual_exact(p)
    rep = _verify_lp_dual_float(p)
    if "claim_scope" in p and p["claim_scope"] != "float_candidate":
        rep.checks.append((t("verify.lp.claim_scope"), False,
                           "{} / float_candidate".format(p["claim_scope"])))
        rep.ok = False
    return rep


def _verify_lp_dual_exact(p) -> VerifyReport:
    """No tolerances. If this passes, that is the optimum and there is no more to say."""
    from . import exact

    A = [exact.parse_all(r) for r in p["A"]]
    b, c = exact.parse_all(p["b"]), exact.parse_all(p["c"])
    x, y = exact.parse_all(p["primal"]), exact.parse_all(p["dual"])

    # Shapes first. `zip` truncates in silence, so a primal one entry short
    # verified: every check ran over the prefix and none of them noticed the
    # variable that was missing.
    shapes = (len(x) == len(c) and len(y) == len(A)
              and all(len(row) == len(c) for row in A) and len(b) == len(A))
    if not shapes:
        return VerifyReport(
            False, "lp_dual", True,
            checks=[(t("verify.lp.shapes"), False,
                     t("verify.lp.shape_detail", x=len(x), c=len(c),
                       y=len(y), rows=len(A)))],
            detail=t("verify.lp.shape_detail", x=len(x), c=len(c),
                     y=len(y), rows=len(A)))

    rep = exact.check_lp(A, b, c, x, y)

    # Free variables were split as x = x_pos - x_neg. The two columns must be
    # exact negatives, in every row and in the objective, or the certified
    # program is not the one with a free variable in it.
    split_checks = []
    if p.get("free_split"):
        index = {v: j for j, v in enumerate(p.get("var_names") or [])}
        wrong = []
        for v, (pos, neg) in sorted(p["free_split"].items()):
            i, k = index.get(pos), index.get(neg)
            if (i is None or k is None or c[i] != -c[k]
                    or any(row[i] != -row[k] for row in A)):
                wrong.append(v)
        split_checks.append((t("verify.lp.free_split"), not wrong,
                             ", ".join(wrong[:4]) or
                             ", ".join(sorted(p["free_split"]))))

    map_checks, map_warnings = _check_packing_map(p, A)
    split_checks = split_checks + map_checks
    selection_checks = []
    sel = p.get("dual_selection")
    if sel is not None:
        selection_checks.append(_check_dual_selection(A, b, c, y, p, sel))

    checks = split_checks + selection_checks + [
        (t("verify.lp.primal_nonneg"), rep["primal_nonneg"], ""),
        (t("verify.lp.primal_feasible"), rep["primal_feasible"],
         "" if rep["primal_feasible"] else _row_violation(A, b, x, p.get("names"))),
        (t("verify.lp.dual_nonneg"), rep["dual_nonneg"],
         "min(y)={}".format(exact.serialize(min(y)) if y else "-")),
        (t("verify.lp.dual_feasible"), rep["dual_feasible"],
         "" if rep["dual_feasible"] else _column_violation(A, c, y, p.get("var_names"))),
        (t("verify.lp.strong"), rep["strong_duality"],
         "c.x={} | b.y={}".format(exact.serialize(rep["objective"]),
                                  exact.serialize(rep["dual_bound"]))),
        (t("verify.lp.objective"),
         exact.to_fraction(p["objective"]) == rep["objective"],
         t("verify.lp.declared", value=p["objective"])),
    ]

    warnings = list(map_warnings)
    if p.get("integer"):
        # The dual is a bound on the integer optimum, never the optimum
        # itself. Whether the two coincide is a separate, checkable fact.
        pt = p.get("integral_point")
        if pt is None:
            warnings.append(t("verify.lp.ilp_bound"))
        else:
            xi = exact.parse_all(pt)
            # One coordinate per column: `zip` below would read a longer
            # point on its first entries and say nothing about the rest.
            feasible = len(xi) == len(c) and all(v >= 0 for v in xi) and all(
                sum(a * v for a, v in zip(row, xi)) <= rhs
                for row, rhs in zip(A, b))
            value = sum(ci * v for ci, v in zip(c, xi))

            # The point is called integral, so check that it IS. Feasibility
            # and the objective say nothing about it: `x = 3/2` satisfies
            # `x <= 3` and hits its declared value perfectly well, and used to
            # pass. Per-variable, against the DECLARED kind, because a mixed
            # problem's continuous weights are fractional on purpose.
            kinds = p.get("kinds") or {}
            names = p.get("var_names") or []
            off, binary_off = [], []
            for j, v in enumerate(xi):
                name = names[j] if j < len(names) else str(j)
                kind = kinds.get(name, "integer" if p.get("integer")
                                 else "continuous")
                if kind == "continuous":
                    continue
                if v.denominator != 1:
                    off.append(name)
                elif kind == "binary" and v not in (0, 1):
                    binary_off.append(name)
            checks.append((t("verify.lp.integral_integral"),
                           not off and not binary_off,
                           t("verify.lp.offenders",
                             names=", ".join((off + binary_off)[:3]) or "-")))
            checks.append((t("verify.lp.integral_feasible"), feasible,
                           t("verify.lp.declared",
                             value=exact.serialize(value))))
            checks.append((t("verify.lp.integral_declared"),
                           exact.to_fraction(p["integral_objective"]) == value,
                           p["integral_objective"]))
            if value != rep["objective"]:
                # In the declared sense, like everything else a reader sees.
                f = -1 if p.get("sense") == "min" else 1
                warnings.append(t("verify.lp.ilp_gap",
                                  value=exact.serialize(f * value),
                                  bound=exact.serialize(f * rep["objective"])))

    # The declared loads, recomputed from the primal rather than believed.
    for load in p.get("loads") or []:
        xs = {v: f for v, f in zip(p.get("var_names") or [],
                                   exact.parse_all(p["primal"] or []))}
        got = sum((exact.to_fraction(c) * xs.get(v, 0)
                   for v, c in (load.get("coeffs") or {}).items()),
                  exact.to_fraction(0))
        want = exact.to_fraction(load["bound"])
        declared = exact.to_fraction(load["achieved"])
        sense = load.get("sense", "<=")
        holds = (got <= want if sense == "<=" else
                 got >= want if sense == ">=" else got == want)
        checks.append((t("verify.lp.load", name=load["name"]),
                       holds and got == declared,
                       t("verify.lp.load_detail", got=exact.serialize(got),
                         sense=sense, bound=load["bound"],
                         slack=load.get("slack", "?"))))

    # A target turns "here is the optimum" into "here is a bound that meets
    # what you needed", which for an existence proof is the whole question.
    if p.get("target") is not None:
        want = exact.to_fraction(p["target"])
        value = exact.to_fraction(p.get("integral_objective")
                                  or p["objective"])
        if value >= want:
            checks.append((t("verify.lp.target"), True,
                           t("verify.lp.margin", value=exact.serialize(value),
                             target=p["target"],
                             margin=exact.serialize(value - want))))
        else:
            warnings.append(t("verify.lp.short", value=exact.serialize(value),
                              target=p["target"],
                              deficit=exact.serialize(want - value)))

    # THE FRAME. `A`, `b`, `c`, `primal` and `dual` are stored in the
    # internal MAXIMISED system, because that is the one the arithmetic above
    # closes: `c.x == b.y` only holds there. For `sense: min` the declared
    # optimum is the negation, and nothing here used to perform it -- so a
    # minimisation whose answer is 3/2 was reported, archived and re-verified
    # as -3/2, and it verified, because the artefact was consistent with
    # itself and wrong about what it claimed. Found by putting a minimisation
    # ILP through `opt`, which is the shape of every "minimum deletion"
    # question.
    flip = -1 if p.get("sense") == "min" else 1
    value = exact.serialize(flip * rep["objective"])

    # The declared-sense numbers, RECOMPUTED from the system above rather than
    # read. A field nothing checks is a field that can be forged, and this one
    # is the number a reader of the JSON will quote.
    declared = p.get("declared") or {}
    if declared:
        want = {"objective": flip * rep["objective"]}
        if p.get("integral_objective") is not None:
            want["integral_objective"] = flip * exact.to_fraction(
                p["integral_objective"])
        off = sorted(k for k, v in want.items()
                     if k in declared
                     and exact.to_fraction(declared[k]) != v)
        checks.append((t("verify.lp.declared_sense"), not off,
                       t("verify.lp.declared_sense_detail",
                         sense=p.get("sense") or "max",
                         names=", ".join(off) or "-",
                         value=exact.serialize(want["objective"]))))
    # CUTS: each re-derived from the row in this payload that forces every
    # pair it joins. A cut nothing forces is a constraint added to make the
    # bound smaller.
    if p.get("cuts"):
        from . import cuts as _cuts

        bad_cuts = _cuts.check(p, A, b)
        checks.append((t("verify.lp.cuts"), not bad_cuts,
                       t("verify.lp.cuts_detail", n=len(p["cuts"]),
                         bad=", ".join(bad_cuts[:3]) or "-")))
        warnings.append(t("verify.lp.cuts_scope", n=len(p["cuts"])))

    # ROUNDED: the integer optimum's bound, recomputed from the certified
    # dual bound and the objective's integrality -- never read.
    if p.get("rounded") is not None:
        got, off = lp_rounding(p, rep["dual_bound"])
        r = p["rounded"]
        claimed = exact.to_fraction(r.get("bound")) if isinstance(r, dict) else None
        checks.append((t("verify.lp.rounded"), got is not None and claimed == got,
                       t("verify.lp.rounded_detail", bound=r.get("bound") if isinstance(r, dict) else "-",
                         names=", ".join(off[:4]) or "-")))
        pt_val = p.get("integral_objective")
        if got is not None and pt_val is not None \
                and flip * exact.to_fraction(pt_val) == got:
            # The gap the relaxation left is closed by rounding: the warning
            # that the integer optimum is NOT certified would now be false.
            gap = t("verify.lp.ilp_gap", value=exact.serialize(got),
                    bound=exact.serialize(flip * rep["objective"]))
            warnings = [w for w in warnings if w != gap]
            warnings.append(t("verify.lp.rounded_optimal",
                              value=exact.serialize(got)))
    ok = all(k[1] for k in checks)
    # "optimum" only for a certificate that verified: on a rejected one the
    # value is the objective of the vectors as given, and reading it as the
    # optimum is the one thing a rejection must not invite.
    # A rejected certificate gets NO summary of its own: `verify` builds it
    # from the first failed check, the same way for every kind.
    feasible_only = all(v == 0 for v in c)
    if "claim_scope" in p:
        # the scope the certificate CLAIMS is the one its own data gives
        scope_ok = p["claim_scope"] == lp_claim_scope(p)
        checks.append((t("verify.lp.claim_scope"), scope_ok,
                       "{} / {}".format(p["claim_scope"], lp_claim_scope(p))))
        ok = ok and scope_ok
    detail = ("" if not ok
              else t("verify.lp.feasible.detail", rows=len(b))
              if feasible_only
              else t("verify.lp.exact.detail", value=value)
              if not p.get("integer")
              else t("verify.lp.ilp.detail",
                     value=(exact.serialize(
                         flip * exact.to_fraction(p["integral_objective"]))
                         if p.get("integral_objective") is not None else "-"),
                     bound=value))
    return VerifyReport(
        ok, "lp_dual", True, checks=checks,
        warnings=warnings, detail=detail,
    )


def _row_violation(A, b, x, names) -> str:
    """The row a primal breaks most, NAMED as the user wrote it: a `>=` row
    is stored negated as `name_geq`, an equality as `name_le` / `name_ge`,
    and a rejection that said only "A x <= b" sent users counting rows by
    hand -- the request repeated most in one report."""
    from . import exact

    worst = None
    for i, row in enumerate(A):
        load = sum((a * v for a, v in zip(row, x)), exact.to_fraction(0))
        excess = load - b[i]
        if excess > 0 and (worst is None or excess > worst[0]):
            worst = (excess, i, load)
    if worst is None:
        return ""
    excess, i, load = worst
    name = (names or [])[i] if i < len(names or []) else "row {}".format(i)
    if name.endswith("_geq"):
        return t("verify.lp.row_violation_geq", name=name[:-4],
                 load=exact.serialize(-load), bound=exact.serialize(-b[i]),
                 excess=exact.serialize(excess))
    for suf, rel in (("_le", "="), ("_ge", "=")):
        if name.endswith(suf):
            return t("verify.lp.row_violation_eq", name=name[:-len(suf)],
                     load=exact.serialize(load if suf == "_le" else -load),
                     bound=exact.serialize(b[i] if suf == "_le" else -b[i]))
    return t("verify.lp.row_violation", name=name, load=exact.serialize(load),
             bound=exact.serialize(b[i]), excess=exact.serialize(excess))


def _column_violation(A, c, y, var_names) -> str:
    """The variable whose dual constraint `(A^T y)_j >= c_j` fails most."""
    from . import exact

    worst = None
    for j in range(len(c)):
        got = sum((A[i][j] * y[i] for i in range(len(A))), exact.to_fraction(0))
        short = c[j] - got
        if short > 0 and (worst is None or short > worst[0]):
            worst = (short, j, got)
    if worst is None:
        return ""
    short, j, got = worst
    name = (var_names or [])[j] if j < len(var_names or []) else "column {}".format(j)
    return t("verify.lp.column_violation", name=name, got=exact.serialize(got),
             need=exact.serialize(c[j]), short=exact.serialize(short))


def _check_packing_map(p, A):
    """The declared map against THIS matrix: each resource row's support is
    exactly the items whose clique holds its edge, with coefficient 1, and
    the map itself is a faithful translation of the graph. Returns
    `(checks, warnings)`; both empty when no map is declared."""
    from . import exact
    from .packing import check_map

    m = p.get("map")
    if m is None:
        return [], []
    problems = []
    try:
        names = list(p.get("names") or [])
        cols = list(p.get("var_names") or [])
        loads = {ld.get("name") for ld in p.get("loads") or []}
        edges = m["edges"]
        outside_i = set(m.get("not_cliques") or [])
        outside_r = set(m.get("not_edges") or [])
        item_resources = {v: [] for v in cols if v not in outside_i}
        index = {v: j for j, v in enumerate(cols)}
        for i, r in enumerate(names):
            if r in loads:
                continue
            # A variable's own bound -- `bound_<v>_hi`, what makes a discrete
            # item binary -- is no row of the translation. Accepted by what
            # it IS, a single +-1 on that column, never by its name alone.
            bound = next((v for v in cols if r in ("bound_{}_hi".format(v),
                                                   "bound_{}_lo".format(v))),
                         None)
            if bound is not None:
                support = [j for j in range(len(cols))
                           if exact.to_fraction(A[i][j]) != 0]
                if support == [index[bound]] and \
                        abs(exact.to_fraction(A[i][index[bound]])) == 1:
                    continue
            if r in outside_r and r not in edges:
                continue                  # declared outside the graph
            if r not in edges:
                problems.append(t("packing.map.row_unmapped", row=r))
                continue
            for j, v in enumerate(cols):
                if v in outside_i:
                    continue              # declared no clique
                a = exact.to_fraction(A[i][j])
                if a == 1:
                    item_resources[v].append(r)
                elif a != 0:
                    problems.append(t("packing.map.coefficient", row=r,
                                      item=v, value=exact.serialize(a)))
        problems += check_map(m["graph"], m["cliques"], edges, item_resources)
        detail = "; ".join(problems[:3]) or t(
            "verify.lp.map_detail", items=len(m["cliques"]),
            rows=len(edges), edges=len(m["graph"]))
    except (KeyError, TypeError, ValueError, IndexError, AttributeError):
        problems.append(t("packing.map.malformed"))
        detail = problems[-1]
    warnings = [t("verify.lp.map_scope")]
    if m.get("not_cliques") or m.get("not_edges"):
        warnings.append(_note("partial", "verify.lp.map_outside",
                          items=len(m.get("not_cliques") or []),
                          rows=len(m.get("not_edges") or [])))
    return ([(t("verify.lp.map"), not problems, detail)], warnings)


def _check_dual_selection(A, b, c, y, p, sel):
    """The second LP, rebuilt from THIS certificate and compared with the one
    carried: same program, verified, and its optimum is this dual."""
    from . import exact

    ok = False
    try:
        d = exact.parse_all(sel["direction"])
        inner = Certificate.from_dict(sel["certificate"])
        q = inner.payload
        m, n = len(A), len(c)
        v = exact.to_fraction(p["objective"])
        # max d.y  s.t.  -A^T y <= -c  (the `>=` columns),  b.y <= v
        want_A = [[-A[i][j] for i in range(m)] for j in range(n)] + [list(b)]
        want_b = [-cj for cj in c] + [v]
        got_A = [exact.parse_all(r) for r in q["A"]]
        same = (got_A == want_A and exact.parse_all(q["b"]) == want_b
                and exact.parse_all(q["c"]) == d and len(d) == m)
        inner_ok = verify(inner).ok
        chosen = exact.parse_all(q["primal"]) == list(y)
        value = sum((d[i] * y[i] for i in range(m)), exact.to_fraction(0))
        ok = same and inner_ok and chosen and \
            exact.to_fraction(sel["value"]) == value
    except (KeyError, TypeError, ValueError, ZeroDivisionError):
        ok = False
    return (t("verify.lp.dual_selection"), ok,
            t("verify.lp.dual_selection_is", value=str(sel.get("value"))))


def _verify_lp_dual_float(p) -> VerifyReport:
    A, b, c, y = p["A"], p["b"], p["c"], p["dual"]
    tol = 1e-6
    checks = []

    nonneg = all(v >= -tol for v in y)
    checks.append(
        (t("verify.lp.dual_nonneg"), nonneg,
         "min(y)={:.6g}".format(min(y) if y else 0))
    )

    m, ncols = len(A), len(c)
    feas, worst = True, 0.0
    for j in range(ncols):
        s = sum(A[i][j] * y[i] for i in range(m))
        if s < c[j] - tol:
            feas = False
            worst = max(worst, c[j] - s)
    checks.append(
        (t("verify.lp.dual_feasible"), feas, "max violation={:.3g}".format(worst))
    )

    bound = sum(b[i] * y[i] for i in range(m))
    tight = abs(bound - p["objective"]) <= 1e-4 * max(1.0, abs(p["objective"]))
    checks.append(
        (t("verify.lp.bound"), tight,
         "b.y={:.6g} vs obj={:.6g}".format(bound, p["objective"]))
    )

    # The declared-sense number, checked here too. A float certificate is
    # loose, not unchecked, and an unchecked field is a field that can be
    # forged whatever tier it sits in.
    declared = p.get("declared") or {}
    agrees = True
    if "objective" in declared:
        flip = -1 if p.get("sense") == "min" else 1
        want = flip * float(p["objective"])
        got = float(declared["objective"])
        agrees = abs(got - want) <= 1e-4 * max(1.0, abs(want))
        checks.append((t("verify.lp.declared_sense"), agrees,
                       t("verify.lp.declared_sense_detail",
                         sense=p.get("sense") or "max",
                         names="-" if agrees else "objective",
                         value="{:.6g}".format(want))))

    ok = nonneg and feas and tight and agrees
    return VerifyReport(
        ok, "lp_dual", True, checks=checks,
        warnings=[_note("partial", "verify.lp.float.warning")],
        detail=t("verify.lp.float.detail"),
    )


def _verify_cegis(cert, limits) -> VerifyReport:
    import z3

    from .limits import Limits

    lim = limits or Limits()
    p = cert.payload
    checks = []

    decls: dict = {}
    impl_cons = z3.And(*z3.parse_smt2_string(p["smt2"]["impl_constraints"], decls=decls))
    behav = z3.And(*z3.parse_smt2_string(p["smt2"]["behavior"], decls=decls))
    corr = z3.And(*z3.parse_smt2_string(p["smt2"]["correctness"], decls=decls))

    fix = []
    for name, pair in p["implementation"].items():
        sort, val = pair
        fix.append(_const(z3, name, sort) == _value(z3, sort, val))

    s = z3.Solver()
    lim.apply_to(s)
    s.add(impl_cons, *fix)
    r1 = s.check()
    ok1 = r1 == z3.sat
    checks.append((t("verify.cegis.impl_ok"), ok1, str(r1)))
    open_ = [(t("verify.cegis.impl_ok"), s.reason_unknown())] if r1 == z3.unknown else []

    # No input that NO helper saves: the helpers recorded are quantified
    # universally inside the negation, as the contract reads. A certificate
    # without them is checked the old way -- for every helper value, which is
    # the stronger statement and still a proof of the weaker one.
    helpers = [_const(z3, n, srt) for n, srt in (p.get("helpers") or [])]
    warn = []
    ok2, r2 = False, None
    wits = p.get("helper_witnesses")
    if wits and helpers:
        # THE STRATEGY FIRST: every input saved by one of the recorded helper
        # values. A witness must assign exactly the declared helpers, in their
        # sorts -- one that fixed an INPUT instead would turn the correctness
        # into something else, and could close the query for a wrong reason.
        decl = {n: srt for n, srt in p["helpers"]}
        shaped = isinstance(wits, list) and all(
            isinstance(w, dict) and set(w) == set(decl)
            and all(isinstance(v, (list, tuple)) and len(v) == 2 and v[0] == decl[n]
                    for n, v in w.items())
            for w in wits)
        checks.append((t("verify.cegis.witness_shape"), shaped,
                       "{} witness(es)".format(len(wits) if isinstance(wits, list) else 0)))
        if shaped:
            s = z3.Solver()
            lim.apply_to(s)
            s.add(behav, *fix)
            for w in wits:
                subs = [(_const(z3, n, v[0]), _value(z3, v[0], v[1])) for n, v in w.items()]
                s.add(z3.Not(z3.substitute(corr, *subs)))
            r2 = s.check()
            ok2 = r2 == z3.unsat
            if ok2:
                checks.append((t("verify.cegis.no_ce_witnesses", n=len(wits)), True, str(r2)))
            else:
                warn.append(t("verify.cegis.witnesses_open", got=str(r2)))
        else:
            return VerifyReport(False, "cegis", False, checks=checks,
                                detail=t("verify.cegis.witness_shape"))
    if not ok2:
        s = z3.Solver()
        lim.apply_to(s)
        s.add(behav, (z3.ForAll(helpers, z3.Not(corr)) if helpers else z3.Not(corr)),
              *fix)
        r2 = s.check()
        ok2 = r2 == z3.unsat
        checks.append((t("verify.cegis.no_ce"), ok2, str(r2)))
        if r2 == z3.unknown:
            open_.append((t("verify.cegis.no_ce"), s.reason_unknown()))
    # A CANDIDATE WITH NO INPUTS meets every contract. Not a failure -- the
    # statement is true -- but said, whatever the payload claims.
    s = z3.Solver()
    lim.apply_to(s)
    s.add(behav, *fix)
    if s.check() == z3.unsat:
        warn.append(t("verify.cegis.vacuous"))

    dom = p.get("domain_check")
    dom_notes = [t("verify.cegis.domain", verifier=dom.get("verifier", "?"),
                   version=dom.get("version") or "-",
                   input=str(dom.get("input_sha256", ""))[:12],
                   result=str(dom.get("result_sha256", ""))[:12])] \
        if isinstance(dom, dict) else []
    rep = VerifyReport(
        ok1 and ok2, "cegis", False, checks=checks,
        warnings=_synth_scope_notes(p, found=True) + dom_notes + warn,
        detail=t("verify.cegis.detail", iterations=p["iterations"],
                 ces=len(p["counterexamples"])),
    )
    for name, why in open_:
        rep.undecide(name, reason=why)
    return rep


def _synth_scope_notes(p, found) -> list:
    """What a synthesis was ABOUT, when the spec said: the model it searched,
    what it over-approximates, and whether its counterexamples are real."""
    sc = p.get("scope") or {}
    out = []
    if sc.get("model"):
        out.append(t("verify.synth.model", model=sc["model"]))
    if sc.get("relaxed"):
        out.append(t("verify.synth.relaxed", names=", ".join(sc["relaxed"])))
    if sc.get("counterexamples") == "relaxation":
        out.append(t("verify.synth.ce_relaxation_none" if not found
                     else "verify.synth.ce_relaxation"))
    return out


def _verify_synth_optimum(cert, limits) -> VerifyReport:
    """Both halves verified, and tied: the found candidate has the stated
    value under the base constraints; the refuted search is the same
    contract with the base constraints and the bound `objective < value`
    (`>` for a maximum) -- equivalences asked of a solver."""
    import z3

    from .limits import Limits

    lim = limits or Limits()
    p = cert.payload
    checks = []
    found = Certificate.from_dict(p["found"])
    below = Certificate.from_dict(p["below"])
    rf, rb = verify(found, lim), verify(below, lim)
    checks.append((t("verify.synth_opt.found"), found.kind == "cegis" and rf.ok,
                   rf.detail))
    checks.append((t("verify.synth_opt.below"), below.kind == "cegis_none" and rb.ok,
                   rb.detail))
    decls: dict = {}
    open_ = []          # [(check, reason)]: what a solver could not decide
    for sub, name in ((rf, t("verify.synth_opt.found")), (rb, t("verify.synth_opt.below"))):
        if not sub.ok and sub.verification == "inconclusive":
            open_.append((name, sub.reason))

    def parse(s):
        return z3.And(*z3.parse_smt2_string(s, decls=decls))

    unknown = []

    def equivalent(a, b):
        s = z3.Solver()
        lim.apply_to(s)
        s.add(z3.Xor(a, b))
        r = s.check()
        if r == z3.unknown:
            unknown.append(s.reason_unknown())
        return r == z3.unsat

    try:
        fs, bs = found.payload["smt2"], below.payload["smt2"]
        same = (equivalent(parse(fs["behavior"]), parse(bs["behavior"]))
                and equivalent(parse(fs["correctness"]), parse(bs["correctness"])))
        checks.append((t("verify.synth_opt.same_contract"), same, ""))
        if unknown:
            open_.append((t("verify.synth_opt.same_contract"), unknown.pop()))
        base = parse(p["base_smt2"])
        eq = list(z3.parse_smt2_string(p["value_smt2"], decls=decls))[0]
        obj, val = eq.arg(0), eq.arg(1)
        # the value is printed as `(- 1)`, a negation, not the numeral -1
        ok_val = (z3.is_eq(eq) and z3.simplify(val).eq(z3.IntVal(p["value"]))
                  and p.get("sense") in ("min", "max"))
        fix = [_const(z3, n, s) == _value(z3, s, v)
               for n, (s, v) in found.payload["implementation"].items()]
        s = z3.Solver()
        lim.apply_to(s)
        s.add(*fix)
        s.add(z3.Not(z3.And(base, eq)))
        ra = s.check() if ok_val else None
        attains = ok_val and ra == z3.unsat
        checks.append((t("verify.synth_opt.attains"), attains, str(p["value"])))
        if ra == z3.unknown:
            open_.append((t("verify.synth_opt.attains"), s.reason_unknown()))
        bound = obj < val if p["sense"] == "min" else obj > val
        tied = equivalent(parse(bs["impl_constraints"]), z3.And(base, bound))
        checks.append((t("verify.synth_opt.bound"), tied,
                       "{} {} {}".format(obj, "<" if p["sense"] == "min" else ">", val)))
        if unknown:
            open_.append((t("verify.synth_opt.bound"), unknown.pop()))
    except (KeyError, IndexError, TypeError, z3.Z3Exception) as e:
        checks.append((t("verify.synth_opt.bound"), False, str(e)[:120]))
    rep = VerifyReport(all(c[1] for c in checks), "synth_optimum", False,
                       checks=checks, warnings=list(rf.warnings),
                       detail=t("verify.synth_opt.detail", sense=p.get("sense"),
                                value=p.get("value")))
    for name, why in open_:
        rep.undecide(name, reason=why)
    return rep


def _verify_cegis_none(cert, limits) -> VerifyReport:
    import z3

    from . import z3util
    from .limits import Limits

    lim = limits or Limits()
    p = cert.payload
    decls: dict = {}
    impl_cons = z3.And(*z3.parse_smt2_string(p["smt2"]["impl_constraints"], decls=decls))
    behav = z3.And(*z3.parse_smt2_string(p["smt2"]["behavior"], decls=decls))
    corr = z3.And(*z3.parse_smt2_string(p["smt2"]["correctness"], decls=decls))

    impl = {n: s for n, s in p["implementation_vars"]}
    inputs = {n: s for n, s in p["inputs"]}
    helpers = {n: s for n, s in p["helpers"]}
    checks = []

    # THE ROLES ARE DISJOINT, AND COVER THE FORMULAS. A "counterexample"
    # that assigns an implementation variable fixes the candidate instead of
    # testing it, and every candidate would be refuted by construction.
    names = [n for n, _s in p["implementation_vars"]] + \
        [n for n, _s in p["inputs"]] + [n for n, _s in p["helpers"]]
    disjoint = len(names) == len(set(names)) and bool(impl)
    free = {str(c) for c in z3util.free_consts(impl_cons, behav, corr)}
    covered = free <= set(names)
    checks.append((t("verify.cegis_none.roles"), disjoint and covered,
                   ", ".join(sorted(free - set(names))[:5])))

    ok_ces = True
    formulas = [impl_cons]
    for i, ce in enumerate(p["counterexamples"]):
        if not isinstance(ce, dict) or not set(ce) <= set(inputs) or \
                any(ce[n][0] != inputs[n] for n in ce):
            ok_ces = False
            continue
        subs = [(_const(z3, n, s), _value(z3, s, v)) for n, (s, v) in ce.items()]
        subs += [(_const(z3, h, s), z3.Const("{}__ce{}".format(h, i),
                                             _const(z3, h, s).sort()))
                 for h, s in helpers.items()]
        formulas.append(z3.substitute(z3.Implies(behav, corr), *subs)
                        if subs else z3.Implies(behav, corr))
    checks.append((t("verify.cegis_none.inputs"), ok_ces, ""))

    # CANDIDATES THE DOMAIN VERIFIER REJECTED: excluded from the refutation,
    # each by its values -- the program is not re-run here, so the
    # conclusion rests on its answers, and the report says so (relative).
    blocks, dom_notes = [], []
    rejected = p.get("domain_rejected") or []
    ok_rej = isinstance(rejected, list)
    for rj in rejected if ok_rej else []:
        imp = rj.get("implementation") if isinstance(rj, dict) else None
        if not isinstance(imp, dict) or not imp or set(imp) - set(impl) or \
                any(imp[n][0] != impl[n] for n in imp):
            ok_rej = False
            continue
        eqs = [_const(z3, n, s_) == _value(z3, s_, v) for n, (s_, v) in imp.items()]
        blocks.append(z3.Not(z3.And(*eqs)) if len(eqs) > 1 else z3.Not(eqs[0]))
    if rejected:
        checks.append((t("verify.cegis_none.domain_shape"), ok_rej,
                       str(len(rejected))))
        first = rejected[0] if isinstance(rejected[0], dict) else {}
        dom_notes.append(_note("assumed", "verify.cegis_none.domain",
                               n=len(rejected), verifier=first.get("verifier", "?"),
                               version=first.get("version") or "-"))

    s = z3.Solver()
    lim.apply_to(s)
    s.add(*formulas, *blocks)
    r = s.check()
    unsat = r == z3.unsat
    checks.append((t("verify.cegis_none.unsat"), unsat, str(r)))

    # THE DECISIVE SUBSET, when the certificate names one: it alone leaves no
    # candidate, and dropping any one of it leaves one -- minimal, checked.
    dec = p.get("decisive")
    ok_dec = True
    if dec is not None:
        ok_dec = (isinstance(dec, list) and all(isinstance(i, int) and
                  0 <= i < len(formulas) - 1 for i in dec)
                  and len(set(dec)) == len(dec))
        dec_unknown = []
        if ok_dec:
            def _unsat(keep):
                s2 = z3.Solver()
                lim.apply_to(s2)
                s2.add(formulas[0], *[formulas[1 + i] for i in keep])
                got = s2.check()
                if got == z3.unknown:
                    dec_unknown.append(s2.reason_unknown())
                return got
            ok_dec = _unsat(dec) == z3.unsat and all(
                _unsat([j for j in dec if j != i]) == z3.sat for i in dec)
        checks.append((t("verify.cegis_none.decisive"), ok_dec,
                       str(len(dec) if isinstance(dec, list) else dec)))
    rep = VerifyReport(
        disjoint and covered and ok_ces and unsat and ok_dec and ok_rej,
        "cegis_none", False,
        checks=checks, warnings=_synth_scope_notes(p, found=False) + dom_notes,
        detail=t("verify.cegis_none.detail", ces=len(p["counterexamples"]),
                 vars=", ".join(impl)))
    if r == z3.unknown:
        rep.undecide(t("verify.cegis_none.unsat"), s)
    if dec is not None and dec_unknown and not ok_dec:
        rep.undecide(t("verify.cegis_none.decisive"), reason=dec_unknown[0])
    return rep


def _verify_sat_optimum(cert, limits) -> VerifyReport:
    """The chosen parts by counting; the bound by re-encoding it and checking
    the proof by unit propagation. No solver."""
    from . import drup, satopt
    from .limits import Limits

    lim = limits or Limits()
    p = cert.payload
    problem = p.get("problem")
    universe, cands = p["universe"], p["candidates"]
    k, chosen, bound = p.get("optimum"), list(p.get("chosen") or []), p.get("bound")
    known = problem in satopt.PROBLEMS and p.get("encoding") == satopt.ENCODING
    attained = known and satopt.valid(problem, universe, cands, chosen) \
        and len(chosen) == k
    expected_bound = (k + 1) if problem == "packing" else (k - 1)
    checks = [(t("verify.satopt.attained"), attained, str(k))]
    if problem != "packing" and k == 0:
        # A minimum of zero: nothing is below it, and nothing to refute.
        refuted = bound == -1
        checks.append((t("verify.satopt.bound"), refuted, "-"))
    else:
        rep = None
        if known and bound == expected_bound:
            cnf = satopt.bound_cnf(problem, universe, cands, bound)
            rep = drup.check(cnf.clauses, p.get("proof") or [],
                             timeout_s=max(1.0, lim.timeout_ms / 1000))
        refuted = bool(rep and rep.ok and rep.derived_empty)
        checks.append((t("verify.satopt.bound"), refuted,
                       "{} {}".format(">=" if problem == "packing" else "<=", bound)))
    out = VerifyReport(
        all(c[1] for c in checks), "sat_optimum", True, checks=checks,
        detail=t("verify.satopt.detail", problem=problem, k=k,
                 n=len(universe), c=len(cands)))
    return out


def _verify_propositional_refutation(cert, limits) -> VerifyReport:
    import z3

    from . import boolenc, drup
    from .limits import Limits

    lim = limits or Limits()
    p = cert.payload
    fs = list(z3.parse_smt2_string(p["core_smt2"]))
    names = list(p.get("names") or [])
    pairs = list(p.get("core") or [])
    named = (len(names) == len(fs) and len(set(names)) == len(names)
             and len(pairs) == len(fs)
             and [n for n, _s in pairs] == names)
    if named:
        try:
            named = all(len(g) == 1 and g[0].eq(f) for (_n, s1), f in zip(pairs, fs)
                        for g in [list(z3.parse_smt2_string(s1))])
        except z3.Z3Exception:
            named = False
    known = p.get("encoding") == boolenc.ENCODING
    try:
        cnf = boolenc.encode(fs)
        encoded, why = True, ""
    except boolenc.NotPropositional as e:
        cnf, encoded, why = None, False, str(e)
    same = encoded and cnf.nvars == p.get("nvars") and len(cnf.clauses) == p.get("nclauses")
    rep = drup.check(cnf.clauses, p.get("proof") or [],
                     timeout_s=max(1.0, lim.timeout_ms / 1000)) if encoded else None
    checks = [
        (t("verify.core.named"), named, str(len(names))),
        (t("verify.propref.encoding"), known and encoded and same,
         why or "{} vars, {} clauses".format(p.get("nvars"), p.get("nclauses"))),
        (t("verify.drat.steps"), bool(rep and rep.ok),
         (rep.detail if rep else "")[:160]),
        (t("verify.drat.empty"), bool(rep and rep.derived_empty), ""),
    ]
    out = VerifyReport(
        all(c[1] for c in checks), "propositional_refutation", True,
        checks=checks, warnings=_core_warnings(cert),
        detail=t("verify.propref.detail", n=len(names),
                 names=", ".join(n for n in names if n != "__goal__")[:200]))
    out.timed_out = bool(rep is not None and getattr(rep, "timed_out", False))
    return out


def _verify_recurrence_table(cert, limits) -> VerifyReport:
    """Every entry of the table against the recurrence; the minimum and the
    chosen parts read off it. No search, no solver."""
    from . import recurrence as R

    p = cert.payload
    universe = p["universe"]
    n = len(universe)
    _index, masks = R.masks_of(universe, p["candidates"])
    table = {}
    dup = False
    for h, v, j in p["table"]:
        M = int(h, 16)
        dup = dup or M in table
        table[M] = (v, j)
    full = (1 << n) - 1
    if p.get("problem") == "packing":
        problems = R.check_packing(n, masks, table)
        value = table.get(full, (None,))[0]
        chosen = R.reconstruct_packing(table, masks, n) if not problems else None
        seen, disjoint = 0, True
        for j in chosen or []:
            disjoint = disjoint and not (seen & masks[j])
            seen |= masks[j]
        checks = [
            (t("verify.recurrence.entries"), not problems and not dup,
             ", ".join(sorted({k for k, _M in problems}))[:160]
             or t("verify.recurrence.n", n=len(table))),
            (t("verify.recurrence.maximum"), value == p.get("maximum")
             and "minimum" not in p, str(p.get("maximum"))),
            (t("verify.recurrence.chosen"),
             chosen == p.get("chosen") and disjoint and len(chosen or []) == value,
             str(len(p.get("chosen") or []))),
        ]
        return VerifyReport(all(c[1] for c in checks), "recurrence_table", True,
                            checks=checks,
                            detail=t("verify.recurrence.packing", k=value, n=n,
                                     c=len(masks)))
    problems = R.check(n, masks, bool(p.get("exact", True)), table)
    value = table.get(full, (None,))[0]
    chosen = R.reconstruct(table, masks, n) if not problems else None
    union = 0
    for j in chosen or []:
        union |= masks[j]
    checks = [
        (t("verify.recurrence.entries"), not problems and not dup,
         ", ".join(sorted({k for k, _M in problems}))[:160]
         or t("verify.recurrence.n", n=len(table))),
        (t("verify.recurrence.minimum"), value == p.get("minimum"),
         str(p.get("minimum"))),
        (t("verify.recurrence.chosen"),
         (value is None and not p.get("chosen")) or
         (chosen == p.get("chosen") and union == full and len(chosen) == value),
         str(len(p.get("chosen") or []))),
    ]
    ok = all(c[1] for c in checks)
    return VerifyReport(
        ok, "recurrence_table", True, checks=checks,
        detail=(t("verify.recurrence.detail", k=value, n=n, c=len(masks))
                if value is not None else
                t("verify.recurrence.none", n=n, c=len(masks))))


def _verify_cover_refusal(cert, limits) -> VerifyReport:
    """Count again: the parts must fail to cover, by the elements named."""
    from .cover import NotACover, check

    p = cert.payload
    try:
        out = check(p["universe"], p["parts"], exact=bool(p["exact"]))
    except NotACover as e:
        return VerifyReport(False, "cover_refusal", True, checks=[
            (t("verify.cover_refusal.refused"), False, str(e))])
    same = _cover_problems(out, p["parts"], p["exact"]) == p["problems"]
    n = {k: len(out[k]) for k in ("foreign", "missed")}
    n["doubled"] = len(out["doubled"]) if p["exact"] else 0
    checks = [(t("verify.cover_refusal.refused"), not out["ok"], ""),
              (t("verify.cover_refusal.elements"), same,
               t("verify.cover_refusal.counts", **n))]
    return VerifyReport(not out["ok"] and same, "cover_refusal", True,
                        checks=checks, method_key="verify.cover.method",
                        detail=t("verify.cover_refusal.counts", **n))


def _verify_weighted_assignment(cert, limits) -> VerifyReport:
    """The placements are legal, every allowed pair is within its potentials,
    and the weight equals the bound they give."""
    from fractions import Fraction

    from . import assignment

    p = cert.payload
    got = assignment.check_weighted(p)
    value, bound = got["value"], got["bound"]
    try:
        declared = Fraction(p["value"])
        target = None if p.get("target") is None else Fraction(p["target"])
    except (KeyError, TypeError, ValueError, ZeroDivisionError):
        declared = target = None
    checks = [
        (t("verify.assign.legal"), not got["legal"],
         "; ".join(got["legal"][:3]) or t("verify.assign.placed",
                                          n=len(p["assignment"]))),
        (t("verify.wassign.dual"), bound is not None and not got["dual"],
         "; ".join(got["dual"][:3]) or "-"),
        (t("verify.wassign.meet"),
         value is not None and value == bound == declared,
         "{} = {}".format(value, bound)),
    ]
    if target is None:
        checks.append((t("verify.assign.target"),
                       p.get("target") is None and p.get("reached") is None, "-"))
    else:
        met = value is not None and (value >= target if p["sense"] == "max"
                                     else value <= target)
        checks.append((t("verify.assign.target"), p.get("reached") is met,
                       "{} / {}".format(value, target)))
    return VerifyReport(all(c[1] for c in checks), "weighted_assignment", True,
                        checks=checks, method_key="verify.wassign.method",
                        detail=t("verify.wassign.detail", value=value))


def _verify_repair_refusal(cert, limits) -> VerifyReport:
    """Re-run the repair check; the refusal must be the one claimed -- same
    step, same problems -- not merely SOME refusal."""
    import json as _json

    from .cover import check_repairs, repair_text

    p = cert.payload
    universe = [tuple(u) if isinstance(u, list) else u for u in p["universe"]]

    def back(x):
        # JSON lists back to the tuples `check_repair` keys resources by
        if isinstance(x, dict):
            return {k: back(v) for k, v in x.items()}
        if isinstance(x, list):
            return [tuple(e) if isinstance(e, list) else back(e) for e in x]
        return x

    repair = back(p["repair"]) if isinstance(p["repair"], dict) \
        else [back(s) for s in p["repair"]]
    rep = check_repairs(repair, universe, cliques=bool(p.get("cliques")),
                        each_max=p.get("max_size_each_step"))
    got = _json.loads(_json.dumps([[k, v] for k, v in rep["problems"]], default=list))
    refused = not rep["ok"]
    same_step = rep.get("step") == p.get("step")
    canon = lambda xs: sorted(_json.dumps(x, sort_keys=True) for x in xs)  # noqa: E731
    same = canon(got) == canon(p.get("problems") or [])
    checks = [
        (t("verify.repair_refusal.refused"), refused, ""),
        (t("verify.repair_refusal.step"), same_step,
         str((p.get("step") or 0) + 1) if p.get("step") is not None else "-"),
        (t("verify.repair_refusal.problems"), refused and same,
         repair_text(rep["problems"])[:200]),
    ]
    return VerifyReport(
        refused and same_step and same, "repair_refusal", True, checks=checks,
        detail=t("verify.repair_refusal.detail", why=repair_text(rep["problems"])))


def _verify_cnf_model(cert, limits) -> VerifyReport:
    from .cnf import CNF

    p = cert.payload
    try:
        cnf = CNF.from_dimacs(p["dimacs"])
    except ValueError as e:
        return VerifyReport(False, "cnf_model", True, checks=[(
            t("verify.cnf.readable"), False, str(e))])
    true = set(p["true_vars"])

    def lit_true(l):
        return (abs(l) in true) == (l > 0)

    # An EMPTY clause is never satisfied (`any` of nothing is False), which
    # is right -- once the reader keeps it, which it did not before 0.25.1.
    bad = [c for c in cnf.clauses if not any(lit_true(l) for l in c)]
    checks = [(t("verify.cnf.header"), cnf.matches_header(),
               t("verify.cnf.header_detail",
                 declared=getattr(cnf, "declared", None),
                 read=getattr(cnf, "read", len(cnf.clauses))))]
    checks.append((t("verify.cnf.satisfies", n=len(cnf.clauses)), not bad,
                   t("verify.cnf.unsatisfied", n=len(bad))))
    ok = all(c[1] for c in checks)
    return VerifyReport(
        ok, "cnf_model", True, checks=checks,
        detail="" if ok else (t("verify.cnf.first_failure", clause=bad[0])
                              if bad else checks[0][2]),
    )


def _verify_drat(cert, limits) -> VerifyReport:
    from . import drup
    from .cnf import CNF
    from .limits import Limits

    lim = limits or Limits()
    p = cert.payload
    try:
        cnf = CNF.from_dimacs(p["dimacs"])
    except ValueError as e:
        return VerifyReport(False, "drat", True, checks=[(
            t("verify.cnf.readable"), False, str(e))])
    checks = [(
        t("verify.drat.formula", n=p["nclauses"]),
        len(cnf.clauses) == p["nclauses"] and cnf.matches_header(),
        "read {}".format(len(cnf.clauses)),
    )]
    rep = drup.check(cnf.clauses, p["proof"],
                     timeout_s=max(1.0, lim.timeout_ms / 1000))
    checks.append(_sub_check(t("verify.drat.steps"), rep, rep.detail))
    checks.append((t("verify.drat.empty"), rep.derived_empty, ""))
    if drup.drat_trim_available():
        ext = drup.check_with_drat_trim(
            p["dimacs"], p["proof"], timeout_s=max(1.0, lim.timeout_ms / 1000))
        checks.append((t("verify.drat.external"), ext.ok, ext.detail))

    ok = all(c[1] for c in checks)
    # Only the clock stopped it when the formula read and a checker ran out
    # of time rather than refusing a step.
    ext_stopped = drup.drat_trim_available() and getattr(ext, "timed_out", False)
    stopped = (not ok and checks[0][1] and (rep.timed_out or ext_stopped)
               and (rep.ok or rep.timed_out))
    notes = []
    if ok and not rep.steps:
        # Correct, and worth saying: nothing in the proof was needed, because
        # unit propagation on the formula alone reaches the contradiction.
        notes.append(t("verify.drat.by_units"))
    return VerifyReport(
        ok, "drat", True, checks=checks, timed_out=stopped, warnings=notes,
        detail=t("verify.drat.detail", steps=rep.steps, rup=rep.rup_steps,
                 rat=rep.rat_steps, **{"del": rep.deletions},
                 ms=rep.elapsed_ms),
    )


def _verify_shrink_graph(cert, limits) -> VerifyReport:
    from pathlib import Path

    from .engines.shrink import _reductions
    from .graphs import Graph, compile_filters
    from .spec import load_spec

    p = cert.payload
    checks = []

    src = Path(p["spec_path"] or "")
    if not p["spec_path"] or not src.is_file():
        return VerifyReport(False, "shrink_graph", True,
                            detail=t("verify.shrink.spec_missing",
                                     path=p["spec_path"] or "-"))
    got = hashlib.sha256(src.read_bytes()).hexdigest()
    checks.append((t("verify.shrink.spec_same"), got == p["spec_sha256"], got[:16]))

    spec = load_spec(src)
    fns = compile_filters(p["filters"])
    minimal = Graph.from_graph6(p["minimal"])

    def is_ce(g):
        if g.n == 0:
            return False
        if any(not f(g) for _, f in fns):
            return False
        try:
            return not spec.predicate(g)
        except Exception:  # noqa: BLE001
            return False

    checks.append((t("verify.shrink.still_ce"), is_ce(minimal),
                   "n={} m={}".format(minimal.n, minimal.m)))
    # The START is tied too: a counterexample itself, no smaller than what it
    # shrank to, and both written exactly -- `from_graph6` reads the characters
    # it needs and ignores the rest.
    original = Graph.from_graph6(p["original"])
    checks.append((t("verify.shrink.from_original"),
                   is_ce(original) and minimal.n <= original.n
                   and minimal.m <= original.m
                   and original.to_graph6() == p["original"]
                   and minimal.to_graph6() == p["minimal"],
                   "{} -> {}".format(p["original"], p["minimal"])))

    recomputed = list(_reductions(minimal))
    checks.append((t("verify.shrink.complete"),
                   len(recomputed) == len(p["blocked"]),
                   t("verify.shrink.computed", computed=len(recomputed),
                     declared=len(p["blocked"]))))
    survivors = [op for op, cand in recomputed if is_ce(cand)]
    checks.append((t("verify.shrink.none_survive"), not survivors,
                   t("verify.shrink.survivors", names=survivors[:5])))

    ok = all(c[1] for c in checks)
    return VerifyReport(ok, "shrink_graph", True, checks=checks,
                        detail=t("verify.shrink.detail"))


def _verify_mus(cert, limits) -> VerifyReport:
    from . import drup

    p = cert.payload
    checks = []

    orig = {tuple(sorted(c)) for c in p["original"]}
    subset = all(tuple(sorted(c)) in orig for c in p["mus"])
    checks.append((t("verify.mus.subset"), subset,
                   t("verify.mus.subset.detail", mus=len(p["mus"]),
                     total=len(p["original"]))))

    rep = drup.check([list(c) for c in p["mus"]], p["proof"],
                     timeout_s=60.0)
    checks.append((t("verify.mus.proof"), rep.ok and rep.derived_empty,
                   rep.detail))

    # minimalidad: un modelo por clausula, que satisface el MUS sin ella.
    # ONE INDEX PER CLAUSE, each pointing at that clause of the original, and
    # a witness for every one. The loop below walks `mus_indices`, so an empty
    # list checked nothing and a redundant clause passed as minimal.
    bad = []
    idx_by_pos = list(p["mus_indices"])
    witnesses = p.get("witnesses") or {}
    original = p["original"]
    shaped = (len(idx_by_pos) == len(p["mus"])
              and len(set(idx_by_pos)) == len(idx_by_pos)
              and all(isinstance(gi, int) and not isinstance(gi, bool)
                      and 0 <= gi < len(original)
                      and sorted(original[gi]) == sorted(p["mus"][pos])
                      and str(gi) in witnesses
                      for pos, gi in enumerate(idx_by_pos)))
    checks.append((t("verify.mus.indexed"), shaped,
                   t("verify.mus.indexed_detail", n=len(idx_by_pos),
                     mus=len(p["mus"]))))
    for pos, gi in enumerate(idx_by_pos):
        w = set(witnesses.get(str(gi), []))
        rest = [c for k, c in enumerate(p["mus"]) if k != pos]
        for c in rest:
            if not any((abs(l) in w) == (l > 0) for l in c):
                bad.append(gi)
                break
    checks.append((t("verify.mus.minimal"), not bad,
                   t("verify.mus.no_witness", n=len(bad))))

    ok = all(c[1] for c in checks)
    return VerifyReport(ok, "mus", True, checks=checks,
                        detail=t("verify.mus.detail"))


def _verify_bisect(cert, limits) -> VerifyReport:
    p = cert.payload
    checks, free = [], True

    for side, label in (("good_cert", t("verify.bisect.good", t=p["good_t"])),
                        ("bad_cert", t("verify.bisect.bad", t=p["bad_t"]))):
        sub = p.get(side)
        if sub is None:
            checks.append((label, False, t("verify.bisect.no_cert")))
            continue
        rep = verify(Certificate.from_dict(sub), limits)
        free = free and rep.solver_free
        checks.append(_sub_check(label + " ({})".format(sub["kind"]), rep, rep.detail))

    # POLARITY AND INSTANCE. Each end verified on its own proved nothing
    # about the threshold: the same proof of a tautology at both ends passed.
    # The good end must be a PROOF and the bad end a COUNTEREXAMPLE, and each
    # must be about the query its probe asked at its own t.
    holds_kinds, fails_kinds = ("unsat_core", "farkas", "drat"), ("model",
                                                                 "cnf_model")
    good, bad = p.get("good_cert") or {}, p.get("bad_cert") or {}
    checks.append((t("verify.bisect.polarity"),
                   good.get("kind") in holds_kinds
                   and bad.get("kind") in fails_kinds,
                   "{} / {}".format(good.get("kind"), bad.get("kind"))))
    warnings = []
    gi, bi = p.get("good_instance"), p.get("bad_instance")
    if gi is None or bi is None:
        warnings.append(_note("partial", "verify.bisect.untied"))
    else:
        checks.append((t("verify.bisect.tied_good", t=p["good_t"]),
                       _bisect_holds(gi, good, limits), gi.get("kind")))
        checks.append((t("verify.bisect.tied_bad", t=p["bad_t"]),
                       _bisect_fails(bi, bad, limits), bi.get("kind")))
        same, why = _bisect_same_family(cert, p, gi, bi)
        if same is None:
            warnings.append(_note("partial", "verify.bisect.family_unchecked", why=why))
        else:
            checks.append((t("verify.bisect.family"), same, why))

    width = abs(p["good_t"] - p["bad_t"])
    tight = width <= p["tol"] + 1e-12
    checks.append((t("verify.bisect.brackets"), tight,
                   t("verify.bisect.width", width=width, tol=p["tol"])))

    up = p["direction"] == "min_true"
    oriented = (p["good_t"] > p["bad_t"]) if up else (p["good_t"] < p["bad_t"])
    checks.append((t("verify.bisect.orientation", direction=p["direction"]),
                   oriented, t("verify.bisect.sides", good=p["good_t"],
                              bad=p["bad_t"])))

    ok = all(c[1] for c in checks)
    return VerifyReport(ok, "bisect", free, checks=checks, warnings=warnings,
                        detail=t("verify.bisect.detail"))


def _bisect_holds(inst, sub, limits) -> bool:
    """The good end's proof closes the query asked at the good end."""
    import z3

    try:
        if inst.get("kind") == "cnf":
            return sub.get("kind") == "drat" and \
                sub["payload"]["dimacs"].strip() == inst["dimacs"].strip()
        query = list(z3.parse_smt2_string(inst["query_smt2"]))
        obl = obligations_of(sub)
        return bool(obl) and entails(z3.And(*query) if len(query) > 1
                                     else query[0], obl, limits)
    except (KeyError, TypeError, z3.Z3Exception):
        return False


def _bisect_fails(inst, sub, limits) -> bool:
    """The bad end's counterexample satisfies the query asked at the bad end
    -- checked by the model verifier itself, on THAT query."""
    try:
        if inst.get("kind") == "cnf":
            return sub.get("kind") == "cnf_model" and \
                sub["payload"]["dimacs"].strip() == inst["dimacs"].strip()
        if sub.get("kind") != "model":
            return False
        probe = Certificate(kind="model", solver_free=True, payload={
            "smt2": inst["query_smt2"],
            "assignment": sub["payload"]["assignment"]})
        return _verify_model(probe, limits).ok
    except (KeyError, TypeError):
        return False


def _bisect_same_family(cert, p, gi, bi):
    """Both instances are the family at their t: rebuilt from the spec when
    it is still there, and compared. `(None, why)` when it is not."""
    path, why = _spec_from(cert)
    if path is None:
        return None, t("verify.sweep.replay." + (why or "no_path"))
    try:
        from .engines.bisect import instance
        from .spec import load_spec

        spec = load_spec(path)
        same = (_same_instance(instance(spec.build(p["good_t"])), gi)
                and _same_instance(instance(spec.build(p["bad_t"])), bi))
        return same, str(path.name)
    except Exception as e:  # noqa: BLE001 -- a spec that no longer builds
        return None, "{}: {}".format(type(e).__name__, e)


def _same_instance(a, b) -> bool:
    """The same query, compared as formulas. z3 prints one formula with
    different `let` sharing depending on how its terms were built, so the
    text is no test; parsed, structurally equal terms are the same AST."""
    import z3

    if a.get("kind") != b.get("kind"):
        return False
    if a.get("kind") == "cnf":
        return a["dimacs"].strip() == b["dimacs"].strip()
    if a.get("kind") != "smt":
        return False
    fa = list(z3.parse_smt2_string(a["query_smt2"]))
    fb = list(z3.parse_smt2_string(b["query_smt2"]))
    return len(fa) == len(fb) and all(x.eq(y) for x, y in zip(fa, fb))


def _verify_family(g6, n, filters, want_hash) -> list:
    """Checks shared by graph_set and sweep."""
    from .graphs import FILTERS, Graph, is_isomorphic, wl_signature

    checks = []
    h = hashlib.sha256("\n".join(sorted(g6)).encode()).hexdigest()
    checks.append((t("verify.family.hash"), h == want_hash, h[:16]))

    graphs = [Graph.from_graph6(s) for s in g6]
    bad_n = [g for g in graphs if g.n != n]
    checks.append((t("verify.family.n", n=n), not bad_n,
                   t("verify.family.count", n=len(bad_n))))

    bad_f, unverifiable = [], []
    for name in filters:
        if name.startswith("fn:"):
            # A programmable filter lives in the spec, not in the catalogue:
            # it cannot be re-checked from the certificate alone.
            unverifiable.append(name)
            continue
        f = FILTERS.get(name)
        if f is None:
            bad_f.append("unknown filter: " + name)
            continue
        bad_f += [name + " fails" for g in graphs if not f(g)]
    detail = t("verify.family.failures", n=len(bad_f))
    if unverifiable:
        detail += "; " + t("verify.family.programmable",
                           names=", ".join(unverifiable))
    checks.append((t("verify.family.filters"), not bad_f, detail))

    buckets: dict = {}
    for g in graphs:
        buckets.setdefault(wl_signature(g), []).append(g)
    dup = 0
    for grp in buckets.values():
        for i in range(len(grp)):
            for j in range(i + 1, len(grp)):
                if is_isomorphic(grp[i], grp[j]):
                    dup += 1
    checks.append((t("verify.family.iso"), dup == 0,
                   t("verify.family.duplicates", n=dup)))
    return checks


def _verify_synth_proved(cert, limits) -> VerifyReport:
    p = cert.payload
    checks, free = [], True
    for key, label in (("synth", t("verify.synth.bounded")),
                       ("universal", t("verify.synth.universal"))):
        sub = p.get(key)
        if sub is None:
            checks.append((label, False, t("verify.bisect.no_cert")))
            continue
        rep = verify(Certificate.from_dict(sub), limits)
        free = free and rep.solver_free
        checks.append(_sub_check(label + " ({})".format(sub["kind"]), rep, rep.detail))

    # TIED TO THE CANDIDATE. Each half verified on its own proved nothing
    # about the other: the universal proof could be of any true statement.
    # The candidate is the one the search found, and the universal proof
    # closes the universal statement rebuilt for it from the spec.
    from .engines.cegis import implementation_of

    impl = implementation_of(p.get("synth") or {})
    found = {n: v[1] for n, v in impl.items()}
    checks.append((t("verify.synth.candidate"),
                   bool(found) and p.get("candidate") == found,
                   str(found)))
    warnings = []
    uni = p.get("universal")
    path, why = _spec_from(cert)
    if uni is None:
        pass
    elif path is None:
        warnings.append(_note("partial", "verify.synth.untied",
                              why=t("verify.sweep.replay." + (why or "no_path"))))
    else:
        try:
            import z3

            from .engines.cegis import universal_spec
            from .spec import load_spec

            uspec = universal_spec(load_spec(path), impl)
            neg = z3.And(*([f for _n, f in uspec.assumptions]
                           + [z3.Not(uspec.goal)]))
            obl = obligations_of(uni)
            checks.append((t("verify.synth.tied"),
                           _entailed(t("verify.synth.tied"), neg, obl, limits),
                           path.name))
        except Exception as e:  # noqa: BLE001 -- a spec that no longer builds
            warnings.append(_note("partial", "verify.synth.untied",
                                  why="{}: {}".format(type(e).__name__, e)))
    return VerifyReport(
        all(k[1] for k in checks), "synth_proved", free, checks=checks,
        warnings=warnings,
        detail=t("verify.synth.detail", candidate=p.get("candidate")),
    )


def _verify_farkas(cert, limits) -> VerifyReport:
    """Multiply, add, look. No solver, no search -- this is the good kind."""
    from fractions import Fraction

    from . import exact, linarith

    p = cert.payload
    rows = linarith.parse_rows(p["rows"])
    lams = [Fraction(x) for x in p["multipliers"]]
    checks = []

    checks.append((t("verify.farkas.nonneg"), all(l >= 0 for l in lams),
                   t("verify.farkas.count",
                     n=sum(1 for l in lams if l > 0), total=len(lams))))

    total = linarith.combination(rows, lams)
    leftover = {m: c for m, c in total.items()
                if m != linarith.CONST and c != 0}
    checks.append((t("verify.farkas.cancels"), not leftover,
                   t("verify.farkas.leftover",
                     names=", ".join(" ".join(m) for m in list(leftover)[:3]))))

    tight = p.get("integer_tightened") or {}
    if tight:
        # each tightened row is `scale * original + 1 <= 0`, from an original
        # STRICT row linear over Int variables (the sorts are the claim's)
        sorts = p.get("sorts") or {}
        bad = []
        for i, step in tight.items():
            try:
                k = int(i)
                orig = linarith.parse_rows([{"name": "o", "poly": step["original"],
                                             "rel": "<"}])[0][1]
                ok_step = (0 <= k < len(rows) and rows[k][2] == "<="
                           and linarith.check_tightening(orig, step["scale"], rows[k][1], sorts))
            except (KeyError, TypeError, ValueError, IndexError):
                ok_step = False
            if not ok_step:
                bad.append(str(i))
        checks.append((t("verify.farkas.tightened"), not bad,
                       ", ".join(bad) or t("verify.farkas.tightened_detail", n=len(tight))))
    ok, const, strict = linarith.is_contradiction(rows, lams)
    checks.append((t("verify.farkas.closes"), ok,
                   t("verify.farkas.closing", const=exact.serialize(const),
                     rel="<" if strict else "<=")))
    checks.append((t("verify.farkas.declared"),
                   exact.to_fraction(p["constant"]) == const
                   and bool(p["strict"]) == bool(strict),
                   p["constant"]))

    warnings = []
    if p.get("vacuous"):
        warnings.append(t("verify.farkas.vacuous"))
    if p.get("nonlinear"):
        warnings.append(t("verify.farkas.derived",
                          n=len(rows) - p.get("base_rows", len(rows))))
    return VerifyReport(
        all(c[1] for c in checks), "farkas", True, checks=checks,
        warnings=warnings,
        detail=t("verify.farkas.detail", n=len(rows)),
    )


def _verify_shrink_domain(cert, limits) -> VerifyReport:
    from .spec import Outcome, load_spec

    p = cert.payload
    checks = []

    # `Path("")` is `.`, which exists and is a directory: without the first
    # test this reads a folder and dies with a permission error instead of
    # saying the certificate never recorded where its spec was.
    src = Path(p["spec_path"] or "")
    if not p["spec_path"] or not src.is_file():
        return VerifyReport(False, "shrink_domain", True,
                            detail=t("verify.shrink.spec_missing",
                                     path=p["spec_path"] or "-"))
    got = hashlib.sha256(src.read_bytes()).hexdigest()
    checks.append((t("verify.shrink.spec_same"), got == p["spec_sha256"],
                   got[:16]))

    spec = load_spec(src)
    # Resolve a named reducer the same way the engine did, or the replay
    # would walk a different descent than the one recorded.
    reduce = spec.reducer()
    if reduce is None:
        return VerifyReport(False, "shrink_domain", True, checks=checks,
                            detail=t("engine.shrink.no_reduce"))
    by_id = {spec.id_of(i): i for i in spec.enumerate()}
    start = by_id.get(p["original"])
    if start is None:
        checks.append((t("verify.shrink.replay"), False,
                       t("verify.shrink.item_missing", id=p["original"])))
        return VerifyReport(False, "shrink_domain", True, checks=checks)

    # Replay the recorded descent rather than redoing the search.
    item = start
    for step in p["trace"]:
        options = list(reduce(item))
        if step["index"] >= len(options):
            item = None
            break
        item = options[step["index"]]
        if spec.id_of(item) != step["to"]:
            item = None
            break
    replayed = item is not None and spec.id_of(item) == p["minimal"]
    checks.append((t("verify.shrink.replay"), replayed,
                   t("verify.shrink.replay_detail", steps=len(p["trace"]),
                     item=p["minimal"])))

    def is_ce(x):
        try:
            r = spec.predicate(x) if spec.predicate else True
        except Exception:  # noqa: BLE001
            return False
        ok = r.ok if isinstance(r, Outcome) else bool(r)
        return ok is False

    if replayed:
        checks.append((t("verify.shrink.still_ce_item"), is_ce(item),
                       p["minimal"]))
        survivors = [spec.id_of(c) for c in reduce(item) if is_ce(c)]
        checks.append((t("verify.shrink.none_survive"), not survivors,
                       t("verify.shrink.survivors", names=survivors[:5])))

    return VerifyReport(
        all(c[1] for c in checks), "shrink_domain", True, checks=checks,
        detail=t("verify.shrink.detail"),
    )


def _verify_core_matrix(cert, limits) -> VerifyReport:
    p = cert.payload
    checks, free = [], True

    # Each column is an ordinary core; verifying them is verifying the table.
    for goal, sub in p.get("cores", {}).items():
        rep = verify(Certificate.from_dict(sub), limits)
        free = free and rep.solver_free
        checks.append((t("verify.matrix.goal", goal=goal, kind=sub["kind"]),
                       rep.ok, rep.detail))

    # The table must say exactly what the cores say.
    bad = 0
    for goal, sub in p.get("cores", {}).items():
        used = set(sub["payload"]["names"]) - {"__goal__"}
        for h in p["hypotheses"]:
            if p["table"][h][goal] != (h in used):
                bad += 1
    checks.append((t("verify.matrix.agrees"), bad == 0,
                   t("verify.matrix.mismatch", n=bad)))

    warnings = []
    if p.get("inconclusive"):
        warnings.append(_note("partial", "verify.matrix.inconclusive", n=len(p["inconclusive"])))

    return VerifyReport(
        all(c[1] for c in checks), "core_matrix", free, checks=checks,
        warnings=warnings,
        detail=t("verify.matrix.detail", goals=len(p["goals"]),
                 hyps=len(p["hypotheses"])),
    )


def _verify_sweep_range(cert, limits) -> VerifyReport:
    p = cert.payload
    checks, free, warnings = [], True, []

    sizes = p["sizes"]
    checks.append((t("verify.range.ordered"), sizes == sorted(sizes),
                   "n = {}".format(sizes)))
    # One entry per size it names, each once: emptied, the entries checked
    # nothing and every size "passed".
    checks.append((t("verify.range.every_size"),
                   sorted(e["n"] for e in p["entries"]) == sorted(sizes)
                   and len(set(sizes)) == len(sizes),
                   "{} / {}".format(len(p["entries"]), len(sizes))))

    for e in p["entries"]:
        sub = e.get("cert")
        label = t("verify.range.size", n=e["n"], verdict=e["verdict"])
        if sub is None:
            checks.append((label, False, t("verify.bisect.no_cert")))
            continue
        rep = verify(Certificate.from_dict(sub), limits)
        free = free and rep.solver_free
        checks.append(_sub_check(label, rep, rep.detail))

    first = p.get("first_failure")
    below = [e for e in p["entries"]
             if first is not None and e["n"] < first and e["verdict"] == "refuted"]
    checks.append((t("verify.range.nothing_below"), not below,
                   "" if first is None else "first failure at n={}".format(first)))

    if p.get("stopped_early"):
        warnings.append(t("verify.range.stopped"))

    # Vacuity, recomputed from each size's family rather than read. Absent
    # from certificates before 0.17, which then say nothing about it.
    if "vacuous" in p:
        want = sorted(e["n"] for e in p["entries"] if e.get("cert")
                      and (e["cert"].get("payload") or {}).get("family_count") == 0)
        checks.append((t("verify.range.vacuous"),
                       sorted(p.get("vacuous") or []) == want,
                       ", ".join(map(str, want)) or "-"))
        if want:
            warnings.append(t("verify.range.vacuous_warning",
                              sizes=", ".join(map(str, want))))

    return VerifyReport(
        all(c[1] for c in checks), "sweep_range", free, checks=checks,
        warnings=warnings,
        detail=t("verify.range.detail", sizes=len(sizes),
                 first="n={}".format(first) if first is not None else "-"),
    )


def _verify_domain_sweep(cert, limits) -> VerifyReport:
    p = cert.payload
    ids = p["ids"]
    h = hashlib.sha256(chr(10).join(sorted(ids)).encode()).hexdigest()
    checks = [(t("verify.family.hash"), h == p["ids_sha256"], h[:16]),
              (t("verify.domain.unique"), len(set(ids)) == len(ids),
               t("verify.domain.duplicates", n=len(ids) - len(set(ids))))]
    checks += _verify_entries_and_stats(p, limits)
    if p.get("orbits"):
        from . import orbits as orb

        checks += orb.check(p)

    pchecks, pwarn, level = _predicate_level(cert, limits, "domain")
    if p.get("by_orbit"):
        pchecks, pwarn = _by_orbit_checks(p, pchecks, pwarn)
    checks += pchecks
    free = cert.solver_free and level is not REPRODUCIBLE

    return VerifyReport(
        all(c[1] for c in checks), "domain_sweep", free, checks=checks,
        method_key=_method(level), warnings=_sweep_warnings(p) + pwarn,
        detail=t("verify.sweep.level." + level) + " -- "
        + t("verify.domain.detail", n=p["count"]),
    )


def _verify_entries_and_stats(p, limits) -> list:
    """The stored certificates and the calibration. Shared by both sweep kinds.

    Note what is NOT here: any claim about evaluations that stored no
    certificate. That belongs to `_predicate_level`, because it is a warning
    and not a check -- there is nothing to tick.
    """
    checks = []
    entries = p.get("entries", [])
    with_cert = [e for e in entries if e.get("cert")]
    # A certificate stored for an item has to be ABOUT that item. Verifying
    # it alone checks that it is a true statement about something; for a
    # cover of a graph's edges the something is recoverable -- the entry's id
    # is the graph -- so it is compared, and a partition of another graph
    # stored under this one fails here instead of passing.
    about = [e for e in with_cert
             if (e["cert"].get("kind") == "exact_cover"
                 and (e["cert"].get("payload") or {}).get("cliques"))]
    if about and "family_graph6" in p:
        from .cover import _key
        from .graphs import Graph

        wrong = []
        for e in about:
            try:
                g = Graph.from_graph6(_entry_id(e))
                want = {_key(x) for x in g.edges()}
                got = {_key(x) for x in e["cert"]["payload"]["universe"]}
                if want != got:
                    wrong.append(_entry_id(e))
            except (ValueError, KeyError, TypeError, IndexError):
                wrong.append(_entry_id(e))
        checks.append((t("verify.sweep.entry_subject"), not wrong,
                       t("verify.sweep.entry_subject_detail", n=len(about),
                         names=", ".join(wrong[:3]) or "-")))
    if with_cert:
        bad = [_entry_id(e) for e in with_cert
               if not verify(Certificate.from_dict(e["cert"]), limits).ok]
        checks.append(
            (t("verify.sweep.predicate"), not bad,
             t("verify.sweep.entries", certified=len(with_cert),
               total=p.get("evaluations", len(entries)),
               failing="" if not bad else t("verify.sweep.failing",
                                            names=", ".join(bad[:3]))))
        )
    vals = p.get("values") or []
    if vals and p.get("stats"):
        from . import exact

        recomputed = exact.stats([v["value"] for v in vals])
        declared = {k: exact.to_fraction(v) for k, v in p["stats"].items()}
        checks.append((t("verify.sweep.stats"),
                       all(recomputed[k] == declared[k] for k in declared),
                       t("verify.sweep.values", n=len(vals))))
    return checks


def _entry_id(e) -> str:
    """The item's id.

    `id` is the field. `g6` is what it used to be called, back when the only
    domain was graphs -- which is how a DomainSpec ended up labelling triples
    of sets as "graph6". Certificates issued before the rename are still read.
    """
    return e.get("id") or e.get("g6") or "?"


def _predicate_level(cert, limits, kind):
    """What this sweep establishes about the predicate, said out loud.

    Returns (checks, warnings, level). The warning fires on a PASSING sweep
    exactly as it does on a refuted one -- that symmetry is the point. A pass
    over eleven thousand uncertified booleans is the case where a green banner
    does the most damage, because there is no counterexample to go and look at.
    """
    p = cert.payload
    checks, warnings = [], []

    if p.get("no_predicate"):
        # A calibration run measures; it refutes nothing, so there is no
        # predicate to certify and saying "fully certified" would be as wrong
        # as saying "uncertified". The stats are checked exactly, elsewhere.
        return checks, warnings, NO_PREDICATE

    ok, detail = _replay(cert, limits, kind)
    if ok is None:
        warnings.append(_note("partial", "verify.sweep.replay.skipped", reason=detail))
    else:
        checks.append((t("verify.sweep.replay"), ok, detail))

    level = sweep_strength(p, ok is True)
    evaluations = p.get("evaluations", 0)
    uncertified = max(0, evaluations - p.get("certified", 0))
    # When the replay DISAGREED, the failed check is the headline. Adding
    # "only the domain was checked" underneath would read as a lesser problem
    # than "this certificate no longer describes what the spec does".
    if uncertified and ok is not False:
        warnings.append(_note("partial", "verify.sweep.uncertified." + level,
                          n=uncertified, total=evaluations))
    return checks, warnings, level


def _by_orbit_checks(p, checks, warnings):
    """What a --by-orbit run has to say, the same for both sweep kinds.

    The degenerate case is not a failure. When every orbit is a singleton --
    which is exactly what happens on a graph sweep quotiented by isomorphism,
    since the enumerator already did that -- nothing was inferred, there are
    no non-representatives to look at, and the invariance assumption was never
    used. That run IS a full sweep and says so.
    """
    spot = p.get("spot_checks") or []
    inferred = max(0, p.get("evaluations", 0) - p.get("evaluated", 0))
    if not inferred:
        warnings.insert(0, t("verify.orbits.nothing_inferred"))
        return checks, warnings

    checks.append((t("verify.orbits.spot"),
                   bool(spot) and all(s_.get("agreed") for s_ in spot),
                   t("verify.orbits.spot_n", n=len(spot))))
    warnings.insert(0, _note("assumed", "verify.orbits.assumed",
                         evaluated=p.get("evaluated", "?"), n=len(spot)))
    return checks, warnings


def _method(level) -> str:
    return "cli.verify.by_replay" if level == REPRODUCIBLE else ""


def _sweep_warnings(p) -> list:
    """Only what `_predicate_level` does not already say, and better.

    The old "N of M stored entries lack a certificate" warning is gone: it
    counted the stored counterexamples, so it was silent on a passing sweep
    and, on a refuted one, it said less than the level warning that replaced
    it. Two warnings about the same gap make readers skim both.
    """
    out = []
    c = p.get("counts", {})
    if c.get("errors") or c.get("inconclusive"):
        out.append(t("verify.sweep.unevaluated",
                     n=c.get("errors", 0) + c.get("inconclusive", 0)))
    if any(r.get("witnesses") for r in (p.get("orbits") or [])):
        # The witnesses show members of an orbit are the SAME object relabelled.
        # Nothing here shows two REPRESENTATIVES are different ones, and a
        # reader who takes the first for the second has over-read it.
        out.append(t("verify.orbits.one_way"))
    return out


def _verify_sweep(cert, limits) -> VerifyReport:
    p = cert.payload
    checks = _verify_family(p["family_graph6"], p["n"], p["filters"],
                            p["family_sha256"])
    checks += _verify_entries_and_stats(p, limits)
    if p.get("orbits"):
        from . import orbits as orb

        checks += orb.check(p)

    pchecks, pwarn, level = _predicate_level(cert, limits, "sweep")
    if p.get("by_orbit"):
        pchecks, pwarn = _by_orbit_checks(p, pchecks, pwarn)
    checks += pchecks

    # Replaying means running the spec's predicate, which is arbitrary Python
    # and may well call a solver. Claiming "verified without a solver" after
    # that would be the same overclaim in a different place.
    free = cert.solver_free and level is not REPRODUCIBLE

    return VerifyReport(
        all(k[1] for k in checks), "sweep", free, checks=checks,
        method_key=_method(level), warnings=_sweep_warnings(p) + pwarn,
        detail=t("verify.sweep.level." + level) + " -- "
        + t("verify.sweep.detail", n=p["family_count"]),
    )


def _verify_graph_set(cert, limits) -> VerifyReport:
    p = cert.payload
    g6 = p["graph6"]
    checks = _verify_family(g6, p["n"], p["filters"], p["sha256"])
    return VerifyReport(
        all(c[1] for c in checks), "graph_set", True, checks=checks,
        detail=t("verify.sweep.detail", n=len(g6)),
    )


# ---------------------------------------------------------------------------


def _const(z3, name, sort):
    return {"Int": z3.Int, "Real": z3.Real, "Bool": z3.Bool}[sort](name)


def _value(z3, sort, val):
    if sort == "Int":
        return z3.IntVal(val)
    if sort == "Real":
        return z3.RealVal(val)
    if sort == "Bool":
        return z3.BoolVal(val)
    raise ValueError("sort no soportado: " + str(sort))


#: Every certificate kind, and what re-checks it. A kind that is not here
#: verifies as unknown rather than as valid, which is the safe direction.
#:
#: Lifted out of `verify()` for two reasons. It was rebuilt on every call
#: -- forty-seven entries, per certificate, in a loop that `status` runs
#: over a whole directory -- and nothing outside could read it, so the
#: catalogue that keeps the documents honest had no source for the kinds
#: and a new kind meant editing a table nobody could see.
VERIFIERS = {
    "construction": _verify_construction,
    "assignment": _verify_assignment,
    "state_closure": _verify_state_closure,
    "model": _verify_model,
    "unsat_core": _verify_unsat_core,
    "lp_dual": _verify_lp_dual,
    "cegis": _verify_cegis,
    "cegis_none": _verify_cegis_none,
    "synth_optimum": _verify_synth_optimum,
    "conditioned_cover": _verify_conditioned_cover,
    "role_transport": _verify_role_transport,
    "bound_step": _verify_bound_step,
    "graph_set": _verify_graph_set,
    "cnf_model": _verify_cnf_model,
    "drat": _verify_drat,
    "shrink_graph": _verify_shrink_graph,
    "mus": _verify_mus,
    "bisect": _verify_bisect,
    "sweep": _verify_sweep,
    "domain_sweep": _verify_domain_sweep,
    "sweep_range": _verify_sweep_range,
    "core_matrix": _verify_core_matrix,
    "shrink_domain": _verify_shrink_domain,
    "farkas": _verify_farkas,
    "synth_proved": _verify_synth_proved,
    "proof": _verify_proof,
    "ball": _verify_ball,
    "induction": _verify_induction,
    "orbit_witnesses": _verify_orbit_witnesses,
    "ideal": _verify_ideal,
    "resultant": _verify_resultant,
    "first_entry": _verify_first_entry,
    "first_moment": _verify_first_moment,
    "symmetry_reduction": _verify_symmetry_reduction,
    "hypothesis_audit": _verify_hypothesis_audit,
    "integer_matrix": _verify_integer_matrix,
    "symmetric_inertia": _verify_symmetric_inertia,
    "variable_range": _verify_variable_range,
    "dependency_cycle": _verify_dependency_cycle,
    "lean_binding": _verify_lean_binding,
    "toric_cone": _verify_toric_cone,
    "affine_semigroup": _verify_affine_semigroup,
    "clique_lp": _verify_clique_lp,
    "parametric_atlas": _verify_parametric_atlas,
    "parametric_family": _verify_parametric_family,
    "polynomial_nonneg": _verify_polynomial_nonneg,
    "pinned_value": _verify_pinned_value,
    "capacity_profile": _verify_capacity_profile,
    "equitable_quotient": _verify_equitable_quotient,
    "linear_system": _verify_linear_system,
    "parametric_symmetry": _verify_parametric_symmetry,
    "ratio_bound": _verify_ratio_bound,
    "family_extremum": _verify_family_extremum,
    "integer_peak": _verify_integer_peak,
    "parametric_bound": _verify_parametric_bound,
    "exact_cover": _verify_exact_cover,
    "repair_refusal": _verify_repair_refusal,
    "cover_refusal": _verify_cover_refusal,
    "weighted_assignment": _verify_weighted_assignment,
    "recurrence_table": _verify_recurrence_table,
    "propositional_refutation": _verify_propositional_refutation,
    "sat_optimum": _verify_sat_optimum,
    "sos": _verify_sos,
    "number": _verify_number,
    "mixed_design": _verify_mixed_design,
    "gap": _verify_gap,
    "farkas_ray": _verify_farkas_ray,
    "branch_bound": _verify_branch_bound,
    "branch_frontier": _verify_branch_frontier,
    "asymptotic": _verify_asymptotic,
}
