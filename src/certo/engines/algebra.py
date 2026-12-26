"""Engines for polynomial ideals, sums of squares, and integers.

Three commands that have nothing to do with SMT, and one shape in common with
everything else here: a search that may be as clever or as numeric as it
likes, and a certificate that is exact and checkable without it.

  parametric A bound that holds for EVERY value of a parameter, not the ones
          you tried. Weak duality, symbolically: `y >= 0` with
          `A(p)^T y >= c(p)` bounds the optimum for all p at once, and each
          inequality is certified on a ray by a shift.

  eliminate  The resultant of two polynomials in one variable, with the
          Bezout identity `Res = A f + B g` attached. Turns "do these two
          share a root in t" into a condition on the other variables.

  ideal   Groebner cofactors. `1 = sum h_i g_i` refutes a polynomial system
          outright; `f = sum h_i g_i` says f follows from it. Either way the
          check is expanding a product.
  sos     A sum of squares, searched for in floating point and then rounded,
          re-projected and re-verified in exact rationals. The floats never
          reach the certificate.
  number  A Pratt primality tree, or a factorisation whose factors carry one.
          Checked with modular exponentiation alone.
"""
from __future__ import annotations

import json
import time

from ..certificate import (cover_certificate, cover_refusal_certificate,
                           ideal_certificate,
                           number_certificate, parametric_bound_certificate,
                           family_extremum_certificate,
                           first_entry_certificate,
                           integer_matrix_certificate, symmetry_reduction_certificate,
                           first_moment_certificate,
                           ratio_bound_certificate,
                           integer_peak_certificate,
                           resultant_certificate, sos_certificate)
from ..i18n import t
from ..budget import honours_timeout
from ..limits import Limits

ENGINE_COLGEN = "certo/column-generation"
ENGINE_ATLAS = "certo/atlas"
ENGINE_NONNEG = "certo/bernstein"
ENGINE_PIN = "certo/pin"
from ..polynomials import Budget, Poly, TimeBudget, cofactors
from ..status import Result, Status, Verdict

ENGINE_IDEAL = "certo/groebner"
ENGINE_ELIM = "certo/sylvester"
ENGINE_PARAM = "certo/weak-duality"
ENGINE_COVER = "certo/counting"
ENGINE_SOS = "certo/sos"
ENGINE_NUM = "certo/pratt"
ENGINE_LATTICE = "certo/unimodular"
ENGINE_ORBIT = "certo/orbit-quotient"
ENGINE_EXACT = "certo/exact-elimination"
ENGINE_TORIC = "certo/toric-local"
ENGINE_SEMIGROUP = "certo/affine-semigroup"
ENGINE_PROFILE = "certo/capacity-profile"
ENGINE_RANGE = "certo/exact-range"
ENGINE_CYCLE = "certo/growth-classes"
ENGINE_BIND = "certo/lean-binding"


def _poly(expr, variables):
    """A spec's term, whether it arrived as a Poly or as a z3 expression."""
    if isinstance(expr, Poly):
        return expr
    return Poly.from_z3(expr, variables)


# ---------------------------------------------------------------------------


def cover(spec, limits: Limits | None = None, spec_path: str = "",
          minimum: bool = False, maximum: bool = False, sat: bool = False,
          max_states=None) -> Result:
    """Is this an exact cover, and how many parts does it use?

    `minimum` proves the fewest `candidates` (the recurrence over masks, or
    SAT with `sat` or past 62 elements); `maximum` the most pairwise
    disjoint ones, a packing. The same choices as `cover --minimum`,
    `--sat` and `--maximum`, so the API reaches what the CLI does."""
    if maximum and sat:
        return cover_sat(spec, limits, spec_path, maximum=True)
    if maximum:
        return cover_packing(spec, limits, spec_path, max_states=max_states)
    if minimum and sat:
        return cover_sat(spec, limits, spec_path)
    if minimum:
        return cover_minimum(spec, limits, spec_path, max_states=max_states)
    from ..cover import NotACover, check, check_repairs, clique_parts, repair_text

    t0 = time.perf_counter()
    universe = [u for u in spec.universe]
    report = None
    repair = getattr(spec, "repair", None)
    given = list(spec.parts or [])
    each_max = None
    if getattr(spec, "max_size_each_step", False):
        if spec.max_size is None or repair is None:
            return Result("cover", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                          ENGINE_COVER, 0.0, None,
                          detail=t("cover.each_step_needs"))
        each_max = int(spec.max_size)
    if repair is not None:
        rep = check_repairs(repair, universe, cliques=spec.cliques,
                            each_max=each_max)
        if not rep["ok"]:
            # The change is not admissible, whatever the final cover is.
            why = repair_text(rep["problems"])
            if rep.get("step") is not None:
                why = t("engine.cover.repair_step", k=rep["step"] + 1) + why
            # THE REFUSAL IS A CERTIFICATE. A refused repair came back with
            # nothing to seal: right, and not something a project could keep
            # beside its accepted repairs. It carries the change and what is
            # wrong with it, and `verify` re-derives exactly that.
            from ..certificate import repair_refusal_certificate

            steps = [repair] if isinstance(repair, dict) else list(repair)
            serial = (_serial_repair(repair) if isinstance(repair, dict)
                      else [_serial_repair(s) for s in steps])
            cert = repair_refusal_certificate(
                [list(u) if isinstance(u, (tuple, list)) else u for u in universe],
                bool(spec.cliques), serial, rep.get("step"),
                _serial_problems(rep["problems"]))
            if each_max is not None:
                cert.payload["max_size_each_step"] = each_max
            return Result("cover", Status.SAT, Verdict.REFUTED, ENGINE_COVER,
                          (time.perf_counter() - t0) * 1000, cert,
                          detail=t("engine.cover.repair_refused", why=why),
                          meta={"repair_problems": [k for k, _v in rep["problems"]]})
        given = [rep["final"][o] for o in rep["order"]]
    try:
        if spec.cliques:
            parts, report = clique_parts(universe, given, spec.max_size)
        else:
            parts = [list(part) for part in given]
        out = check(universe, parts, exact=spec.exact)
    except NotACover as e:
        return Result("cover", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, (time.perf_counter() - t0) * 1000, None,
                      detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    meta = {"parts": out["parts"], "universe": out["universe"],
            "missed": len(out["missed"]), "doubled": len(out["doubled"])}

    if not out["ok"]:
        # Not a cover. No certificate, and the reason is the useful part.
        if out["foreign"]:
            detail = t("engine.cover.foreign", n=len(out["foreign"]))
        elif out["missed"]:
            detail = t("engine.cover.missed", n=len(out["missed"]),
                       names=", ".join(map(str, out["missed"][:4])))
        else:
            detail = t("engine.cover.doubled", n=len(out["doubled"]),
                       names=", ".join(map(str, out["doubled"][:4])))
        # The refusal is sealed like the acceptance: the same data, and
        # `verify` counts it again and finds the same elements at fault.
        cert = cover_refusal_certificate(
            [list(u) if isinstance(u, (tuple, list)) else u for u in universe],
            [[list(e) if isinstance(e, (tuple, list)) else e for e in part]
             for part in parts], spec.exact, out, spec.title,
        ).stamp(spec_path or None)
        meta["at_fault"] = {k: cert.payload["problems"][k][:20]
                            for k in ("foreign", "missed", "doubled")}
        return Result("cover", Status.SAT, Verdict.REFUTED, ENGINE_COVER, ms,
                      cert, detail=detail, meta=meta)

    cert = cover_certificate(
        universe=[list(u) if isinstance(u, (tuple, list)) else u
                  for u in universe],
        parts=[[list(e) if isinstance(e, (tuple, list)) else e for e in part]
               for part in parts],
        exact=spec.exact, cliques=spec.cliques,
        multiplicities={}, part_report=report, max_size=spec.max_size,
        title=spec.title,
    ).stamp(spec_path or None)
    detail = t("engine.cover.proved" if spec.exact
               else "engine.cover.proved_atleast",
               parts=out["parts"], n=out["universe"])
    if repair is not None:
        steps = [repair] if isinstance(repair, dict) else list(repair)
        cert.payload["repair"] = (_serial_repair(repair) if isinstance(repair, dict)
                                  else [_serial_repair(s) for s in steps])
        detail += " " + t("engine.cover.repair_ok",
                          out=sum(len(s.get("withdraw") or []) for s in steps),
                          into=sum(len(s.get("insert") or {}) for s in steps),
                          frozen=len({str(o) for s in steps
                                      for o in s.get("frozen") or []}))
        if len(steps) > 1:
            detail += " " + t("engine.cover.repair_steps", n=len(steps))
        if spec.max_size is not None:
            meta["size_scope"] = "final" if each_max is None else "all_steps"
        if each_max is not None:
            cert.payload["max_size_each_step"] = True
            detail += " " + t("engine.cover.each_step", cap=each_max)
    return Result("cover", Status.UNSAT, Verdict.PROVED, ENGINE_COVER, ms,
                  cert, detail=detail, meta=meta)


def cover_packing(spec, limits: Limits | None = None, spec_path: str = "",
                  max_states=None) -> Result:
    """The MAXIMUM number of pairwise disjoint candidates, by the packing
    recurrence over masks -- solver-free, the whole table its certificate.
    Past 62 elements, the same optimum by SAT."""
    from .. import clock
    from .. import recurrence as R
    from ..certificate import recurrence_table_certificate
    from ..cover import edges_of

    t0 = time.perf_counter()
    lim = limits or Limits()
    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731
    universe = [list(u) if isinstance(u, (tuple, list)) else u for u in spec.universe]
    cands = list(spec.candidates or spec.parts or [])
    if spec.cliques:
        cands = [edges_of(c) for c in cands]
    cands = [[list(e) if isinstance(e, (tuple, list)) else e for e in c] for c in cands]
    if len(universe) > 62:
        return cover_sat(spec, lim, spec_path, maximum=True)
    try:
        _index, masks = R.masks_of(universe, cands)
    except ValueError as e:
        return Result("cover", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, ms(), None, detail=str(e))
    deadline = clock.cap(time.monotonic() + lim.timeout_ms / 1000
                         if lim.timeout_ms else None)
    try:
        table = R.solve_packing(len(universe), masks,
                                max_states=max_states or R.MAX_STATES, deadline=deadline)
    except R.TooLarge as e:
        return Result("cover", Status.RESOURCE_EXHAUSTED, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, ms(), None, detail=str(e),
                      meta={"stopped_by": "time" if "clock" in str(e).lower() else "states"})
    full = (1 << len(universe)) - 1
    value = table[full][0]
    chosen = R.reconstruct_packing(table, masks, len(universe))
    cert = recurrence_table_certificate(universe, cands, spec.exact, table, value,
                                        chosen, problem="packing").stamp(spec_path or None)
    return Result("cover", Status.UNSAT, Verdict.PROVED, ENGINE_COVER, ms(), cert,
                  detail=t("recurrence.packing", k=value, n=len(universe),
                           c=len(cands), states=len(table)),
                  meta={"optimum": value, "parts": [cands[j] for j in chosen],
                        "states": len(table), "problem": "packing"})


def cover_minimum(spec, limits: Limits | None = None, spec_path: str = "",
                  max_states=None) -> Result:
    """The MINIMUM number of candidates partitioning (or covering) the
    universe, proved by the recurrence over masks -- an optimum, not a
    bound, and every subset it reached in the certificate."""
    from .. import clock
    from .. import recurrence as R
    from ..certificate import recurrence_table_certificate
    from ..cover import edges_of

    t0 = time.perf_counter()
    lim = limits or Limits()

    def ms():
        return (time.perf_counter() - t0) * 1000

    universe = [list(u) if isinstance(u, (tuple, list)) else u for u in spec.universe]
    cands = list(spec.candidates or spec.parts or [])
    if spec.cliques:
        cands = [edges_of(c) for c in cands]
    cands = [[list(e) if isinstance(e, (tuple, list)) else e for e in c] for c in cands]
    if universe and not cands:
        # An EMPTY universe is not this case: its minimum is 0, the empty
        # family, and the table below says so (a triangle-free graph's tau).
        return Result("cover", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, ms(), None, detail=t("recurrence.empty"))
    if len(universe) > 62:
        # Past bit-indexing: the same optimum by SAT, with a proof.
        return cover_sat(spec, lim, spec_path)
    try:
        _index, masks = R.masks_of(universe, cands)
    except ValueError as e:
        return Result("cover", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, ms(), None, detail=str(e))
    deadline = clock.cap(time.monotonic() + lim.timeout_ms / 1000
                         if lim.timeout_ms else None)
    try:
        table = R.solve(len(universe), masks, exact=spec.exact,
                        max_states=max_states or R.MAX_STATES, deadline=deadline)
    except R.TooLarge as e:
        return Result("cover", Status.RESOURCE_EXHAUSTED, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, ms(), None, detail=str(e),
                      meta={"stopped_by": "time" if "clock" in str(e).lower() else "states"})
    full = (1 << len(universe)) - 1
    value = table[full][0]
    chosen = R.reconstruct(table, masks, len(universe))
    cert = recurrence_table_certificate(universe, cands, spec.exact, table,
                                        value, chosen or [])
    meta = {"states": len(table), "candidates": len(cands)}
    if value is None:
        return Result("cover", Status.UNSAT, Verdict.UNSATISFIABLE, ENGINE_COVER,
                      ms(), cert, detail=t("recurrence.none_found",
                                           n=len(universe), c=len(cands)),
                      meta=meta)
    meta["minimum"] = value
    meta["parts"] = [cands[j] for j in chosen]
    detail = t("recurrence.proved" if spec.exact else "recurrence.proved_cover",
               k=value, n=len(universe), c=len(cands), states=len(table))
    # THE EXACT COVER NUMBER IN ONE OUTPUT: the minimum, proved here, beside
    # the LP relaxation's bound, certified by its dual -- and the gap
    # between them, which is what a fractional argument cannot close.
    try:
        bounds = cover_bounds(spec, lim)
        if bounds.get("relaxation") is not None:
            from fractions import Fraction as _F

            lpb = _F(bounds["relaxation"])
            meta["lp_bound"] = bounds["relaxation"]
            meta["gap"] = str(_F(value) - lpb)
            detail += " " + t("recurrence.lp_bound", bound=bounds["relaxation"],
                              gap=meta["gap"])
    except Exception:  # noqa: BLE001 -- the bound is a companion, not the answer
        pass
    return Result("cover", Status.UNSAT, Verdict.PROVED, ENGINE_COVER, ms(), cert,
                  detail=detail, meta=meta)


def cover_sat(spec, limits: Limits | None = None, spec_path: str = "",
              maximum: bool = False) -> Result:
    """The optimum by SAT, with a proof of the bound beyond it: a minimum
    cover or partition, or (`maximum`) a maximum packing -- past what the
    recurrence over masks can tabulate."""
    from .. import satopt
    from ..certificate import sat_optimum_certificate
    from ..cover import edges_of

    t0 = time.perf_counter()
    lim = limits or Limits()
    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731
    universe = [list(u) if isinstance(u, (tuple, list)) else u for u in spec.universe]
    cands = list(spec.candidates or spec.parts or [])
    if spec.cliques:
        cands = [edges_of(c) for c in cands]
    cands = [[list(e) if isinstance(e, (tuple, list)) else e for e in c] for c in cands]
    problem = "packing" if maximum else ("partition" if spec.exact else "cover")
    if not universe and problem != "packing":
        # Nothing to cover: the minimum is 0, and the recurrence's one-state
        # table certifies it without encoding anything.
        return cover_minimum(spec, lim, spec_path)
    try:
        out = satopt.optimum(problem, universe, cands,
                             timeout_s=max(1.0, lim.timeout_ms / 1000))
    except RuntimeError as e:
        none = "satopt.none" in str(e) or "no " in str(e).lower()
        if problem != "packing" and none:
            return Result("cover", Status.UNSAT, Verdict.UNSATISFIABLE, ENGINE_COVER,
                          ms(), None, detail=str(e))
        return Result("cover", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, ms(), None, detail=str(e))
    cert = sat_optimum_certificate(problem, universe, cands, out["k"], out["chosen"],
                                   out["bound"], out["proof"])
    return Result("cover", Status.UNSAT, Verdict.PROVED, ENGINE_COVER, ms(), cert,
                  detail=t("satopt.proved." + problem, k=out["k"], n=len(universe),
                           c=len(cands), lines=len(out["proof"])),
                  meta={"optimum": out["k"], "parts": [cands[j] for j in out["chosen"]],
                        "proof_lines": len(out["proof"]), "problem": problem})


def _serial_problems(problems) -> list:
    """`[(key, values)]` as JSON: tuples become lists, so a re-derived list
    compares equal to the one written."""
    return json.loads(json.dumps([[k, v] for k, v in problems], default=list))


def _serial_repair(repair) -> dict:
    """The repair as JSON: owners as strings, parts and resources as lists."""
    def part(p):
        return [list(e) if isinstance(e, (tuple, list)) else e for e in p]

    out = {"before": {str(k): part(v) for k, v in (repair.get("before") or {}).items()},
            "withdraw": [str(o) for o in repair.get("withdraw") or []],
            "insert": {str(k): part(v) for k, v in (repair.get("insert") or {}).items()},
            "frozen": [str(o) for o in repair.get("frozen") or []],
            "new": part(repair.get("new") or []),
            "balance": repair.get("balance")}
    if "before" not in repair:
        out.pop("before")          # a later step: its start is the previous end
    return out


def cover_bounds(spec, limits=None, prove_optimal=False, max_nodes=5_000,
                 wall_ms=None) -> dict:
    """The relaxation's exact lower bound, and the integer optimum if asked.

    Returned as data rather than folded into the cover's verdict: the cover is
    one claim and the bound is another, and a single verdict covering both is
    how "valid" gets read as "optimal".
    """
    from . import bb, lp

    out = {"relaxation": None, "optimum": None, "stopped": None}
    relaxed = lp.opt(spec.to_lp(integral=False), limits)
    if relaxed.verdict is Verdict.SATISFIABLE and relaxed.meta.get("exact"):
        out["relaxation"] = relaxed.meta["objective"]
        out["relaxation_cert"] = relaxed.certificate
    else:
        out["relaxation_failed"] = relaxed.detail

    if prove_optimal:
        got = bb.prove_optimal(spec.to_lp(integral=True), limits,
                               max_nodes=max_nodes, wall_ms=wall_ms)
        if got.verdict is Verdict.PROVED:
            out["optimum"] = got.meta["optimum"]
            out["optimum_cert"] = got.certificate
        else:
            # Not a failure: a partial result, and it says which.
            out["stopped"] = got.meta
            out["stopped_detail"] = got.detail
    return out


@honours_timeout("entry", ENGINE_PARAM)
def entry(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """Where a sequence first crosses a threshold, and how far past it lands."""
    from ..entry import NotAnEntry, certify

    t0 = time.perf_counter()
    try:
        out = certify(spec)
    except NotAnEntry as e:
        return Result("entry", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    if out["index"] is None:
        n = len(spec.values() if callable(spec.values) else spec.values)
        return Result("entry", Status.SAT, Verdict.REFUTED, ENGINE_PARAM, ms,
                      None,
                      detail=t("engine.entry.never",
                               threshold=str(out["threshold"]), n=n),
                      meta={"crossed": False})
    if not out["steps_ok"]:
        return Result("entry", Status.SAT, Verdict.REFUTED, ENGINE_PARAM, ms,
                      None,
                      detail=t("engine.entry.steps", delta=out["step_bound"]),
                      meta={"index": out["index"]})

    cert = first_entry_certificate(
        index=out["index"], prefix=out["prefix"],
        threshold=str(out["threshold"]), direction=out["direction"],
        strict=out["strict"], step_bound=out["step_bound"],
        window=out["window"], title=spec.title,
    ).stamp(spec_path or None)

    key = "engine.entry.window" if out["window"] else "engine.entry.proved"
    return Result("entry", Status.UNSAT, Verdict.PROVED, ENGINE_PARAM, ms,
                  cert,
                  detail=t(key, index=out["index"], value=out["prefix"][-1],
                           threshold=str(out["threshold"]),
                           window=out["window"] or "-"),
                  meta={"index": out["index"], "value": out["prefix"][-1],
                        "window": out["window"] or ""})


@honours_timeout("moment", ENGINE_PARAM)
def moment(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """The first moment, exactly, and the existence a mean below one buys."""
    from ..moment import NotAMoment, certify

    t0 = time.perf_counter()
    try:
        out = certify(spec)
    except NotAMoment as e:
        return Result("moment", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    shown = str(out["expectation"])
    if out["out_of_range"]:
        return Result("moment", Status.OUT_OF_THEORY, Verdict.REFUTED,
                      ENGINE_PARAM, ms, None,
                      detail=t("engine.moment.range",
                               n=len(out["out_of_range"]),
                               names=", ".join(out["out_of_range"][:4])),
                      meta={"expectation": shown})
    if not out["holds"]:
        # Not a failed route: the sum is the sum, and it is on the wrong side.
        return Result("moment", Status.SAT, Verdict.REFUTED, ENGINE_PARAM, ms,
                      None,
                      detail=t("engine.moment.fails", value=shown,
                               rel=out["relation"],
                               threshold=str(out["threshold"])),
                      meta={"expectation": shown})

    cert = first_moment_certificate(
        terms=out["terms"], expectation=shown,
        threshold=str(out["threshold"]), relation=out["relation"],
        counts=out["counts"], concludes=out["concludes"],
        masses=out["masses"], title=spec.title,
    ).stamp(spec_path or None)

    key = "engine.moment.exists" if out["concludes"] else "engine.moment.bound"
    return Result("moment", Status.UNSAT, Verdict.PROVED, ENGINE_PARAM, ms,
                  cert,
                  detail=t(key, value=shown, rel=out["relation"],
                           threshold=str(out["threshold"]),
                           n=len(out["terms"])),
                  meta={"expectation": shown, "exists": out["concludes"]})


def reduce_parametric(spec, limits: Limits | None = None,
                      spec_path: str = "") -> Result:
    """The symbolic quotient of a family, tested against a finite window."""
    from ..certificate import parametric_symmetry_certificate
    from ..paramsym import NotParametricSymmetry, certify as run

    t0 = time.perf_counter()
    try:
        out = run(spec, limits)
    except NotParametricSymmetry as e:
        return Result("reduce", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_ORBIT, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    if not out["ok"]:
        first = out["failed"][0]
        return Result(
            "reduce", Status.SAT, Verdict.REFUTED, ENGINE_ORBIT, ms, None,
            detail=t("engine.paramsym.failed", n=len(out["failed"]),
                     total=out["checked"],
                     at=", ".join("{}={}".format(k, v)
                                  for k, v in sorted(first.items()))),
            meta={"checked": out["checked"], "failed": len(out["failed"])})

    cert = parametric_symmetry_certificate(
        out, title=spec.title).stamp(spec_path or None)
    return Result(
        "reduce", Status.UNSAT, Verdict.PROVED, ENGINE_ORBIT, ms, cert,
        detail=t("engine.paramsym.proved", n=out["checked"],
                 orbits=len(out["orbits"]),
                 params=", ".join(out["parameters"]),
                 regimes=len(out["regimes"])),
        meta={"points": out["checked"], "orbits": len(out["orbits"]),
              "regimes": sorted(out["regimes"]),
              "objects": out["objects_text"]})


@honours_timeout("solve", ENGINE_EXACT)
def linear_system(spec, limits: Limits | None = None,
                  spec_path: str = "") -> Result:
    """`A x = b` exactly, with a witness whichever way it goes."""
    from ..certificate import linear_system_certificate
    from ..linsolve import MANY, NONE, NotSolvable, UNIQUE, certify

    t0 = time.perf_counter()
    if type(spec).__name__ == "DivisibilitySpec":
        return _divisibility(spec, limits, spec_path, t0)
    try:
        out = certify(spec)
    except NotSolvable as e:
        return Result("solve", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_EXACT, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    cert = linear_system_certificate(out, title=spec.title).stamp(
        spec_path or None)

    rows, cols = len(out["matrix"]), out["columns"]
    if out["status"] == NONE:
        detail = t("engine.solve.none", rows=rows, cols=cols,
                   domain=out["domain"])
        verdict, status = Verdict.REFUTED, Status.UNSAT
    elif out["status"] == MANY:
        detail = t("engine.solve.many", n=len(out["kernel"]), cols=cols)
        verdict, status = Verdict.PROVED, Status.SAT
    else:
        detail = t("engine.solve.unique", cols=cols, domain=out["domain"])
        verdict, status = Verdict.PROVED, Status.SAT
        _ = UNIQUE

    return Result("solve", status, verdict, ENGINE_EXACT, ms, cert,
                  detail=detail,
                  meta={"status": out["status"], "rank": out["rank"],
                        "rows": rows, "columns": cols,
                        # the NULLITY, columns - rank -- of A, whatever b is.
                        # It was the length of the basis returned, and an
                        # inconsistent system returns none: A = [[1,0],[1,0]],
                        # b = (0,1) reported 0 for a kernel spanned by (0,1).
                        # (Over Z the kernel lattice has the same rank.)
                        "kernel_dimension": cols - out["rank"],
                        "kernel_basis_returned": len(out["kernel"]),
                        "domain": out["domain"],
                        "solution": out["solution"]})


def _divisibility(spec, limits, spec_path, t0) -> Result:
    """The incidence matrix built, solved over Q and over Z; the integer
    answer is the certificate, the rational one and the obstruction are
    said beside it."""
    from fractions import Fraction

    from .. import lattice
    from ..certificate import linear_system_certificate
    from ..cover import _key
    from ..linsolve import NONE, NotSolvable, certify
    from ..spec import LinearSystemSpec

    names = list(spec.pieces)
    counts = {}
    for j, n in enumerate(names):
        for e in spec.pieces[n]:
            k = _key(e)
            counts.setdefault(k, [0] * len(names))[j] += 1
    target = spec.target if isinstance(spec.target, dict) else {}
    if not isinstance(spec.target, dict):
        for e in spec.target:
            target[_key(e)] = target.get(_key(e), 0) + 1
    else:
        target = {_key(e): v for e, v in spec.target.items()}
    elems = sorted(set(counts) | set(target), key=str)
    A = [counts.get(e, [0] * len(names)) for e in elems]
    b = [target.get(e, 0) for e in elems]
    try:
        rat = certify(LinearSystemSpec(matrix=A, rhs=b, domain="rational"))
        out = certify(LinearSystemSpec(matrix=A, rhs=b, domain="integer"))
    except NotSolvable as e:
        return Result("solve", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_EXACT, 0.0, None, detail=str(e))
    q_ok, z_ok = rat["status"] != NONE, out["status"] != NONE
    meta = {"rational": "yes" if q_ok else "no", "integer": "yes" if z_ok else "no",
            "elements": [str(e) for e in elems], "pieces": names,
            "status": out["status"], "solution": out["solution"]}
    detail = t("engine.solve.divisibility", q=meta["rational"], z=meta["integer"],
               rows=len(elems), cols=len(names))
    if q_ok and not z_ok:
        # THE OBSTRUCTION: row i of U over its invariant d -- every piece
        # totals an integer under it, the target does not.
        sm = lattice.smith([[int(v) for v in row] for row in A])
        U, S = sm["u"], sm["s"]
        c = [sum(u * int(v) for u, v in zip(row, b)) for row in U]
        for i in out.get("blocked_rows") or []:
            d = S[i][i] if i < min(len(S), len(S[0]) if S else 0) else 0
            if d:
                y = [Fraction(u, d) for u in U[i]]
                meta["obstruction"] = {str(e): str(w) for e, w in zip(elems, y) if w}
                meta["obstruction_target"] = str(Fraction(c[i], d))
                detail += " " + t("engine.solve.obstruction",
                                  total=meta["obstruction_target"])
                break
    cert = linear_system_certificate(out, title=spec.title).stamp(spec_path or None)
    return Result("solve", Status.SAT if z_ok else Status.UNSAT,
                  Verdict.PROVED if z_ok else Verdict.REFUTED, ENGINE_EXACT,
                  (time.perf_counter() - t0) * 1000, cert, detail=detail, meta=meta)


@honours_timeout("quotient", ENGINE_ORBIT)
def equitable_quotient(spec, limits: Limits | None = None,
                       spec_path: str = "") -> Result:
    """The quotient as an equivalence: same attainable values, by two maps."""
    from ..certificate import equitable_quotient_certificate
    from ..equitable import NotEquitable, certify

    t0 = time.perf_counter()
    try:
        out = certify(spec)
    except NotEquitable as e:
        return Result("quotient", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_ORBIT, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    cert = equitable_quotient_certificate(out, title=spec.title).stamp(
        spec_path or None)
    return Result(
        "quotient", Status.UNSAT, Verdict.PROVED, ENGINE_ORBIT, ms, cert,
        detail=t("engine.quotient.proved",
                 prows=out["physical_rows"], pcols=out["physical_columns"],
                 rows=len(out["N"]), cols=len(out["M"])),
        meta={"physical_rows": out["physical_rows"],
              "physical_columns": out["physical_columns"],
              "rows": len(out["N"]), "columns": len(out["M"]),
              "identities": len(out["B"])})


def clique_lp(spec, limits: Limits | None = None,
              spec_path: str = "") -> Result:
    """An LP over every clique of a graph, by column generation, with the
    pricing search that proves no other clique would enter."""
    from .. import colgen
    from ..certificate import clique_lp_certificate, clique_lp_farkas_certificate

    t0 = time.perf_counter()
    try:
        out = colgen.solve(spec, limits)
    except colgen.NotACliqueLP as e:
        return Result("columns", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COLGEN, 0.0, None, detail=str(e))
    except colgen.PricingBudget as e:
        return Result("columns", Status.RESOURCE_EXHAUSTED,
                      Verdict.INCONCLUSIVE, ENGINE_COLGEN,
                      (time.perf_counter() - t0) * 1000, None,
                      detail=t("engine.colgen.budget", where=str(e)))
    except ArithmeticError as e:
        return Result("columns", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                      ENGINE_COLGEN, (time.perf_counter() - t0) * 1000, None,
                      detail=str(e))
    ms = (time.perf_counter() - t0) * 1000
    if "infeasible_edge" in out:
        return Result("columns", Status.UNSAT, Verdict.UNSATISFIABLE,
                      ENGINE_COLGEN, ms, None,
                      detail=t("engine.colgen.no_clique_covers",
                               edge=out["infeasible_edge"],
                               m=getattr(spec, "min_size", 2)))
    if "farkas" in out:
        cert = clique_lp_farkas_certificate(out, title=spec.title).stamp(
            spec_path or None)
        return Result("columns", Status.UNSAT, Verdict.UNSATISFIABLE,
                      ENGINE_COLGEN, ms, cert,
                      detail=t("engine.colgen.infeasible_farkas",
                               m=out["min_size"],
                               value=str(out["farkas_value"]),
                               nodes=out["pricing"]["nodes"]),
                      meta={"problem": "partition", "infeasible": True,
                            "generated": out["generated"],
                            "rounds": out["rounds"],
                            "nodes": out["pricing"]["nodes"], "exact": True})
    cert = clique_lp_certificate(out, title=spec.title).stamp(spec_path or None)
    p = cert.payload
    return Result(
        "columns", Status.SAT, Verdict.SATISFIABLE, ENGINE_COLGEN, ms, cert,
        detail=t("engine.colgen.optimum", value=p["objective"],
                 problem=p["problem"], generated=out["generated"],
                 rounds=out["rounds"], nodes=p["pricing"]["nodes"]),
        meta={"objective": p["objective"], "problem": p["problem"],
              "vertices": len(p["vertices"]), "edges": len(p["edges"]),
              "generated": out["generated"], "rounds": out["rounds"],
              "support": len(p["columns"]),
              "nodes": p["pricing"]["nodes"], "exact": True})


def _where_text(d) -> str:
    """One sentence from a `diagnose` record: where, how negative, and what
    would change it."""
    if d.get("ray"):
        return t("engine.param.where_ray", where=d["where"],
                 coef=d["coefficient"], mono=d["monomial"],
                 neg=d["negative"], of=d["of"])
    if d.get("corner"):
        return t("engine.param.where_corner", where=d["where"],
                 point=", ".join("{} = {}".format(k, v)
                                 for k, v in d["point"].items()),
                 coef=d["coefficient"], neg=d["negative"], of=d["of"])
    return t("engine.param.where_split", where=d["where"],
             coef=d["coefficient"], index=d["index"], deg=d["degrees"],
             neg=d["negative"], of=d["of"], split=d["split"], at=d["at"])


def pin(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """Both halves of `cp_r(G)`, tied to one graph, and the value they pin."""
    from .. import pin as P
    from .. import store
    from ..certificate import Certificate, pinned_value_certificate
    from ..spec import CliqueLPSpec, CoverSpec, LPSpec

    t0 = time.perf_counter()
    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731

    def refuse(msg):
        return Result("pin", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PIN, ms(), None, detail=str(msg))

    def half(x):
        if isinstance(x, CoverSpec):
            # The pin's r reaches the cover it runs: a CoverSpec left without
            # `max_size` was refused as "pieces of order None".
            if getattr(x, "max_size", None) is None and spec.max_size is not None:
                from dataclasses import replace

                x = replace(x, max_size=spec.max_size)
            return cover(x, limits).certificate
        if isinstance(x, CliqueLPSpec):
            return clique_lp(x, limits).certificate
        if isinstance(x, LPSpec):
            from . import lp

            return lp.opt(x, limits, round=True).certificate
        if isinstance(x, Certificate):
            return x
        if isinstance(x, dict):
            return Certificate.from_dict(x)
        return Certificate.from_dict(store.read_json(str(x)))

    try:
        up, lo = half(spec.upper), half(spec.lower)
        if up is None or lo is None:
            return refuse(t("pin.half_failed"))
        payload = {"quantity": "clique_partition",
                   "edges": [list(e) for e in P._edges(spec.edges)],
                   "max_size": spec.max_size, "upper": up.to_dict(),
                   "lower": lo.to_dict(), "assumption": spec.assumption,
                   "title": spec.title}
        X, _ = P.upper_bound(payload["upper"], spec.max_size)
        L, _, assumed = P.lower_bound(payload["lower"], spec.max_size)
    except P.NotAPin as e:
        return refuse(e)
    if assumed and not spec.assumption.strip():
        return refuse(t("pin.needs_assumption"))
    payload["bounds"] = {"lower": str(L), "upper": str(X)}
    payload["pinned"] = L == X
    rows = P.check(payload, limits)
    failed = [label for label, ok, _d in rows if not ok]
    if failed:
        return refuse(t("pin.not_tied", failed=", ".join(
            "{} ({})".format(l, d) for l, ok, d in rows if not ok)))
    cert = pinned_value_certificate(payload).stamp(spec_path or None)
    r = "" if spec.max_size is None else "_{}".format(spec.max_size)
    if L == X:
        return Result("pin", Status.UNSAT, Verdict.PROVED, ENGINE_PIN, ms(), cert,
                      detail=t("pin.pinned", r=r, value=X)
                      + (" -- " + t("pin.relative") if assumed else ""),
                      meta={"value": X, "lower": L, "upper": X})
    return Result("pin", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE, ENGINE_PIN,
                  ms(), cert, detail=t("pin.range", r=r, lower=L, upper=X),
                  meta={"value": None, "lower": L, "upper": X})


def _assign_weighted(spec, items, allow, caps, t0, spec_path):
    """The best assignment with weights and the potentials that prove it;
    None when every item has to be placed and that is impossible."""
    from fractions import Fraction

    from .. import assignment as A
    from ..certificate import weighted_assignment_certificate
    from ..exact import to_fraction

    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731
    try:
        if spec.sense not in ("max", "min"):
            raise A.NotAnAssignment(t("assign.sense", got=str(spec.sense)))
        if getattr(spec, "resources", None) is not None:
            raise A.NotAnAssignment(t("assign.weights_physical"))
        w = A.normalise_weights(items, allow, spec.weights)
        target = None if spec.target is None else to_fraction(spec.target)
    except (A.NotAnAssignment, TypeError, ValueError) as e:
        return Result("assign", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, ms(), None, detail=str(e))
    sign = 1 if spec.sense == "max" else -1
    complete = bool(spec.complete) or sign < 0
    out = A.solve_weighted(items, allow, caps, w if sign > 0 else {
        i: {r: -x for r, x in row.items()} for i, row in w.items()}, complete)
    if out is None:
        return None
    got, u, v = out
    value = sum((w[i][r] for i, r in got.items()), Fraction(0))
    reached = None if target is None else (
        value >= target if sign > 0 else value <= target)
    payload = {
        "items": items, "allowed": allow, "capacities": caps,
        "weights": {i: {r: str(x) for r, x in row.items()} for i, row in w.items()},
        "sense": spec.sense, "complete": complete,
        "assignment": dict(sorted(got.items())), "value": str(value),
        "potentials": {"items": {i: str(sign * x) for i, x in u.items()},
                       "receivers": {r: str(sign * x) for r, x in v.items()}},
        "target": None if target is None else str(target), "reached": reached,
        "title": spec.title}
    cert = weighted_assignment_certificate(payload).stamp(spec_path or None)
    detail = t("engine.assign.weighted_max" if sign > 0 else "engine.assign.weighted_min",
               value=str(value), n=len(got), items=len(items))
    meta = {"value": str(value), "size": len(got), "items": len(items),
            "sense": spec.sense, "optimality_certified": True}
    if target is None:
        return Result("assign", Status.SAT, Verdict.SATISFIABLE, ENGINE_COVER,
                      ms(), cert, detail=detail, meta=meta)
    if reached:
        return Result("assign", Status.SAT, Verdict.PROVED, ENGINE_COVER, ms(),
                      cert, detail=detail, meta=meta)
    return Result("assign", Status.UNSAT, Verdict.REFUTED, ENGINE_COVER, ms(),
                  cert, detail=t("engine.assign.weighted_short",
                                 target=str(target)) + " " + detail, meta=meta)


def _assign_physical(spec, items, allow, caps, got, U, b, target, payload, t0,
                     spec_path, limits):
    """`assign` with `resources`: the relaxation (the flow and its Hall
    bound, as without them) and a PHYSICAL assignment beside it -- no
    resource twice on a receiver. The Hall bound bounds the physical
    question too, so a physical assignment that meets it is maximum."""
    from .. import assignment as A
    from ..certificate import assignment_certificate

    try:
        res = A.normalise_resources(items, spec.resources)
    except A.NotAnAssignment as e:
        return Result("assign", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, (time.perf_counter() - t0) * 1000, None,
                      detail=str(e))
    clash = A.collisions(got, res)
    if not clash:
        phys = dict(got)
    else:
        secs = (limits.timeout_ms / 1000) if limits and limits.timeout_ms else 30
        phys = A.solve_physical(items, allow, caps, res, seconds=secs) or {}
    payload["resources"] = res
    payload["physical"] = {"assignment": dict(sorted(phys.items())), "size": len(phys),
                           "relaxation_collisions": [[r, s, its] for r, s, its in clash]}
    k = len(phys)
    payload["reached"] = None if target is None else k >= target
    cert = assignment_certificate(payload).stamp(spec_path or None)
    ms = (time.perf_counter() - t0) * 1000
    tight = k == b["value"]
    head = (t("engine.assign.physical_same", n=k) if not clash else
            t("engine.assign.physical_clash", n=len(got), receiver=clash[0][0],
              resource=clash[0][1], items=", ".join(clash[0][2]), k=k))
    tail = (t("engine.assign.physical_tight", bound=b["value"]) if tight
            else t("engine.assign.physical_gap", k=k, bound=b["value"]))
    meta = {"size": k, "relaxation_size": len(got), "items": len(items), "U": U,
            "bound": b["value"], "physical": True, "optimality_certified": tight,
            "relaxation_collisions": len(clash)}
    if target is None:
        return Result("assign", Status.SAT, Verdict.SATISFIABLE, ENGINE_COVER,
                      ms, cert, detail=head + " " + tail, meta=meta)
    if k >= target:
        return Result("assign", Status.SAT, Verdict.PROVED, ENGINE_COVER, ms, cert,
                      detail=t("engine.assign.reached", n=k, target=target) + " "
                      + head, meta=meta)
    if b["value"] < target:
        return Result("assign", Status.UNSAT, Verdict.REFUTED, ENGINE_COVER, ms,
                      cert, detail=t("engine.assign.short", target=target,
                                     n=b["value"]) + " " + head, meta=meta)
    return Result("assign", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                  ENGINE_COVER, ms, cert,
                  detail=t("engine.assign.physical_open", k=k, target=target,
                           bound=b["value"]) + " " + head, meta=meta)


@honours_timeout("assign", ENGINE_COVER)
def assign(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """The largest assignment of items to receivers, and the Hall set that
    proves no larger one exists; against a target, met or refuted."""
    from .. import assignment as A
    from ..certificate import assignment_certificate

    t0 = time.perf_counter()
    try:
        items, allow, caps = A.normalise(spec.items, spec.allowed, spec.capacities)
    except A.NotAnAssignment as e:
        return Result("assign", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, (time.perf_counter() - t0) * 1000, None,
                      detail=str(e))
    if getattr(spec, "weights", None) is not None:
        weighted = _assign_weighted(spec, items, allow, caps, t0, spec_path)
        if weighted is not None:
            return weighted
        # Every item has to be placed and they do not fit: the count says so,
        # and its Hall set is the reason.
        from dataclasses import replace

        spec = replace(spec, weights=None, target=len(items))
    got, U = A.solve(items, allow, caps)
    b = A.bound(items, allow, caps, U)
    target = None if spec.target is None else int(spec.target)
    reached = None if target is None else len(got) >= target
    payload = {"items": items, "allowed": allow, "capacities": caps,
               "assignment": dict(sorted(got.items())), "size": len(got),
               "hall": {"U": U, "capacity": b["capacity"],
                        "not_confined": b["not_confined"], "value": b["value"]},
               "target": target, "reached": reached, "title": spec.title}
    if getattr(spec, "resources", None) is not None:
        return _assign_physical(spec, items, allow, caps, got, U, b, target,
                                payload, t0, spec_path, limits)
    cert = assignment_certificate(payload).stamp(spec_path or None)
    ms = (time.perf_counter() - t0) * 1000
    why = ("items" if not U else "capacity" if set(U) == set(caps)
           else "bottleneck")
    detail = t("engine.assign.max", n=len(got), items=len(items),
               cap=b["capacity"], free=b["not_confined"],
               U=", ".join(U[:6]) + (" ..." if len(U) > 6 else "") or "-",
               why=t({"items": "engine.assign.why_items",
                      "capacity": "engine.assign.why_capacity",
                      "bottleneck": "engine.assign.why_bottleneck"}[why]))
    meta = {"size": len(got), "items": len(items), "U": U, "bound": b["value"],
            "limited_by": why, "optimality_certified": True}
    if target is None:
        return Result("assign", Status.SAT, Verdict.SATISFIABLE, ENGINE_COVER,
                      ms, cert, detail=detail, meta=meta)
    if reached:
        return Result("assign", Status.SAT, Verdict.PROVED, ENGINE_COVER, ms,
                      cert, detail=t("engine.assign.reached", n=len(got),
                                     target=target) + " " + detail, meta=meta)
    return Result("assign", Status.UNSAT, Verdict.REFUTED, ENGINE_COVER, ms,
                  cert, detail=t("engine.assign.short", target=target,
                                 n=b["value"]) + " " + detail, meta=meta)


@honours_timeout("nonneg", ENGINE_NONNEG)
def nonneg(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """`poly >= 0` on a box, cut by a region -- with `meta["method"]` saying
    which test ran: `bernstein` on a closed box, `shift` on one with an open
    end. A client reading the method from `detail` was parsing prose."""
    res = _nonneg(spec, limits, spec_path)
    if res.status is not Status.OUT_OF_THEORY:
        res.meta.setdefault("method", "bernstein")
    cl = (res.certificate.payload.get("cleared")
          if res.certificate is not None else None)
    if cl:
        from ..polynomials import Poly as _P

        den = _P.parse(tuple(res.certificate.payload["parameters"]), cl["denominator"])
        res.detail = (res.detail or "").rstrip(". ") + ". " + t(
            "nonneg.cleared", d=str(den), sign=">" if cl["orientation"] == 1 else "<")
        res.meta["cleared"] = {"denominator": str(den), "orientation": cl["orientation"]}
    return res


def _nonneg(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """`poly >= 0` on a box, cut by a region: a Bernstein certificate, or a
    point where it fails."""
    from fractions import Fraction
    from itertools import product as _product

    from .. import bernstein
    from ..certificate import polynomial_nonneg_certificate
    from ..parametric import evaluate
    from ..polynomials import Poly

    from ..why import Phases

    t0 = time.perf_counter()
    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731
    phases = Phases()

    def refuse(msg):
        return Result("nonneg", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_NONNEG, ms(), None, detail=str(msg))

    ring = tuple(spec.box or {})
    if not ring:
        # A CONSTANT needs no box: its sign is read, not searched for. 0.34
        # asked for a box even here, and a user added an irrelevant variable
        # to get one.
        try:
            Poly.from_z3(spec.poly, ()) if not isinstance(
                spec.poly, (Poly, int, Fraction)) else None
        except Exception:  # noqa: BLE001 -- not a constant
            return refuse(t("nonneg.no_box"))
        if isinstance(spec.poly, Poly) and spec.poly.vars:
            return refuse(t("nonneg.no_box"))
    try:
        box = {n: (Fraction(spec.box[n][0]),
                   None if spec.box[n][1] is None else Fraction(spec.box[n][1]))
               for n in ring}
    except (TypeError, ValueError, IndexError) as e:
        if any(spec.box[n][0] is None for n in ring if len(spec.box[n]) == 2):
            return refuse(t("nonneg.no_floor"))
        return refuse(t("nonneg.box_bad", detail=str(e)))
    if any(hi is not None and hi < lo for lo, hi in box.values()):
        return refuse(t("nonneg.box_bad", detail="lo > hi"))

    def P(x):
        if isinstance(x, Poly):
            if x.vars != ring:
                raise ValueError(t("poly.ring_mismatch", got=", ".join(x.vars),
                                   want=", ".join(ring)))
            return x
        if isinstance(x, (int, Fraction)):
            return Poly.const(ring, x)
        return Poly.from_z3(x, ring)

    cleared = None
    try:
        if getattr(spec, "clear_denominators", False) and not isinstance(
                spec.poly, (Poly, int, Fraction)):
            from ..polynomials import rational_function

            num, den = rational_function(spec.poly, ring)
            poly = num
            if den.degree > 0:
                # THE DIVISOR'S SIGN, PROVED, AND THE ORIENTATION WITH IT:
                # N / D >= 0 is N >= 0 where D > 0 and -N >= 0 where D < 0.
                # A user's canonical divisor was negative and the first
                # positivity proof was of the wrong polynomial.
                if any(hi is None for _lo, hi in box.values()):
                    return refuse(t("nonneg.clear_open"))
                depth = max(0, int(spec.subdivide or 0))
                orient, (ok, dtree) = 1, bernstein.positive(den, box, depth)
                if not ok:
                    orient, (ok, dtree) = -1, bernstein.positive(den.scaled(-1), box, depth)
                if not ok:
                    return refuse(t("nonneg.denominator_sign", d=str(den)))
                poly = num.scaled(orient)
                cleared = {"numerator": num.serialize(), "denominator": den.serialize(),
                           "orientation": orient, "denominator_tree": dtree}
        else:
            poly = P(spec.poly)
        conditions = [(str(n), P(g)) for n, g in (spec.region or [])]
        bernstein.condition_names(conditions)
    except (ValueError, TypeError, KeyError) as e:
        return refuse(e)
    payload = {"parameters": list(ring), "poly": poly.serialize(),
               "box": {n: [str(lo), None if hi is None else str(hi)]
                       for n, (lo, hi) in box.items()},
               "region": {n: g.serialize() for n, g in conditions},
               "title": spec.title}
    if cleared is not None:
        payload["cleared"] = cleared
    supplied = (getattr(spec, "witness", None) is not None
                or getattr(spec, "multipliers", None) is not None)
    if any(hi is None for _lo, hi in box.values()):
        if supplied:
            return refuse(t("nonneg.witness_open"))
        return _with_method(
            _nonneg_ray(spec, poly, box, conditions, payload, ms, spec_path),
            "shift")
    depth = max(0, int(spec.subdivide or 0))
    terms = bernstein.region_terms(conditions) if conditions else []
    try:
        degrees = _proof_degrees(getattr(spec, "degree", None), ring)
    except (ValueError, TypeError) as e:
        return refuse(e)
    phases.ms["construction"] = ms()
    if getattr(spec, "witness", None) is not None:
        return phases.into(_nonneg_witness(spec, poly, box, conditions, terms,
                                           payload, ms, spec_path, phases))
    if getattr(spec, "multipliers", None) is not None:
        return phases.into(_nonneg_multipliers(spec, poly, box, conditions,
                                               terms, depth, degrees, payload,
                                               ms, spec_path, phases))
    # Every condition and every pairwise product is a term, whatever its
    # degree: the proof runs at the largest degree any of them needs, and
    # says which, so no guard is dropped for being of higher degree than the
    # polynomial.
    used = bernstein._region_degrees(poly, terms, degrees)
    run_meta = {"bernstein_degrees": dict(zip(ring, used)),
                "region_terms": [n for n, _g in terms]}
    with phases("search"):
        ok, tree = (bernstein.nonneg_region(poly, box, terms, depth, degrees)
                    if terms else bernstein.nonneg(poly, box, depth, degrees))
        products = int(getattr(spec, "products", 2) or 2)
        if not ok and conditions and products > 2:
            # PRODUCTS ON DEMAND: pairs were not enough, so triples (and up to
            # `products` factors) of the ACTIVE conditions -- the ones not
            # already non-negative on the whole box, which cut nothing.
            active = [n for n, g in conditions
                      if not bernstein.nonneg(g, box)[0]]
            extra = []
            for order in range(3, products + 1):
                extra += bernstein.higher_products(conditions, order, active)
                if len(terms) + len(extra) > PRODUCT_TERMS_MAX:
                    run_meta["products_capped"] = order
                    break
                ok, tree = bernstein.region_multipliers(poly, box, terms + extra,
                                                        degrees)
                run_meta["products"] = order
                run_meta["region_terms"] = [n for n, _g in terms + extra]
                run_meta["bernstein_degrees"] = dict(zip(ring, bernstein._region_degrees(
                    poly, terms + extra, degrees)))
                if ok:
                    break
    if ok:
        with phases("extraction"):
            cert = polynomial_nonneg_certificate(
                dict(payload, holds=True, tree=tree)).stamp(spec_path or None)
        return phases.into(Result(
            "nonneg", Status.UNSAT, Verdict.PROVED, ENGINE_NONNEG,
            ms(), cert, detail=t("nonneg.proved", poly=str(poly) or "0",
                                 box=_box_text(box) or t("nonneg.constant"),
                                 region=_region_text(conditions)),
            meta=run_meta))

    # A point where it fails: the corners of a grid on the box, finest last,
    # inside the region. A NEGATIVE corner coefficient is such a point, and
    # the grid finds the others the coefficients only hint at.
    def inside(pt):
        return all(evaluate(g, pt) >= 0 for _n, g in conditions)

    hint = bernstein.diagnose(poly, box)
    cands = []
    if hint and hint.get("point"):
        cands.append({n: Fraction(v) for n, v in hint["point"].items()})
    for m in range(0, 7):
        k = 2 ** m
        if (k + 1) ** len(ring) > 20_000:
            break
        for idx in _product(range(k + 1), repeat=len(ring)):
            cands.append({n: box[n][0] + (box[n][1] - box[n][0]) * Fraction(i, k)
                          for n, i in zip(ring, idx)})
    from ..budget import tick

    for pt in cands:
        tick(64)
        v = evaluate(poly, pt)
        if v < 0 and inside(pt):
            cert = polynomial_nonneg_certificate(dict(
                payload, holds=False, point={n: str(x) for n, x in pt.items()},
                value=str(v))).stamp(spec_path or None)
            return Result("nonneg", Status.SAT, Verdict.REFUTED, ENGINE_NONNEG,
                          ms(), cert, detail=t(
                              "nonneg.refuted", value=str(v),
                              point=", ".join("{} = {}".format(n, x)
                                              for n, x in pt.items())),
                          meta={"point": {n: str(x) for n, x in pt.items()},
                                "value": str(v)})
    where = ""
    roots = [(n, bernstein.touching_cut(poly, box, n)) for n in ring]
    roots = [(n, r) for n, r in roots if r is not None]
    if roots:
        where = t("nonneg.root_hint", name=roots[0][0], at=str(roots[0][1]))
    elif hint and hint.get("split"):
        where = t("nonneg.split_hint", name=hint["split"], at=hint["at"])
    return phases.into(Result(
        "nonneg", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
        ENGINE_NONNEG, ms(), None,
        detail=t("nonneg.unknown", depth=depth) + (" " + where if where else ""),
        meta=dict(run_meta, diagnose=hint, why="negative_coefficient")))


#: Region terms past which products of more factors are not built: the
#: multiplier program has one column per term.
PRODUCT_TERMS_MAX = 2_000


def _nonneg_proved(poly, box, conditions, payload, tree, ms, spec_path, meta,
                   detail_extra=""):
    from ..certificate import polynomial_nonneg_certificate

    cert = polynomial_nonneg_certificate(
        dict(payload, holds=True, tree=tree)).stamp(spec_path or None)
    detail = t("nonneg.proved", poly=str(poly) or "0",
               box=_box_text(box) or t("nonneg.constant"),
               region=_region_text(conditions))
    if detail_extra:
        detail = detail.rstrip(". ") + ". " + detail_extra
    return Result("nonneg", Status.UNSAT, Verdict.PROVED, ENGINE_NONNEG, ms(),
                  cert, detail=detail, meta=meta)


def _nonneg_multipliers(spec, poly, box, conditions, terms, depth, degrees,
                        payload, ms, spec_path, phases):
    """SUPPLIED multipliers: a witness found elsewhere, checked here and
    never searched. What fails is said: a term certo does not know, a
    negative multiplier, or a remainder not shown non-negative."""
    from .. import bernstein

    mult = dict(spec.multipliers or {})
    with phases("check"):
        ok, tree, why = bernstein.with_multipliers(
            poly, box, dict(terms), mult, depth, degrees)
    meta = {"method": "bernstein", "supplied": "multipliers",
            "multipliers": {str(k): str(v) for k, v in mult.items()}}
    if ok:
        with phases("extraction"):
            return _nonneg_proved(poly, box, conditions, payload, tree, ms,
                                  spec_path, meta,
                                  t("nonneg.multipliers_checked", n=len(mult)))
    kind, name = why
    if kind in ("term", "sign", "value"):
        return Result("nonneg", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_NONNEG, ms(), None,
                      detail=t({"term": "nonneg.multiplier_term",
                                "sign": "nonneg.multiplier_sign",
                                "value": "nonneg.multiplier_value"}[kind], name=name,
                               names=", ".join(n for n, _g in terms) or "-"),
                      meta=meta)
    return Result("nonneg", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                  ENGINE_NONNEG, ms(), None,
                  detail=t("nonneg.multipliers_short", depth=depth),
                  meta=dict(meta, why="negative_coefficient"))


def _read_witness(w):
    """A path, a JSON text, a dict or a list of leaves -> a dict."""
    import json
    from pathlib import Path

    from ..bernstein import NotAWitness

    if isinstance(w, (str, Path)):
        text = str(w)
        if not text.lstrip().startswith(("{", "[")):
            try:
                text = Path(w).read_text(encoding="utf-8")
            except OSError as e:
                raise NotAWitness(str(e)) from e
        try:
            w = json.loads(text)
        except ValueError as e:
            raise NotAWitness("not JSON: {}".format(e)) from e
    if isinstance(w, list):
        w = {"leaves": w}
    if not isinstance(w, dict):
        raise NotAWitness("a witness is a dict, a list of leaves, or a path")
    if w.get("kind") == "polynomial_nonneg" and isinstance(w.get("payload"), dict):
        # A certo certificate made elsewhere: its payload is the witness.
        p = w["payload"]
        w = {"polynomial": p.get("poly"), "parameters": p.get("parameters"),
             "box": p.get("box"), "region": p.get("region"),
             "tree": p.get("tree")}
    return w


def _nonneg_witness(spec, poly, box, conditions, terms, payload, ms,
                    spec_path, phases):
    """AN EXTERNAL Bernstein witness, IMPORTED and re-checked.

    Bound to THIS obligation first: a polynomial, a ring, a box or a region
    the witness carries must be the spec's, or it is refused naming what
    differs -- a valid witness of another polynomial proves nothing here.
    Then every leaf is recomputed; the witness's own coefficients, when it
    carries them, are compared and the disagreements counted, but certo's
    arithmetic is what decides.
    """
    from fractions import Fraction

    from .. import bernstein
    from ..bernstein import NotAWitness
    from ..polynomials import Poly

    ring = tuple(poly.vars)

    def refuse(msg):
        return Result("nonneg", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_NONNEG, ms(), None,
                      detail=t("nonneg.witness_bad", why=str(msg)),
                      meta={"supplied": "witness"})

    with phases("construction"):
        try:
            w = _read_witness(spec.witness)
            if w.get("parameters") is not None and tuple(w["parameters"]) != ring:
                raise NotAWitness(t("nonneg.witness_other", what="parameters",
                                    got=list(w["parameters"]), want=list(ring)))
            wp = w.get("polynomial", w.get("poly"))
            if wp is not None and Poly.parse(ring, wp) != poly:
                raise NotAWitness(t("nonneg.witness_other", what="polynomial",
                                    got=str(Poly.parse(ring, wp)), want=str(poly)))
            if w.get("box") is not None:
                wb = {n: (Fraction(lo), Fraction(hi))
                      for n, (lo, hi) in w["box"].items()}
                if wb != box:
                    raise NotAWitness(t("nonneg.witness_other", what="box",
                                        got=_box_text(wb), want=_box_text(box)))
            if w.get("region") is not None:
                wr = {str(n): Poly.parse(ring, g) for n, g in w["region"].items()}
                if wr != dict(conditions):
                    raise NotAWitness(t("nonneg.witness_other", what="region",
                                        got=sorted(wr), want=sorted(dict(conditions))))
            tdict = dict(terms)
            leaves = []
            if w.get("tree") is not None or "leaves" not in w:
                tree = w.get("tree")
            else:
                for raw in w["leaves"]:
                    lb = bernstein._leaf_box(raw["box"], ring)
                    region = {str(k): str(v) for k, v in
                              (raw.get("region") or {}).items() if Fraction(v)}
                    deg = raw.get("degrees", raw.get("deg"))
                    if region:
                        if deg is None:
                            used = []
                            for n in region:
                                g = bernstein.term_named(tdict, n)
                                if g is None:
                                    raise NotAWitness(t(
                                        "nonneg.multiplier_term", name=n,
                                        names=", ".join(tdict) or "-"))
                                used.append((n, g))
                            deg = list(bernstein._region_degrees(poly, used, None))
                        leaf = {"deg": [int(x) for x in deg], "region": region}
                    elif deg is not None:
                        leaf = {"deg": [int(x) for x in deg]}
                    else:
                        leaf = None
                    leaves.append((lb, leaf, raw.get("coefficients")))
                tree = bernstein.forest_tree(box, [(b, l) for b, l, _c in leaves])
        except (NotAWitness, KeyError, TypeError, ValueError,
                ZeroDivisionError) as e:
            return refuse(e)

    meta = {"method": "bernstein", "supplied": "witness"}
    with phases("check"):
        failed, compared, mismatched = [], 0, 0
        for lb, leaf, coeffs in leaves:
            if not bernstein.check(poly, lb, leaf, terms=tdict or None):
                failed.append(lb)
            if coeffs is not None:
                rest = poly
                for n, v in ((leaf or {}).get("region") or {}).items():
                    rest = rest - bernstein.term_named(tdict, n).scaled(Fraction(v))
                d = (tuple(leaf["deg"]) if isinstance(leaf, dict) and "deg" in leaf
                     else bernstein.degrees_of(rest))
                mine = bernstein.coefficient_list(rest, lb, d)
                theirs = (coeffs if isinstance(coeffs, dict)
                          else dict(zip(list(mine), coeffs)))
                for k, v in theirs.items():
                    compared += 1
                    key = k if isinstance(k, str) else ",".join(map(str, k))
                    try:
                        if mine.get(key) != Fraction(str(v)):
                            mismatched += 1
                    except (ValueError, ZeroDivisionError):
                        mismatched += 1
        ok = (not failed and bernstein.check(poly, box, tree, terms=tdict or None))
    meta.update(leaves=len(leaves) if leaves else None,
                coefficients_compared=compared,
                coefficients_disagreeing=mismatched)
    extra = (t("nonneg.witness_coeffs", n=mismatched, total=compared)
             if mismatched else "")
    if ok:
        with phases("extraction"):
            return _nonneg_proved(poly, box, conditions, payload, tree, ms,
                                  spec_path, meta,
                                  (t("nonneg.witness_checked",
                                     n=len(leaves) if leaves else "-")
                                   + (". " + extra if extra else "")))
    where = ""
    if failed:
        where = _box_text(failed[0])
        meta["failed_leaves"] = len(failed)
    return Result("nonneg", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                  ENGINE_NONNEG, ms(), None,
                  detail=t("nonneg.witness_short", n=len(failed), where=where or "-")
                  + (" " + extra if extra else ""),
                  meta=dict(meta, why="negative_coefficient"))


def _proof_degrees(degree, ring):
    """`NonnegSpec.degree` as one int per variable of `ring`, or None."""
    if degree is None:
        return None
    if isinstance(degree, bool):
        raise TypeError(t("nonneg.degree_type"))
    if isinstance(degree, int):
        out = {n: degree for n in ring}
    elif isinstance(degree, dict):
        extra = sorted(str(n) for n in degree if n not in ring)
        if extra:
            raise ValueError(t("nonneg.degree_names", names=", ".join(extra)))
        out = {n: int(degree.get(n, 0)) for n in ring}
    else:
        raise TypeError(t("nonneg.degree_type"))
    if any(v < 0 or v > 200 for v in out.values()):
        raise ValueError(t("nonneg.degree_range"))
    return tuple(out[n] for n in ring)


def _with_method(res, method):
    res.meta["method"] = method
    return res


def _nonneg_ray(spec, poly, box, conditions, payload, ms, spec_path):
    """A box with an open end: the shift test, not Bernstein.

    Substitute `v -> lo + u` and ask for every coefficient to be >= 0 after
    subtracting non-negative multiples of the region's conditions and of the
    ceilings the box does have. SUFFICIENT, NOT NECESSARY -- a polynomial can
    be >= 0 on the ray with a negative coefficient -- and declared so: what
    fails is `unknown`, never `refuted`, unless a point is found.
    """
    from fractions import Fraction
    from itertools import product as _product

    from ..certificate import polynomial_nonneg_certificate
    from ..parametric import evaluate, nonneg_on_region, ray_terms, shift

    ring = poly.vars
    lows = {n: lo for n, (lo, _hi) in box.items()}
    terms = ray_terms(ring, conditions, box)
    if terms:
        ok, shifted, used, _rem = nonneg_on_region(poly, lows, terms)
    else:
        shifted = shift(poly, lows)
        ok, used = all(c >= 0 for c in shifted.terms.values()), {}
    if ok:
        cert = polynomial_nonneg_certificate(dict(
            payload, holds=True, tree=None,
            ray={"multipliers": {k: str(v) for k, v in used.items()}})
        ).stamp(spec_path or None)
        return Result("nonneg", Status.UNSAT, Verdict.PROVED, ENGINE_NONNEG,
                      ms(), cert, detail=t("nonneg.proved_ray",
                                           poly=str(poly) or "0",
                                           box=_box_text(box),
                                           region=_region_text(conditions)))

    def inside(pt):
        return all(evaluate(g, pt) >= 0 for _n, g in conditions)

    # Points: a grid on boxes reaching further out along the open ends.
    for reach in (1, 10, 1000, 10 ** 6):
        sides = {n: (lo, hi if hi is not None else lo + reach)
                 for n, (lo, hi) in box.items()}
        k = 8 if len(ring) <= 3 else 2
        for idx in _product(range(k + 1), repeat=len(ring)):
            pt = {n: sides[n][0] + (sides[n][1] - sides[n][0]) * Fraction(i, k)
                  for n, i in zip(ring, idx)}
            v = evaluate(poly, pt)
            if v < 0 and inside(pt):
                cert = polynomial_nonneg_certificate(dict(
                    payload, holds=False,
                    point={n: str(x) for n, x in pt.items()},
                    value=str(v))).stamp(spec_path or None)
                return Result("nonneg", Status.SAT, Verdict.REFUTED,
                              ENGINE_NONNEG, ms(), cert, detail=t(
                                  "nonneg.refuted", value=str(v),
                                  point=", ".join("{} = {}".format(n, x)
                                                  for n, x in pt.items())),
                              meta={"point": {n: str(x) for n, x in pt.items()},
                                    "value": str(v)})
    neg = sorted((c, e) for e, c in shifted.terms.items() if c < 0)
    return Result("nonneg", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                  ENGINE_NONNEG, ms(), None,
                  detail=t("nonneg.ray_unknown", n=len(neg),
                           least=str(neg[0][0]) if neg else "-"),
                  meta={"negative_coefficients": len(neg)})


def _box_text(box):
    return ", ".join("{} in [{}, +inf)".format(n, lo) if hi is None else
                     "{} in [{}, {}]".format(n, lo, hi) for n, (lo, hi) in box.items())


def _region_text(conditions):
    return "".join("; {} >= 0".format(g) for _n, g in conditions)


def atlas(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """N parametric certificates on N boxes, and the one statement they make
    together -- or the pieces and cells that stop them making it."""
    from fractions import Fraction

    from .. import atlas as A
    from ..certificate import atlas_certificate
    from ..polynomials import Poly
    from ..spec import ParametricSpec

    t0 = time.perf_counter()
    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731

    def refuse(msg):
        return Result("atlas", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_ATLAS, ms(), None, detail=str(msg))

    try:
        ring = tuple(spec.domain)
        domain = A._box(spec.domain, ring)
        if any(hi is None or hi <= lo for lo, hi in domain.values()):
            return refuse(t("atlas.domain_bounded"))

        def P(x):
            if isinstance(x, Poly):
                if x.vars != ring:
                    raise A.NotAnAtlas(t("atlas.wrong_ring",
                                         got=", ".join(x.vars),
                                         want=", ".join(ring)))
                return x
            if isinstance(x, (int, Fraction)):
                return Poly.const(ring, x)
            return Poly.from_z3(x, ring)

        certs, records = [], []
        for k, entry in enumerate(spec.pieces or []):
            if isinstance(entry, ParametricSpec):
                r = parametric(entry, limits)
                if r.certificate is None:
                    return refuse(t("atlas.piece_failed", k=k, detail=r.detail))
                entry = r.certificate
            c, rec = A.load(entry)
            certs.append(c)
            records.append(rec)
        if not certs and not spec.cited:
            return refuse(t("atlas.no_pieces"))
    except A.NotAnAtlas as e:
        return refuse(e)

    first = next((c for c in certs if c.kind == "parametric_bound"), None)
    if first is None:
        return refuse(t("atlas.no_parametric"))
    program = A.program_of(first.payload)
    if list(program["parameters"]) != list(ring):
        return refuse(t("atlas.wrong_ring", got=", ".join(program["parameters"]),
                        want=", ".join(ring)))
    # The claim: `("<=", T)`, or `T` with the direction the pieces bound the
    # optimum in, or the first piece's own. "needs a claim" to a user who had
    # given `claim=T` was the relation being read from the pieces alone.
    fc = first.payload.get("claim") or {}
    given_rel, given = None, spec.claim
    if isinstance(spec.claim, tuple):
        if len(spec.claim) != 2 or spec.claim[0] not in ("<=", ">="):
            return refuse(t("atlas.claim_shape", got=repr(spec.claim)))
        given_rel, given = spec.claim
    target = P(given).serialize() if given is not None else fc.get("target")
    relation = given_rel or (fc.get("relation") if given is None else None)
    if relation is None and target is not None:
        got = A.piece_bound(first.payload, ring)
        relation = None if got is None else ("<=" if got[1] else ">=")
    if target is None:
        return refuse(t("atlas.no_claim"))
    if relation is None:
        return refuse(t("atlas.no_relation"))
    claim = {"target": target, "relation": relation}
    region = {str(n): P(g).serialize() for n, g in (spec.region or [])}
    cited = [{"box": A._text(A._box(b, ring)), "source": str(src).strip()}
             for b, src in (spec.cited or [])]
    if any(not c["source"] for c in cited):
        return refuse(t("atlas.cite_no_source"))
    payload = {"parameters": list(ring), "domain": A._text(domain),
               "region": region, "claim": claim, "program": program,
               "pieces": [dict(rec, box=A._text(A.piece_box(c.payload, ring)))
                          for c, rec in zip(certs, records)],
               "cited": cited, "title": spec.title}
    # A piece proved with another bound (or none) carries the atlas's claim
    # when `T - B >= 0` on its box: the tree goes in its record, and `verify`
    # recomputes the gap from the piece's own bound.
    conditions = A.conditions_of(payload)
    for c, rec in zip(certs, payload["pieces"]):
        pc = c.payload.get("claim") or {}
        if c.kind == "parametric_bound" and not (
                pc.get("holds") is True and pc.get("target") == target
                and pc.get("relation") == relation):
            by = A.carry_claim(c.payload, ring, claim, conditions,
                               int(getattr(spec, "subdivide", 8) or 0))
            if by is not None:
                rec["claim_by"] = by

    rows = A.check_pieces(payload, certs, limits)
    try:
        cov = A.cover(domain, A.boxes_of(payload, certs),
                      A.conditions_of(payload))
    except A.CoverBudget:
        return Result("atlas", Status.RESOURCE_EXHAUSTED, Verdict.INCONCLUSIVE,
                      ENGINE_ATLAS, ms(), None,
                      detail=t("atlas.budget", n=A.MAX_CELLS))
    failed = [label for label, ok, _d in rows if not ok]
    meta = {"pieces": len(certs), "cited": len(cited), "cells": cov["cells"],
            "excluded": cov["excluded"], "gaps": cov["gaps"],
            "uncovered": cov["uncovered"], "failed": failed}
    if failed or cov["gaps"]:
        detail = t("atlas.not_proved",
                   failed=", ".join("{} ({})".format(l, d) for l, ok, d in rows
                                    if not ok) or "-",
                   gaps=cov["gaps"],
                   first=json.dumps(cov["uncovered"][0]) if cov["uncovered"]
                   else "-")
        return Result("atlas", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                      ENGINE_ATLAS, ms(), None, detail=detail, meta=meta)
    payload["coverage"] = {"cells": cov["cells"], "covered": cov["covered"],
                           "excluded": cov["excluded"]}
    cert = atlas_certificate(payload).stamp(spec_path or None)
    detail = t("atlas.proved", relation=claim["relation"],
               target=str(Poly.parse(ring, target)) or "0",
               n=len(certs), cells=cov["cells"], excluded=cov["excluded"])
    if cited:
        detail += " -- " + t("atlas.relative", n=len(cited))
    return Result("atlas", Status.UNSAT, Verdict.PROVED, ENGINE_ATLAS, ms(),
                  cert, detail=detail, meta=meta)


def capacity_profile(spec, limits: Limits | None = None,
                     spec_path: str = "") -> Result:
    """A proposed profile, decided: bound, attainment and coverage."""
    from ..certificate import capacity_profile_certificate
    from ..profile import NotAProfile, certify

    from ..profile import OutOfTime, Undiscovered, discover

    t0 = time.perf_counter()
    lim = limits or Limits()
    # THE BUDGET IS KEPT. `limits` was taken and never read: a profile asked
    # for in one second ran until something outside killed it.
    from .. import clock

    deadline = clock.cap(time.monotonic() + lim.timeout_ms / 1000
                         if lim.timeout_ms else None)

    # NO SEGMENTS MEANS FIND THEM. The search proposes breakpoints, duals and
    # sources; `certify` then admits or refuses them on exactly the same terms
    # as a profile written by hand. A search with a bug in it cannot produce a
    # wrong certificate, only a refused one -- which is why the checking half
    # was built first and this half could come after.
    found = None
    if not getattr(spec, "segments", None):
        try:
            found = discover(spec, deadline=deadline)
        except NotAProfile as e:
            return Result("profile", Status.OUT_OF_THEORY,
                          Verdict.INCONCLUSIVE, ENGINE_PROFILE, 0.0, None,
                          detail=str(e))
        except OutOfTime as e:
            return Result("profile", Status.TIMEOUT, Verdict.INCONCLUSIVE,
                          ENGINE_PROFILE, (time.perf_counter() - t0) * 1000,
                          None, detail=t("profile.timeout", ms=lim.timeout_ms),
                          meta={"stopped_by": "time", "phase": "discovery",
                                "why": str(e)})
        except Undiscovered as e:
            return Result("profile", Status.RESOURCE_EXHAUSTED,
                          Verdict.INCONCLUSIVE, ENGINE_PROFILE,
                          (time.perf_counter() - t0) * 1000, None,
                          detail=str(e))
        spec.segments = found["segments"]
        spec.sources = found["sources"]

    try:
        out = certify(spec)
    except NotAProfile as e:
        return Result("profile", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PROFILE, 0.0, None, detail=str(e))
    ms = (time.perf_counter() - t0) * 1000

    if not out["holds"]:
        # No certificate. A profile that does not hold is not a smaller
        # profile, and a payload claiming one would fail its own verifier.
        why = ", ".join(sorted({f["why"] for f in out["failures"]}))
        return Result(
            "profile", Status.SAT, Verdict.REFUTED, ENGINE_PROFILE, ms, None,
            detail=t("engine.profile.fails", why=why),
            meta={"holds": False, "failures": out["failures"][:6],
                  "segments": len(out["segments"])})

    out["discovered"] = found is not None
    if found is not None:
        out["solves"] = found["solves"]
    cert = capacity_profile_certificate(out, title=spec.title).stamp(
        spec_path or None)
    detail = (t("engine.profile.found", n=len(out["segments"]),
                s=found["solves"]) if found is not None else
              t("engine.profile.holds", parameter=out["parameter"],
                lo=out["domain"]["lo"], hi=out["domain"]["hi"],
                n=len(out["segments"]), b=len(out["breakpoints"])))
    return Result(
        "profile", Status.UNSAT, Verdict.PROVED, ENGINE_PROFILE, ms, cert,
        detail=detail,
        meta={"holds": True, "segments": len(out["segments"]),
              "breakpoints": out["breakpoints"],
              "parameter": out["parameter"],
              "discovered": found is not None,
              "solves": None if found is None else found["solves"],
              "piecewise": [p["value"] for p in out["piecewise"]]})


@honours_timeout("semigroup", ENGINE_SEMIGROUP)
def affine_semigroup(spec, limits: Limits | None = None,
                    spec_path: str = "") -> Result:
    """The finite questions about `S = N.a_1 + ... + N.a_k`, each with its
    check."""
    from ..certificate import affine_semigroup_certificate
    from ..semigroup import NotASemigroup, certify

    t0 = time.perf_counter()
    try:
        out = certify(spec)
    except NotASemigroup as e:
        return Result("semigroup", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_SEMIGROUP, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000

    # A semigroup with no grading is not a failure to report as one: it is a
    # statement about the object, and every search below it would be infinite.
    # The certificate is still worth having -- the generators, the rank and
    # the cone answers are all established -- so it is emitted and the verdict
    # says what was NOT settled.
    if not out["pointed"]:
        cert = affine_semigroup_certificate(out, title=spec.title).stamp(
            spec_path or None)
        # Proved not pointed, or not decided: the same verdict, because no
        # search terminates in either case, but not the same sentence.
        if out["pointed"] is False:
            detail = t("engine.semigroup.not_pointed_proved",
                       witness=", ".join(map(str, out["not_pointed_witness"])))
        else:
            detail = t("engine.semigroup.not_pointed")
        return Result(
            "semigroup", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
            ENGINE_SEMIGROUP, ms, cert, detail=detail,
            meta={"generators": len(out["order"]), "rank": out["rank"],
                  "dimension": out["dimension"], "pointed": out["pointed"],
                  "backend": out["backend"]})

    cert = affine_semigroup_certificate(out, title=spec.title).stamp(
        spec_path or None)

    detail = t("engine.semigroup.summary", gens=len(out["order"]),
               rank=out["rank"])
    if out["not_normal"]:
        detail += " -- " + t("engine.semigroup.not_normal",
                             n=len(out["normality_witnesses"]))
    if out["redundant"]:
        detail += " -- " + t("engine.semigroup.redundant",
                             n=len(out["redundant"]))

    # EACH CLAIM WITH ITS OWN ANSWER. The run's status is one word for many
    # questions, and a client read UNSAT as "every point failed" when one of
    # them was a membership.
    claims = {}
    for name, e in sorted(out["points"].items()):
        claims[name] = ("member" if e["in_semigroup"] is True
                        else "not_member" if e["in_semigroup"] is False
                        else "undecided")
    meta = {"generators": len(out["order"]), "rank": out["rank"],
            "dimension": out["dimension"], "pointed": True,
            "backend": out["backend"],
            "minimal": out["minimal"],
            "not_normal": out["not_normal"],
            "witnesses": list(out["normality_witnesses"]),
            "redundant": sorted(out["redundant"]),
            "points": claims,
            "profiles": {n: pr["minimum"] for n, pr in out["profiles"].items()}}
    if claims:
        detail += " -- " + t("engine.semigroup.claims",
                             member=sum(v == "member" for v in claims.values()),
                             not_member=sum(v == "not_member" for v in claims.values()),
                             undecided=sum(v == "undecided" for v in claims.values()))
    for n, pr in sorted(out["profiles"].items()):
        detail += " -- " + (
            t("engine.semigroup.profile", name=n, k=pr["minimum"],
              below=len(pr["excluded"])) if pr["minimum"] is not None
            else t("engine.semigroup.profile_none", name=n, up_to=pr["up_to"])
            if pr["undecided"] is None
            else t("engine.semigroup.profile_undecided", name=n, k=pr["undecided"]))

    hb = out.get("hilbert")
    if hb is not None:
        verdict = hb["is_minimal_generating_set"]
        meta["hilbert"] = verdict
        if verdict is True:
            detail += " -- " + t("engine.semigroup.hilbert_yes")
        elif verdict is False:
            detail += " -- " + t("engine.semigroup.hilbert_no",
                                 why=", ".join(hb["why_not"][:3]) or "-")
        else:
            detail += " -- " + t("engine.semigroup.hilbert_unknown")

    timed = any(e.get("why_unknown") == "time" for e in out["points"].values())
    if timed:
        # What WAS decided travels in the certificate; the run says it stopped.
        return Result("semigroup", Status.TIMEOUT, Verdict.INCONCLUSIVE,
                      ENGINE_SEMIGROUP, ms, cert,
                      detail=t("engine.semigroup.timeout") + " " + detail, meta=meta)
    return Result(
        "semigroup", Status.UNSAT, Verdict.PROVED, ENGINE_SEMIGROUP, ms, cert,
        detail=detail, meta=meta)


@honours_timeout("cone", ENGINE_TORIC)
def toric_cone(spec, limits: Limits | None = None,
               spec_path: str = "") -> Result:
    """The local data of a cone: primitivity, multiplicity, height,
    discrepancy."""
    from ..certificate import toric_cone_certificate
    from ..toric import NotToric, certify

    t0 = time.perf_counter()
    try:
        out = certify(spec)
    except NotToric as e:
        return Result("cone", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_TORIC, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    cert = toric_cone_certificate(out, title=spec.title).stamp(
        spec_path or None)
    return Result(
        "cone", Status.UNSAT, Verdict.PROVED, ENGINE_TORIC, ms, cert,
        detail=t("engine.toric.proved", n=len(out["order"]),
                 dim=out["dimension"],
                 mult=out["multiplicity"] if out["multiplicity"] is not None
                      else t("engine.toric.no_multiplicity"),
                 where=out["multiplicity_in"],
                 height="yes" if out["height_one"] else "no"),
        meta={"multiplicity": out["multiplicity"],
              "multiplicity_in": out["multiplicity_in"],
              "regular": out["regular"], "height_one": out["height_one"],
              "crepant": out["crepant"],
              "height_functional": out["height_functional"],
              "discrepancies": out["discrepancies"]})


def variable_range(spec, var, limits: Limits | None = None,
                   spec_path: str = "") -> Result:
    """How far a variable may go over the regime, with a dual at each end."""
    from ..certificate import range_certificate
    from ..rangebound import NotRangeable, bounds_of

    t0 = time.perf_counter()
    try:
        out = bounds_of(spec, var, limits)
    except NotRangeable as e:
        return Result("range", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_RANGE, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    cert = range_certificate(out, title=spec.title).stamp(spec_path or None)

    if out["empty"]:
        # Not a range and not a failure: the regime has no points, which is
        # the answer `check --hypotheses-only` gives with a minimal clash.
        return Result(
            "range", Status.UNSAT, Verdict.PROVED, ENGINE_RANGE, ms, cert,
            detail=t("engine.varrange.empty", var=var),
            meta={"empty": True, "interval": out["interval"]})

    return Result(
        "range", Status.SAT, Verdict.SATISFIABLE, ENGINE_RANGE, ms, cert,
        detail=t("engine.varrange.found", var=var, interval=out["interval"]),
        meta={"empty": False, "interval": out["interval"],
              "lower": out["lower"]["bound"], "upper": out["upper"]["bound"]})


@honours_timeout("cycle", ENGINE_CYCLE)
def dependency_cycle(spec, limits: Limits | None = None,
                     spec_path: str = "") -> Result:
    """Compose the declared growth classes around the chain and close it."""
    from ..certificate import dependency_cycle_certificate
    from ..cycles import NotCyclic, certify

    t0 = time.perf_counter()
    try:
        out = certify(spec)
    except NotCyclic as e:
        return Result("cycle", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_CYCLE, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    cert = dependency_cycle_certificate(out, title=spec.title).stamp(
        spec_path or None)
    arrow = " -> ".join(out["cycle"])

    if out["empty"]:
        return Result(
            "cycle", Status.UNSAT, Verdict.PROVED, ENGINE_CYCLE, ms, cert,
            detail=t("engine.cycle.empty", cycle=arrow,
                     param=out["parameter"]),
            meta={"empty": True, "cycle": out["cycle"]})

    # Never "there is no cycle": only that composing these classes did not
    # refute the closing constraint.
    return Result(
        "cycle", Status.SAT, Verdict.SATISFIABLE, ENGINE_CYCLE, ms, cert,
        detail=t("engine.cycle.open", cycle=arrow, why=out.get("why") or "-"),
        meta={"empty": False, "cycle": out["cycle"], "why": out.get("why")})


def lean_binding(spec, limits: Limits | None = None,
                 spec_path: str = "") -> Result:
    """Does the declaration provide what the certificate assumed?"""
    from ..binding import NotBindable, certify
    from ..certificate import lean_binding_certificate

    t0 = time.perf_counter()
    try:
        out = certify(spec, limits)
    except NotBindable as e:
        return Result("bind", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_BIND, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    cert = lean_binding_certificate(out, title=spec.title).stamp(
        spec_path or None)

    if out.get("mode") == "states":
        lean = out.get("lean") or {}
        return Result(
            "bind", Status.UNSAT if out["covers"] else Status.SAT,
            Verdict.PROVED if out["covers"] else Verdict.REFUTED, ENGINE_BIND,
            ms, cert,
            detail=t("engine.bind.states" if out["covers"] else "engine.bind.states_not",
                     decl=out["declaration"] or "-",
                     kind=out.get("certificate_kind") or "?",
                     why=("; ".join(lean.get("errors") or [])[:200] or
                          t("engine.bind.no_export") if not lean.get("compared_with_export")
                          else "")),
            meta={"covers": out["covers"], "declaration": out["declaration"],
                  "correspondence": lean.get("correspondence"),
                  "elaborated_type": lean.get("elaborated_type"),
                  "axioms": lean.get("axioms")})

    if out["covers"]:
        return Result(
            "bind", Status.UNSAT, Verdict.PROVED, ENGINE_BIND, ms, cert,
            detail=t("engine.bind.covers", decl=out["declaration"] or "-",
                     name=out["discharges"]),
            meta={"covers": True, "declaration": out["declaration"]})

    return Result(
        "bind", Status.SAT, Verdict.REFUTED, ENGINE_BIND, ms, cert,
        detail=t("engine.bind.gap", decl=out["declaration"] or "-",
                 name=out["discharges"]),
        meta={"covers": False, "declaration": out["declaration"]})


def integer_matrix(spec, limits: Limits | None = None,
                   spec_path: str = "") -> Result:
    """rank, determinant, Hermite or Smith, exactly, with the transforms --
    or, for a symmetric rational matrix, its inertia."""
    from ..lattice import NotAnIntegerMatrix, analyse, parse, shape

    if spec.question in ("inertia", "psd"):
        return symmetric_inertia(spec, limits, spec_path)

    t0 = time.perf_counter()
    try:
        source = spec.matrix
        if isinstance(source, (str, bytes)) or hasattr(source, "__fspath__"):
            # A path, not a matrix: the data came from the other side of the
            # boundary and was written by whatever holds the real object.
            from ..interchange import load

            source = load(source)["entries"]
        elif isinstance(source, dict) and "entries" in source:
            source = source["entries"]
        A = parse(source)
        if spec.rows is not None:
            A = [A[i] for i in spec.rows]
        if spec.cols is not None:
            A = [[row[j] for j in spec.cols] for row in A]
        if not A or not A[0]:
            raise NotAnIntegerMatrix(t("lattice.empty", name="submatrix"))
        out = analyse(A, spec.question)
    except (NotAnIntegerMatrix, IndexError) as e:
        return Result("matrix", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_LATTICE, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    n, m = shape(A)
    payload = {k: v for k, v in out.items() if k != "question"}
    # The number the other side of the boundary computes over its own copy.
    # `matrix` certifies the matrix it was GIVEN; this is what lets somebody
    # establish, independently, that it was the right one.
    from ..interchange import describe, fingerprint

    payload["fingerprint"] = str(fingerprint(A))
    payload["fingerprint_recipe"] = describe()
    cert = integer_matrix_certificate(
        question=out["question"], matrix=A, result=payload,
        title=spec.title).stamp(spec_path or None)

    if spec.question in ("det", "determinant"):
        detail = t("engine.lattice.det", d=out["det"], n=n)
    elif spec.question == "rank":
        detail = t("engine.lattice.rank", r=out["rank"], n=n, m=m)
    elif spec.question == "smith":
        detail = t("engine.lattice.smith", r=out["rank"],
                   values=", ".join(map(str, out["invariants"])) or "-")
    else:
        detail = t("engine.lattice.hermite", r=out["rank"], n=n, m=m)

    return Result("matrix", Status.UNSAT, Verdict.PROVED, ENGINE_LATTICE, ms,
                  cert, detail=detail,
                  meta={"rank": out["rank"], "determinant": out.get("det"),
                        "rows": n, "cols": m,
                        "invariants": out.get("invariants")})


@honours_timeout("matrix", ENGINE_LATTICE)
def symmetric_inertia(spec, limits: Limits | None = None,
                      spec_path: str = "") -> Result:
    """The inertia of a symmetric rational matrix, by a congruence `S A S^T =
    D` carried with `S`'s inverse. `question="psd"` asks the yes-or-no
    version: PROVED with the congruence, REFUTED with a vector `x` where
    `x^T A x < 0`."""
    from .. import inertia as inr
    from ..certificate import symmetric_inertia_certificate

    t0 = time.perf_counter()
    try:
        rows = spec.matrix
        if isinstance(rows, dict) and "entries" in rows:
            rows = rows["entries"]
        A = inr.parse(rows)
        if spec.rows is not None or spec.cols is not None:
            # A principal submatrix, the only kind that stays symmetric: the
            # same indices for the rows and the columns.
            idx = spec.rows if spec.rows is not None else spec.cols
            if spec.cols is not None and list(spec.cols) != list(idx):
                raise inr.NotSymmetric(t("inertia.principal_only"))
            A = [[A[i][j] for j in idx] for i in idx]
        out = inr.inertia(A)
    except (inr.NotSymmetric, IndexError) as e:
        return Result("matrix", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_LATTICE, 0.0, None, detail=str(e))
    ms = (time.perf_counter() - t0) * 1000

    cert = symmetric_inertia_certificate(
        question=spec.question, matrix=out["matrix"], S=out["S"],
        S_inv=out["S_inv"], D=out["D"], witness=out["witness"],
        title=spec.title).stamp(spec_path or None)
    n = len(out["D"])
    meta = {"n_plus": out["n_plus"], "n_minus": out["n_minus"],
            "n_zero": out["n_zero"], "rank": out["rank"], "psd": out["psd"],
            "pd": out["pd"], "rows": n, "cols": n}
    if spec.question == "psd" and not out["psd"]:
        value = str(inr.quadratic(out["matrix"], out["witness"]))
        return Result("matrix", Status.SAT, Verdict.REFUTED, ENGINE_LATTICE,
                      ms, cert, detail=t("engine.inertia.not_psd", value=value),
                      meta=meta)
    key = ("engine.inertia.psd" if spec.question == "psd"
           else "engine.inertia.counts")
    return Result("matrix", Status.UNSAT, Verdict.PROVED, ENGINE_LATTICE, ms,
                  cert, detail=t(key, plus=out["n_plus"], minus=out["n_minus"],
                                 zero=out["n_zero"], n=n,
                                 pd=t("engine.inertia.pd") if out["pd"] else ""),
                  meta=meta)


@honours_timeout("reduce", ENGINE_PARAM)
def reduce_symmetry(spec, limits: Limits | None = None,
                    spec_path: str = "") -> Result:
    """Check the group, then quotient the program by its orbits."""
    from ..symmetry import NotSymmetric, certify
    from ..tree import system_of

    t0 = time.perf_counter()
    lp = spec.lp.to_lp() if hasattr(spec.lp, "to_lp") else spec.lp
    try:
        out = certify(lp, spec.generators)
    except NotSymmetric as e:
        return Result("reduce", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    cert = symmetry_reduction_certificate(
        sense=lp.sense, generators=out["generators"], orbits=out["orbits"],
        system=system_of(lp), quotient=system_of(out["quotient"]),
        title=spec.title,
    ).stamp(spec_path or None)

    return Result("reduce", Status.UNSAT, Verdict.PROVED, ENGINE_PARAM, ms,
                  cert,
                  detail=t("engine.symmetry.proved",
                           v=out["variables"], o=out["reduced_variables"],
                           r=out["rows"], rr=out["reduced_rows"]),
                  meta={"variables": out["variables"],
                        "orbits": out["reduced_variables"],
                        "rows": out["rows"],
                        "reduced_rows": out["reduced_rows"]})


@honours_timeout("ratio", ENGINE_PARAM)
def ratio(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """A rational-function inequality, for every parameter at once, no solver."""
    from ..ratio import NotARatio, certify

    t0 = time.perf_counter()
    try:
        out = certify(spec)
    except NotARatio as e:
        return Result("ratio", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    floor = ", ".join("{} >= {}".format(k, v)
                      for k, v in spec.parameters.items())
    ln, ld = out["left"]
    rn, rd = out["right"]

    def show(num, den):
        return str(num) or "0" if str(den) == "1"             else "({}) / ({})".format(str(num) or "0", str(den))

    if not out["ok"]:
        if not (out["left_positive"] and out["right_positive"]):
            which = ", ".join(x for x, ok in ((str(ld), out["left_positive"]),
                                              (str(rd), out["right_positive"]))
                              if not ok)
            detail = t("engine.ratio.denominator", which=which)
        else:
            detail = t("engine.ratio.not_shown", floor=floor,
                       difference=str(out["difference"]) or "0")
        return Result("ratio", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, ms, None, detail=detail,
                      meta={"difference": str(out["difference"]) or "0"})

    cert = ratio_bound_certificate(
        parameters=dict(spec.parameters),
        left=[ln.serialize(), ld.serialize()],
        right=[rn.serialize(), rd.serialize()],
        relation=spec.relation, difference=out["difference"].serialize(),
        region=out["region"] or None, title=spec.title,
    ).stamp(spec_path or None)

    return Result("ratio", Status.UNSAT, Verdict.PROVED, ENGINE_PARAM, ms,
                  cert,
                  detail=t("engine.ratio.proved", floor=floor,
                           left=show(ln, ld), rel=spec.relation,
                           right=show(rn, rd)),
                  meta={"difference": str(out["difference"]) or "0",
                        "floor": floor})


def family_max(spec, limits: Limits | None = None,
               spec_path: str = "") -> Result:
    """The largest of a finite family of linear programs, and why nothing beats it."""
    from ..family import NotAFamily, certify

    t0 = time.perf_counter()
    try:
        out = certify(spec, limits)
    except NotAFamily as e:
        return Result("family", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    cert = family_extremum_certificate(
        value=str(out["value"]), argmax=out["argmax"], primal=out["primal"],
        dual=out["dual"], bounds=out["bounds"], ids=out["ids"],
        count=out["count"], title=spec.title,
    ).stamp(spec_path or None)

    return Result("family", Status.SAT, Verdict.SATISFIABLE, ENGINE_PARAM, ms,
                  cert,
                  detail=t("engine.family.proved", value=str(out["value"]),
                           argmax=out["argmax"], n=out["count"]),
                  meta={"value": str(out["value"]), "argmax": out["argmax"],
                        "items": out["count"]})


def exists(spec, limits: Limits | None = None, spec_path: str = "",
           backend: str = "internal", max_parts=None) -> Result:
    """Does a cover exist at all? And when it does not, the refutation.

    Two answers, two certificates, and neither of them trusts the solver. A
    model is handed to `cover`'s own verifier, which checks it by counting; a
    refutation is a DRAT proof, checked by unit propagation.
    """
    from ..existence import NotEncodable, encode
    from . import sat

    t0 = time.perf_counter()
    candidates = spec.candidates if spec.candidates is not None else spec.parts
    if candidates is None:
        return Result("exists", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, 0.0, None,
                      detail=t("engine.exists.no_candidates"))
    universe = [u for u in spec.universe]
    # An EMPTY UNIVERSE has a cover, and it is the empty family. `cover`
    # certifies exactly that -- "0 parts, every one of the 0 elements in
    # exactly one" -- while `exists` refused the same spec as having "no
    # content": two commands, one object, one certifying and one declining.
    #
    # The refusal was the vacuity reflex misapplied. Vacuity matters when a
    # hypothesis set is contradictory, because the proof is then about
    # nothing; here the question has an answer and a witness. So it is
    # answered, and the warning says what it does not establish.
    if not universe:
        from ..certificate import cover_certificate

        cert = cover_certificate(
            universe=[], parts=[], exact=spec.exact, cliques=spec.cliques,
            multiplicities={}, part_report=None, max_size=spec.max_size,
            title=spec.title,
        ).stamp(spec_path or None)
        return Result(
            "exists", Status.SAT, Verdict.PROVED, ENGINE_COVER,
            (time.perf_counter() - t0) * 1000, cert,
            detail=t("engine.exists.empty_universe"),
            meta={"universe": 0, "candidates": 0, "vacuous": True})

    if spec.cliques:
        # Vertex sets, so the parts are the edges they span -- the same
        # reading `cover --cliques` uses, and the reason a triangle is three
        # edges here rather than three vertices.
        from ..cover import clique_parts

        candidates, _report = clique_parts(universe, candidates, spec.max_size)

    try:
        cnf, parts = encode(universe, candidates, exact=spec.exact,
                            max_parts=max_parts, title=spec.title)
    except NotEncodable as e:
        return Result("exists", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COVER, 0.0, None, detail=str(e))

    got = sat.cases(cnf, limits, backend=backend)
    ms = (time.perf_counter() - t0) * 1000
    meta = {"universe": len(universe), "candidates": len(parts),
            "vars": cnf.nvars, "clauses": len(cnf.clauses),
            "exact": bool(spec.exact)}
    if max_parts is not None:
        meta["max_parts"] = max_parts

    if got.verdict is Verdict.INCONCLUSIVE:
        if got.meta.get("hints"):
            meta["hints"] = list(got.meta["hints"])
        return Result("exists", got.status, Verdict.INCONCLUSIVE, got.engine,
                      ms, None, detail=got.detail, meta=meta)

    if got.verdict is Verdict.SATISFIABLE:
        # The solver's model is a SUGGESTION. What is certified is the cover
        # it names, checked by counting -- the same verifier a hand-written
        # cover goes through.
        chosen = [parts[i] for i in _chosen(cnf, got)]
        from ..spec import CoverSpec

        found = cover(CoverSpec(universe=universe, parts=chosen,
                                exact=spec.exact, title=spec.title),
                      limits, spec_path)
        return Result("exists", Status.SAT, Verdict.SATISFIABLE,
                      found.engine, ms, found.certificate,
                      detail=t("engine.exists.found", n=len(chosen),
                               total=len(parts)),
                      meta={**meta, "parts": len(chosen)})

    # No cover exists over these candidates, and the DRAT proof says so.
    return Result("exists", Status.UNSAT, Verdict.PROVED, got.engine, ms,
                  got.certificate,
                  detail=t("engine.exists.none" if spec.exact
                           else "engine.exists.none_atleast",
                           n=len(parts), universe=len(universe)),
                  meta={**meta, **got.meta})


def _chosen(cnf, got) -> list:
    """Which candidate indices the model selected."""
    payload = got.certificate.payload if got.certificate else {}
    out = []
    for v in payload.get("true_vars") or []:
        name = cnf.name_of(v)
        if name.startswith("part_"):
            out.append(int(name[5:]))
    return sorted(out)


@honours_timeout("peak", ENGINE_PARAM)
def peak(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """The best integer choice, for every parameter value at once."""
    from ..peak import NotAPeak, certify

    t0 = time.perf_counter()
    try:
        out = certify(spec)
    except NotAPeak as e:
        return Result("peak", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, 0.0, None, detail=str(e))

    ms = (time.perf_counter() - t0) * 1000
    floor = ", ".join("{} >= {}".format(k, v)
                      for k, v in spec.parameters.items())

    if not out["ok"]:
        # Each failure is its own sentence, because they mean different
        # things: a convex objective has no peak to find, a fractional
        # maximiser is not a point, and a failed step test is this route
        # coming up short rather than the claim being false.
        if not out["concave"]:
            detail = t("engine.peak.not_concave", lead=str(out["A"]) or "0")
        elif not out["integral"]:
            detail = t("engine.peak.fractional",
                       coefs=", ".join(out["fractional"][:4]))
        else:
            detail = t("engine.peak.not_shown", floor=floor,
                       slope=str(out["slope"]) or "0")
        return Result("peak", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, ms, None, detail=detail,
                      meta={"slope": str(out["slope"]) or "0"})

    cert = integer_peak_certificate(
        parameters=dict(spec.parameters), variable=spec.variable,
        objective=spec.objective.serialize(),
        argmax=out["argmax"].serialize(),
        value=out["value"].serialize(),
        region=out["region"] or None, title=spec.title,
    ).stamp(spec_path or None)

    return Result("peak", Status.UNSAT, Verdict.PROVED, ENGINE_PARAM, ms, cert,
                  # With no parameters there is nothing to quantify over,
                  # and "for all , ..." was what that read like.
                  detail=t("engine.peak.proved" if floor else
                           "engine.peak.proved_none", value=str(out["value"]) or "0",
                           argmax=str(out["argmax"]) or "0", floor=floor),
                  meta={"value": str(out["value"]) or "0",
                        "argmax": str(out["argmax"]) or "0",
                        "floor": floor})


@honours_timeout("parametric", ENGINE_PARAM)
def parametric(spec, limits: Limits | None = None,
               spec_path: str = "") -> Result:
    """`opt(p) <= b(p).y` for every p at or above the floor, or why not."""
    from ..linarith import NotPolynomial
    from ..parametric import NotParametric, certify

    t0 = time.perf_counter()

    # Two shapes: a packing (max, `<=`, bounded from above) and a cover (min,
    # `>=`, bounded from below). Mixing the rows of one into the other is a
    # modelling mistake, not a harder problem, so it is named rather than run.
    if spec.sense not in ("max", "min"):
        return Result("parametric", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, 0.0, None,
                      detail=t("engine.param.max_only", sense=spec.sense))
    want = "<=" if spec.sense == "max" else ">="
    # A primal only has to be FEASIBLE, so any sense is fine there; with a
    # dual, an equality row is fine too -- its dual simply has no sign.
    allowed = ({"<=", ">=", "=="} if getattr(spec, "primal", None) is not None
               or getattr(spec, "pieces", None) is not None
               else {want, "=="})
    bad_sense = [n for n, _, sense, _ in spec.constraints
                 if sense not in allowed]
    if bad_sense:
        return Result("parametric", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, 0.0, None,
                      detail=t("engine.param.le_only", sense=spec.sense,
                               want=want,
                               names=", ".join(map(str, bad_sense[:4]))))
    if getattr(spec, "pieces", None) is not None:
        return _parametric_family(spec, t0, spec_path)
    from ..why import Phases

    phases = Phases()
    try:
        with phases("search"):
            out = certify(spec)
    except (NotParametric, NotPolynomial) as e:
        return Result("parametric", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, 0.0, None, detail=str(e))
    if out.get("witness") == "pieces":
        return _parametric_pieces(spec, out, t0, spec_path)

    ms = (time.perf_counter() - t0) * 1000
    floor = ", ".join("{} >= {}".format(k, v)
                      for k, v in spec.parameters.items())
    if out.get("box"):
        floor = ", ".join("{} in [{}, {}]".format(n, lo, hi)
                          for n, (lo, hi) in out["box"].items())

    if not out["ok"]:
        # No certificate. The shift is sufficient and not necessary, so a
        # failure is "not established by this route" and never "false" -- and
        # emitting a certificate for it would be the overclaim this whole
        # project exists to avoid.
        if out["negative_dual"] and out.get("witness") == "primal":
            detail = t("engine.param.primal_negative",
                       names=", ".join(map(str, out["negative_dual"][:4])))
        elif out.get("witness") == "primal":
            detail = t("engine.param.primal_infeasible",
                       names=", ".join(out["failed"][:4]), floor=floor)
        elif out["negative_dual"]:
            detail = t("engine.param.negative",
                       names=", ".join(map(str, out["negative_dual"][:4])))
        else:
            detail = t("engine.param.not_shown_box" if out.get("box")
                       else "engine.param.not_shown",
                       names=", ".join(out["failed"][:4]), floor=floor)
        diag = out.get("diagnosis") or []
        if diag:
            detail = detail.rstrip()
            detail += ("" if detail.endswith(".") else ".") + " " +                 _where_text(diag[0])
        # A corner where the residual is NEGATIVE is a point where this
        # witness fails; otherwise only a coefficient is.
        # At a CORNER the coefficient is the value there: with no region to
        # exclude the vertex, the residual is negative at that point.
        at_point = not getattr(spec, "region", None) and any(
            (d or {}).get("corner") for d in diag)
        return phases.into(Result(
            "parametric", Status.UNKNOWN_SOLVER,
            Verdict.INCONCLUSIVE, ENGINE_PARAM, ms, None,
            detail=detail,
            meta={"failed_columns": out["failed"], "diagnosis": diag,
                  "why": "negative_point" if at_point
                  else "negative_coefficient"}))

    cert = parametric_bound_certificate(
        parameters=dict(spec.parameters),
        variables=out["variables"],
        objective={v: _ser(spec, c) for v, c in spec.objective.items()},
        constraints=[[str(n), {v: _ser(spec, c) for v, c in row.items()},
                      sense, _ser(spec, rhs)]
                     for n, row, sense, rhs in spec.constraints],
        dual=_dual_texts(spec, out),
        # Only when it says something the readable form cannot: a dual of pure
        # rationals is exactly what `dual` already holds, and a second copy of
        # it would be a field nothing checks.
        dual_poly=_dual_polys(spec, out),
        box=out.get("box"),
        box_trees=out.get("box_trees"),
        free=out.get("free") or None,
        claim=out.get("claim"),
        primal=out.get("primal"),
        sense=out["sense"],
        region=out["region"] or None,
        bound=out["bound"].serialize(),
        rows=out["rows"],
        title=spec.title,
    ).stamp(spec_path or None)

    if out.get("witness") == "primal":
        key = ("engine.param.primal_min" if out["sense"] == "min"
               else "engine.param.primal_max")
    else:
        key = "engine.param.proved_min" if out["sense"] == "min" \
            else "engine.param.proved"
    detail = t(key, bound=str(out["bound"]) or "0", floor=floor)
    status, verdict = Status.UNSAT, Verdict.PROVED
    if out.get("claim") is not None:
        c = out["claim"]
        if c["holds"]:
            detail += " -- " + t("engine.param.claim_holds",
                                 relation=c["relation"], target=str(
                                     _poly_text(spec, c["target"])))
        else:
            # The bound is certified; the CLAIM is not shown, and a bound that
            # falls short of what was asked is not the thing that was asked.
            status, verdict = Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE
            detail += " -- " + t("engine.param.claim_not_shown",
                                 relation=c["relation"], target=str(
                                     _poly_text(spec, c["target"])))
    return Result("parametric", status, verdict, ENGINE_PARAM,
                  ms, cert,
                  detail=detail,
                  meta={"bound": str(out["bound"]), "floor": floor,
                        "sense": out["sense"],
                        "columns": len(out["variables"])})


def _parametric_family(spec, t0, spec_path):
    """FEASIBLE on the whole box: a family of bases, each piece checked and
    the pieces covering the box (`certo.pfamily`)."""
    from ..certificate import parametric_family_certificate
    from ..linarith import NotPolynomial
    from ..pfamily import NotAFamily, certify_family
    from ..why import Phases

    phases = Phases()
    try:
        with phases("search"):
            out = certify_family(spec)
    except (NotAFamily, NotPolynomial, ValueError, TypeError) as e:
        return Result("parametric", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, (time.perf_counter() - t0) * 1000, None,
                      detail=t("pfamily.refused", why=str(e)))
    box = ", ".join("{} in [{}, {}]".format(n, lo, hi)
                    for n, (lo, hi) in out["box"].items())
    if not out["ok"]:
        i, label, hint = out["failed"][0]
        where = ""
        if hint and hint.get("point"):
            where = " " + t("pfamily.where", point=", ".join(
                "{} = {}".format(n, v) for n, v in hint["point"].items()))
        at_point = bool(hint and hint.get("corner")
                        and not getattr(spec, "region", None)
                        and not (spec.pieces[i] or {}).get("region"))
        return phases.into(Result(
            "parametric", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
            ENGINE_PARAM, (time.perf_counter() - t0) * 1000, None,
            detail=t("pfamily.failed", n=len(out["failed"]), i=i, what=label,
                     box=box) + ("." + where if where else ""),
            meta={"failed": [{"piece": a, "check": b} for a, b, _h in out["failed"]],
                  "why": "negative_point" if at_point else "negative_coefficient"}))
    with phases("extraction"):
        cert = parametric_family_certificate(
            parameters=list(spec.parameters), box=out["box"], sense=out["sense"],
            objective=out["objective"], constraints=out["constraints"],
            free=out["free"], region=out["region"] or None, claim=out["claim"],
            pieces=out["pieces"], cover=out["cover"], title=spec.title,
        ).stamp(spec_path or None)
    frontiers = _count_frontiers(out["cover"])
    detail = t("pfamily.proved", n=len(out["pieces"]), box=box, frontiers=frontiers)
    if out["claim"] is not None:
        detail += " -- " + t("pfamily.claim", relation=">=" if out["sense"] == "max"
                             else "<=", target=str(_poly_text(spec, out["claim"])))
    return phases.into(Result(
        "parametric", Status.SAT, Verdict.PROVED, ENGINE_PARAM,
        (time.perf_counter() - t0) * 1000, cert, detail=detail,
        meta={"pieces": len(out["pieces"]), "frontiers": frontiers,
              "bases": [p.get("basis") for p in out["pieces"]]}))


def _count_frontiers(node) -> int:
    if isinstance(node, list):
        return _count_frontiers(node[1]) + _count_frontiers(node[2])
    if isinstance(node, dict) and "frontier" in node:
        return 1 + _count_frontiers(node["pos"]) + _count_frontiers(node["neg"])
    return 0


def _parametric_pieces(spec, out, t0, spec_path):
    """One dual per box: a certificate whose pieces tile the box."""
    from ..certificate import parametric_bound_certificate

    ms = (time.perf_counter() - t0) * 1000
    floor = ", ".join("{} in [{}, {}]".format(n, lo, hi)
                      for n, (lo, hi) in out["box"].items())
    if not out["ok"]:
        return Result("parametric", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                      ENGINE_PARAM, ms, None,
                      detail=t("engine.param.pieces_failed",
                               n=len(out["failed_boxes"]),
                               boxes="; ".join(
                                   ", ".join("{} in [{}, {}]".format(k, a, b)
                                             for k, (a, b) in fb.items())
                                   for fb in out["failed_boxes"][:3])),
                      meta={"failed_boxes": out["failed_boxes"]})
    pieces = []
    for b, piece in out["pieces"]:
        pieces.append({
            "box": {n: [str(lo), str(hi)] for n, (lo, hi) in b.items()},
            "dual": _dual_texts(spec, piece),
            "dual_poly": _dual_polys(spec, piece),
            "bound": piece["bound"].serialize(),
            "box_trees": piece.get("box_trees") or {},
            "claim": piece.get("claim"),
        })
    cert = parametric_bound_certificate(
        parameters=dict(spec.parameters), variables=out["variables"],
        objective={v: _ser(spec, c) for v, c in spec.objective.items()},
        constraints=[[str(n), {v: _ser(spec, c) for v, c in row.items()},
                      sense, _ser(spec, rhs)]
                     for n, row, sense, rhs in spec.constraints],
        dual={}, bound=(out["claim"]["target"] if out["claim"] else {}),
        rows=[], title=spec.title, sense=out["sense"],
        free=out.get("free") or None, claim=out.get("claim"),
        box=out["box"], pieces=pieces, split=out["split"],
    ).stamp(spec_path or None)
    if out["claim"]:
        key = ("engine.param.pieces_claim_min" if out["sense"] == "min"
               else "engine.param.pieces_claim")
        detail = t(key, floor=floor, n=len(pieces),
                   target=str(_poly_text(spec, out["claim"]["target"])))
    else:
        detail = t("engine.param.pieces", floor=floor, n=len(pieces))
    return Result("parametric", Status.UNSAT, Verdict.PROVED, ENGINE_PARAM,
                  ms, cert, detail=detail,
                  meta={"pieces": len(pieces), "floor": floor,
                        "sense": out["sense"]})


def _dual_texts(spec, out):
    from ..parametric import dual_text
    from ..polynomials import Poly

    if out.get("found_dual") is not None:
        ring = tuple(spec.parameters)
        return {n: dual_text(Poly.parse(ring, v))
                for n, v in out["found_dual"].items()}
    if not isinstance(spec.dual, dict):
        return {}
    return {str(n): _dual_str(spec, v) for n, v in spec.dual.items()}


def _dual_polys(spec, out):
    if out.get("found_dual") is not None:
        return dict(out["found_dual"])
    if isinstance(spec.dual, dict) and out["polynomial_dual"]:
        return {str(n): _ser(spec, v) for n, v in spec.dual.items()}
    return None


def _poly_text(spec, serialized):
    from ..polynomials import Poly

    return Poly.parse(tuple(spec.parameters), serialized)


def _dual_str(spec, v):
    """The dual entry as a human reads it: a rational, or a polynomial.

    A constant handed over as a bare `Fraction` prints exactly as it always
    has, so certificates from the packing shape are unchanged.
    """
    from ..parametric import dual_text
    from ..polynomials import Poly

    return dual_text(v) if isinstance(v, Poly) else str(v)


def _ser(spec, coef):
    """A coefficient as a serialised Poly over the parameter ring."""
    from ..polynomials import Poly

    ring = tuple(spec.parameters)
    if isinstance(coef, Poly):
        return coef.serialize()
    if isinstance(coef, (int, float)) or hasattr(coef, "numerator"):
        return Poly.const(ring, coef).serialize()
    return Poly.from_z3(coef, ring).serialize()


def eliminate(spec, limits: Limits | None = None,
              spec_path: str = "") -> Result:
    """Get rid of one variable, and say what has to hold without it."""
    from ..linarith import NotPolynomial
    from ..resultants import NotEliminable, eliminate as _elim

    lim = limits or Limits()
    t0 = time.perf_counter()
    variables = tuple(spec.variables)

    if len(spec.equations) != 2:
        return Result("eliminate", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_ELIM, 0.0, None,
                      detail=t("engine.eliminate.two_only",
                               n=len(spec.equations)))
    try:
        f, g = (_poly(e, variables) for e in spec.equations)
    except NotPolynomial as e:
        return Result("eliminate", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_ELIM, 0.0, None,
                      detail=t("engine.ideal.not_polynomial", detail=str(e)))

    try:
        out = _elim(f, g, spec.eliminate)
    except NotEliminable as e:
        return Result("eliminate", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_ELIM, 0.0, None, detail=str(e))
    except Budget as e:
        return Result("eliminate", Status.RESOURCE_EXHAUSTED,
                      Verdict.INCONCLUSIVE, ENGINE_ELIM, 0.0, None,
                      detail=str(e))

    res = out["resultant"]
    ms = (time.perf_counter() - t0) * 1000
    cert = resultant_certificate(
        variables=variables, eliminated=spec.eliminate,
        f=f.serialize(), g=g.serialize(), resultant=res.serialize(),
        A=out["A"].serialize(), B=out["B"].serialize(),
        deg_f=out["deg_f"], deg_g=out["deg_g"],
        lead_f=out["lead_f"].serialize(), lead_g=out["lead_g"].serialize(),
        lead_f_constant=out["lead_f_constant"],
        lead_g_constant=out["lead_g_constant"],
        title=spec.title,
    ).stamp(spec_path or None)

    meta = {"resultant": str(res) or "0",
            "degrees": "{} and {} in {}".format(out["deg_f"], out["deg_g"],
                                                spec.eliminate)}

    # A non-zero CONSTANT resultant is conclusive in the useful direction:
    # no common root, for any values of anything, over any extension field.
    if out["constant"] and res:
        return Result("eliminate", Status.UNSAT, Verdict.REFUTED, ENGINE_ELIM,
                      ms, cert,
                      detail=t("engine.eliminate.never", var=spec.eliminate,
                               value=str(res)),
                      meta=dict(meta, case="no_common_root"))

    if out["identically_zero"]:
        return Result("eliminate", Status.SAT, Verdict.SATISFIABLE,
                      ENGINE_ELIM, ms, cert,
                      detail=t("engine.eliminate.always", var=spec.eliminate),
                      meta=dict(meta, case="common_factor"))

    return Result("eliminate", Status.SAT, Verdict.SATISFIABLE, ENGINE_ELIM,
                  ms, cert,
                  detail=t("engine.eliminate.condition", var=spec.eliminate,
                           res=str(res)),
                  meta=dict(meta, case="condition"))


def ideal_polynomials(spec, variables, clear=None):
    """`(equations, claim, nonzero, cleared)` as polynomials, the way `ideal`
    reads an `IdealSpec` -- denominators cleared when the spec asks, each
    non-constant one recorded as `(equation index or "claim", D)` and added
    to `nonzero`. Shared with the obligation check, which must read a spec
    exactly as the engine did."""
    from ..polynomials import rational_function

    if clear is None:
        clear = getattr(spec, "clear_denominators", False)
    cleared = []

    def take(e, what):
        if clear and not isinstance(e, Poly):
            n, d = rational_function(e, variables)
            if d.degree > 0:
                cleared.append((what, d))
            return n
        return _poly(e, variables)

    gs = [take(e, i) for i, e in enumerate(spec.equations)]
    claim = None if spec.claim is None else take(spec.claim, "claim")
    nonzero = [_poly(e, variables) for e in (getattr(spec, "nonzero", None) or [])]
    for _what, d in cleared:
        if d not in nonzero:
            nonzero.append(d)
    return gs, claim, nonzero, cleared


def ideal(spec, limits: Limits | None = None, spec_path: str = "",
          progress=None, eliminate_linear=None,
          clear_denominators=None) -> Result:
    """`_ideal`, and a word when the claim is the ZERO polynomial before any
    cofactor: true, and certified, and very likely not what was meant -- a
    user's loop variable had shadowed the expression and an artificial zero
    was certified. Said, never refused: some identities are meant."""
    res = _ideal(spec, limits, spec_path, progress, eliminate_linear,
                 clear_denominators)
    try:
        from ..linarith import NotPolynomial

        variables = tuple(spec.variables)
        _gs, claim, _nz, _cl = ideal_polynomials(
            spec, variables, clear_denominators or getattr(spec, "clear_denominators", False))
        if claim is not None and not claim.terms:
            res.meta.setdefault("hints", []).append(t("engine.ideal.claim_zero"))
    except (NotPolynomial, ValueError, TypeError, KeyError):
        pass
    return res


def _ideal(spec, limits: Limits | None = None, spec_path: str = "",
           progress=None, eliminate_linear=None,
           clear_denominators=None) -> Result:
    """Membership in a polynomial ideal, with the cofactors as certificate.

    `progress`, a callable, receives at most one event a second during the
    search -- pairs done and pending, basis size, the largest term count,
    elapsed seconds -- and never an expression. `eliminate_linear` (or the
    spec's field) substitutes linear definitions first and lifts back;
    `clear_denominators` (or the spec's field) reads `/` as a fraction and
    certifies its numerator, recording the denominator as non-zero."""
    from ..linarith import NotPolynomial

    lim = limits or Limits()
    t0 = time.perf_counter()
    variables = tuple(spec.variables)

    try:
        gs, claim, nonzero, cleared = ideal_polynomials(spec, variables,
                                                        clear_denominators)
    except NotPolynomial as e:
        asked = clear_denominators or getattr(spec, "clear_denominators", False)
        hint = "" if asked else " " + t("engine.ideal.clear_hint")
        return Result("ideal", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_IDEAL, 0.0, None,
                      detail=t("engine.ideal.not_polynomial", detail=str(e)) + hint)

    target = claim if claim is not None else Poly.const(variables, 1)
    extra = {}
    if nonzero:
        extra["nonzero"] = [z.serialize() for z in nonzero]
    if cleared:
        extra["cleared"] = [{"of": what, "denominator": d.serialize()}
                            for what, d in cleared]

    # SUPPLIED cofactors: checked, never searched around.
    supplied = getattr(spec, "cofactors", None)
    if supplied is not None:
        return _ideal_supplied(spec, variables, gs, claim, target, supplied,
                               extra, t0, spec_path)
    # The time budget, honoured INSIDE the search: `max_pairs` bounds the
    # steps, not what one step costs, and a 3-second ideal ran ten minutes.
    from .. import clock

    deadline = clock.cap(time.monotonic() + lim.timeout_ms / 1000
                         if lim.timeout_ms else None)
    if not gs:
        # No equations: the ideal is {0}. A claim is in it exactly when it IS
        # the zero polynomial -- an identity, certified by expanding it, and
        # what users were faking with an unused `anchor = 0`. It used to die
        # on an IndexError.
        return _ideal_identity(spec, variables, claim, t0, spec_path, extra)
    from ..polynomials import eliminate_linear as _elim, lift as _lift

    stats = {}
    steps, active = [], list(range(len(gs)))
    red_gs, red_target = gs, target
    if eliminate_linear if eliminate_linear is not None else \
            getattr(spec, "eliminate_linear", False):
        steps, active, red_gs, red_target = _elim(gs, target)
    try:
        if steps:
            reduced = [red_gs[j] for j in active]
            if not any(reduced):
                hs_red, in_ideal = [Poly(variables) for _ in reduced], not red_target
            else:
                hs_red, in_ideal = cofactors(red_target, reduced,
                                             max_pairs=spec.max_pairs,
                                             deadline=deadline, progress=progress,
                                             stats=stats)
            hs = _lift(steps, active, hs_red, len(gs)) if in_ideal else None
        else:
            hs, in_ideal = cofactors(target, gs, max_pairs=spec.max_pairs,
                                     deadline=deadline, progress=progress,
                                     stats=stats)
    except TimeBudget:
        return Result("ideal", Status.TIMEOUT, Verdict.INCONCLUSIVE,
                      ENGINE_IDEAL, (time.perf_counter() - t0) * 1000, None,
                      detail=t("engine.ideal.timeout", ms=lim.timeout_ms),
                      meta={"stopped_by": "time"})
    except Budget as e:
        return Result("ideal", Status.RESOURCE_EXHAUSTED, Verdict.INCONCLUSIVE,
                      ENGINE_IDEAL, (time.perf_counter() - t0) * 1000, None,
                      detail=t("engine.ideal.budget", detail=str(e)),
                      meta={"stopped_by": "pairs_or_terms"})

    ms = (time.perf_counter() - t0) * 1000
    if not in_ideal:
        # Conclusive, not a failure to find: Groebner decides membership.
        detail = (t("engine.ideal.consistent") if claim is None
                  else t("engine.ideal.not_member"))
        meta = {}
        if claim is not None:
            # What is left of the claim once the equations are used: the
            # factor a user had dropped, in their report, and they computed
            # it by hand.
            from ..polynomials import normal_form

            try:
                residue = normal_form(red_target if steps else claim,
                                      [red_gs[j] for j in active] if steps else gs,
                                      max_pairs=spec.max_pairs,
                                      deadline=deadline)
                meta["residue"] = str(residue)
                detail = detail.rstrip(". ") + ". " + t(
                    "engine.ideal.residue", residue=str(residue)[:300])
            except Budget:
                pass
        return Result("ideal", Status.SAT, Verdict.REFUTED, ENGINE_IDEAL, ms,
                      None, detail=detail, meta=meta)

    if steps:
        extra["eliminated"] = [{"equation": k, "var": var, "by": r.serialize()}
                               for k, var, _c, r, *_rest in steps]
    cert = ideal_certificate(
        variables=variables,
        equations=[g.serialize() for g in gs],
        claim=None if claim is None else claim.serialize(),
        cofactors=[h.serialize() for h in hs],
        inconsistent=claim is None, title=spec.title,
    )
    cert.payload.update(extra)
    cert.stamp(spec_path or None)

    used = [str(h) for h in hs if h]
    detail = (t("engine.ideal.inconsistent") if claim is None
              else t("engine.ideal.member", n=len(used)))
    if steps or nonzero or cleared:
        detail = detail.rstrip(". ") + "."
    if steps:
        detail += " " + t("engine.ideal.eliminated", n=len(steps),
                          names=", ".join(s[1] for s in steps))
    if cleared:
        detail += " " + t("engine.ideal.cleared", n=len(cleared),
                          what=", ".join("{} by {}".format(
                              "the claim" if w == "claim" else "equation {}".format(w),
                              d) for w, d in cleared)[:300])
    if nonzero:
        detail += " " + t("engine.ideal.nonzero", n=len(nonzero))
    return Result(
        "ideal", Status.UNSAT, Verdict.PROVED, ENGINE_IDEAL, ms, cert,
        detail=detail,
        meta={"cofactors": {str(i): str(h) for i, h in enumerate(hs) if h},
              "equations": len(gs), "degree": target.degree,
              "search": dict(stats, max_pairs=spec.max_pairs,
                             timeout_ms=lim.timeout_ms),
              **({"eliminated": [s[1] for s in steps]} if steps else {})},
    )


def _ideal_supplied(spec, variables, gs, claim, target, supplied, extra, t0,
                    spec_path):
    """The SUPPLIED cofactors, checked by expanding the combination -- the
    same check `verify` makes, and no search at all."""
    from ..linarith import NotPolynomial
    from ..polynomials import combination

    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731
    supplied = list(supplied)
    if len(supplied) != len(gs):
        return Result("ideal", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_IDEAL, ms(), None,
                      detail=t("engine.ideal.supplied_count", h=len(supplied),
                               g=len(gs)))
    try:
        from fractions import Fraction as _F

        hs = [Poly.const(variables, _F(h))
              if isinstance(h, (int, _F)) and not isinstance(h, bool)
              else _poly(h, variables) for h in supplied]
    except NotPolynomial as e:
        return Result("ideal", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_IDEAL, ms(), None,
                      detail=t("engine.ideal.not_polynomial", detail=str(e)))
    got = combination(hs, gs, variables) if gs else Poly(variables)
    residue = target - got
    if residue:
        return Result("ideal", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                      ENGINE_IDEAL, ms(), None,
                      detail=t("engine.ideal.supplied_wrong",
                               residue=str(residue)[:300]),
                      meta={"residue": str(residue), "searched": False})
    cert = ideal_certificate(
        variables=variables, equations=[g.serialize() for g in gs],
        claim=None if claim is None else claim.serialize(),
        cofactors=[h.serialize() for h in hs],
        inconsistent=claim is None, title=spec.title)
    cert.payload.update(extra)
    cert.stamp(spec_path or None)
    return Result("ideal", Status.UNSAT, Verdict.PROVED, ENGINE_IDEAL, ms(), cert,
                  detail=t("engine.ideal.supplied_ok", n=len(gs)),
                  meta={"searched": False, "equations": len(gs)})


def _ideal_identity(spec, variables, claim, t0, spec_path, extra=None):
    """The empty ideal: an identity, or the point where it fails."""
    from itertools import product as _product

    from ..parametric import evaluate

    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731
    if claim is None:
        return Result("ideal", Status.SAT, Verdict.REFUTED, ENGINE_IDEAL, ms(),
                      None, detail=t("engine.ideal.consistent"))
    if not claim.terms:
        cert = ideal_certificate(
            variables=variables, equations=[], claim=claim.serialize(),
            cofactors=[], inconsistent=False, title=spec.title,
        )
        # What was cleared, and assumed non-zero, travels here too: an
        # identity reached by clearing holds only where they do not vanish.
        cert.payload.update(extra or {})
        cert.stamp(spec_path or None)
        return Result("ideal", Status.UNSAT, Verdict.PROVED, ENGINE_IDEAL, ms(),
                      cert, detail=t("engine.ideal.identity"),
                      meta={"equations": 0, "degree": 0})
    # A non-zero polynomial of degree d is non-zero somewhere on any grid of
    # d + 1 points per variable: the point is the refutation, exactly.
    d = claim.degree
    point = None
    for pt in _product(range(d + 1), repeat=len(variables)):
        at = dict(zip(variables, pt))
        if evaluate(claim, at):
            point = at
            break
    return Result("ideal", Status.SAT, Verdict.REFUTED, ENGINE_IDEAL, ms(), None,
                  detail=t("engine.ideal.not_identity", poly=str(claim)),
                  meta={"point": {k: str(v) for k, v in (point or {}).items()},
                        "value": None if point is None
                        else str(evaluate(claim, point))})


# ---------------------------------------------------------------------------


def sos(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    from .. import sos as sosmod
    from ..linarith import NotPolynomial

    t0 = time.perf_counter()
    variables = tuple(spec.variables)
    try:
        p = _poly(spec.poly, variables)
    except NotPolynomial as e:
        return Result("sos", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_SOS, 0.0, None,
                      detail=t("engine.ideal.not_polynomial", detail=str(e)))

    try:
        found, why = sosmod.certify(
            p, spec.half_degree, spec.iterations,
            time_limit_s=max(1.0, (limits or Limits()).timeout_ms / 1000))
    except sosmod.NoBackend as e:
        return Result("sos", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_SOS, 0.0, None,
                      detail=t("engine.sos.no_backend", detail=str(e)))

    ms = (time.perf_counter() - t0) * 1000
    if found is None:
        # Never REFUTED: not every non-negative polynomial is a sum of squares.
        return Result("sos", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                      ENGINE_SOS, ms, None,
                      detail=t("engine.sos.none", detail=why))

    terms, basis, denom, backend = found
    cert = sos_certificate(
        variables=variables, poly=p.serialize(),
        terms=sosmod.serialize(terms), basis_size=len(basis), denom=denom,
        backend=backend, title=spec.title,
    ).stamp(spec_path or None)
    return Result(
        "sos", Status.UNSAT, Verdict.PROVED, ENGINE_SOS, ms, cert,
        detail=t("engine.sos.found", n=len(terms), denom=denom),
        meta={"squares": ["{} * ({})^2".format(d, q) for d, q in terms],
              "basis_size": len(basis), "denominator": denom,
              "backend": backend},
    )


# ---------------------------------------------------------------------------


ENGINE_STEP = "certo/bound-step"


@honours_timeout("step", ENGINE_STEP)
def step(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """From a bound and substitutions, does the conclusion follow? Each rule
    a sign on the box, certified; a wrong step with its point and with what
    does follow."""
    from fractions import Fraction

    from .. import boundstep as BS
    from ..certificate import bound_step_certificate
    from ..linarith import NotPolynomial
    from ..polynomials import rational_function
    from ..spec import NonnegSpec

    t0 = time.perf_counter()
    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731

    def refuse(msg):
        return Result("step", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_STEP, ms(), None, detail=str(msg))

    ring = tuple(spec.box)
    if not ring or any(spec.box[v][1] is None or spec.box[v][0] is None for v in ring):
        return refuse(t("step.closed_box"))
    one = Poly.const(ring, 1)

    def R(x):
        if isinstance(x, Poly):
            return x, one
        if isinstance(x, (int, Fraction)):
            return Poly.const(ring, x), one
        return BS.normal(rational_function(x, ring))

    try:
        cur = R(spec.bound)
        concl = R(spec.conclude)
        subs = [(str(v), R(u)) for v, u in (spec.substitute or [])]
    except NotPolynomial as e:
        return refuse(e)
    if any(v not in ring for v, _u in subs):
        return refuse(t("step.unknown_var", names=", ".join(v for v, _u in subs if v not in ring)))
    region = [(str(n), g) for n, g in (spec.conditions or [])]

    def sign(rat, with_region):
        res = nonneg(NonnegSpec(poly=BS.rat_to_z3(rat), box=dict(spec.box),
                                region=region if with_region else [],
                                subdivide=spec.subdivide, clear_denominators=True),
                     limits)
        return res

    steps = []
    for var, u in subs:
        mono = sign(BS.diff(cur, var), False)
        if mono.verdict is not Verdict.PROVED:
            return Result("step", mono.status, Verdict.REFUTED if mono.verdict is
                          Verdict.REFUTED else Verdict.INCONCLUSIVE, ENGINE_STEP, ms(),
                          None, detail=t("step.not_monotone", var=var, why=mono.detail),
                          meta={"failed": "monotone", "var": var,
                                "point": mono.meta.get("point")})
        lo, hi = (Fraction(x) for x in spec.box[var])
        w_lo = sign(BS.sub(u, (Poly.const(ring, lo), one)), False)
        w_hi = sign(BS.sub((Poly.const(ring, hi), one), u), False)
        if w_lo.verdict is not Verdict.PROVED or w_hi.verdict is not Verdict.PROVED:
            return Result("step", Status.SAT, Verdict.REFUTED, ENGINE_STEP, ms(), None,
                          detail=t("step.leaves_interval", var=var,
                                   lo=str(lo), hi=str(hi)),
                          meta={"failed": "within", "var": var})
        steps.append({"var": var, "upper": BS.ser(u),
                      "monotone": mono.certificate.to_dict(),
                      "within": [w_lo.certificate.to_dict(), w_hi.certificate.to_dict()]})
        cur = BS.normal(BS.subst(cur, var, u))
    cmp_ = sign(BS.sub(concl, cur), True)
    import z3

    follows = " ".join(str(z3.simplify(BS.rat_to_z3(cur))).split())
    if cmp_.certificate is None:
        return Result("step", cmp_.status, Verdict.INCONCLUSIVE, ENGINE_STEP, ms(), None,
                      detail=t("step.undecided", why=cmp_.detail, follows=follows[:200]),
                      meta={"follows": follows})
    holds = cmp_.verdict is Verdict.PROVED
    payload = {"parameters": list(ring),
               "box": {n: [str(Fraction(lo)), str(Fraction(hi))]
                       for n, (lo, hi) in spec.box.items()},
               # as the comparison's certificate read them: one reading only
               "conditions": dict(cmp_.certificate.payload.get("region") or {}),
               "bound": BS.ser(R(spec.bound)), "steps": steps,
               "follows": BS.ser(cur), "conclude": BS.ser(concl),
               "comparison": cmp_.certificate.to_dict(), "holds": holds,
               "title": spec.title}
    cert = bound_step_certificate(payload).stamp(spec_path or None)
    meta = {"follows": follows, "steps": len(steps)}
    if holds:
        return Result("step", Status.UNSAT, Verdict.PROVED, ENGINE_STEP, ms(), cert,
                      detail=t("step.proved", n=len(steps)), meta=meta)
    meta["point"] = cmp_.meta.get("point")
    return Result("step", Status.SAT, Verdict.REFUTED, ENGINE_STEP, ms(), cert,
                  detail=t("step.refuted", point=", ".join(
                      "{} = {}".format(k, v) for k, v in (cmp_.meta.get("point") or {}).items()),
                      follows=follows[:200]), meta=meta)


ENGINE_ROLES = "certo/role-transport"


@honours_timeout("roles", ENGINE_ROLES)
def roles(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """Roles changed on one graph: the automorphism that carries them, or
    what stops one."""
    from .. import roles as R
    from ..certificate import role_transport_certificate

    t0 = time.perf_counter()
    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731
    try:
        E, V, before, after, sigma, props = R.normalise(
            spec.edges, spec.vertices, spec.roles, spec.roles_after,
            spec.mapping, spec.properties)
    except (R.NotRoles, ValueError, TypeError) as e:
        return Result("roles", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_ROLES, ms(), None, detail=str(e))
    if after is None and sigma is None:
        return Result("roles", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_ROLES, ms(), None, detail=t("roles.nothing_to_move"))
    proposed = False
    if sigma is None:
        sigma = R.find_mapping(E, V, before, after)
        proposed = True
        if sigma is None:
            return Result("roles", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                          ENGINE_ROLES, ms(), None, detail=t("roles.none_found"))
    if after is None:
        after = {n: sorted(sigma.get(v, v) for v in vs) for n, vs in before.items()}
    got = R.check(E, V, before, after, sigma, props)
    meta = {"vertices": len(V), "edges": len(E), "mapping_found": proposed,
            "automorphism": got["automorphism"], "roles_onto": got["roles_onto"]}
    failed = [" ".join(map(str, r["property"])) for r in got["properties"]
              if not (r["before"] and r["after"])]
    if not got["bijective"]:
        return Result("roles", Status.SAT, Verdict.REFUTED, ENGINE_ROLES, ms(), None,
                      detail=t("roles.not_bijective"), meta=meta)
    if not got["automorphism"]:
        return Result("roles", Status.SAT, Verdict.REFUTED, ENGINE_ROLES, ms(), None,
                      detail=t("roles.changes_graph", n=got["lost_edges"]), meta=meta)
    if not got["roles_onto"]:
        return Result("roles", Status.SAT, Verdict.REFUTED, ENGINE_ROLES, ms(), None,
                      detail=t("roles.not_onto"), meta=meta)
    if failed:
        return Result("roles", Status.SAT, Verdict.REFUTED, ENGINE_ROLES, ms(), None,
                      detail=t("roles.property_fails", names="; ".join(failed[:3])),
                      meta=dict(meta, failed=failed))
    payload = {"vertices": V, "edges": sorted(sorted(e) for e in E),
               "roles": before, "roles_after": after,
               "mapping": {v: sigma[v] for v in sorted(sigma)},
               "properties": props, "results": got["properties"],
               "title": spec.title}
    cert = role_transport_certificate(payload).stamp(spec_path or None)
    return Result("roles", Status.UNSAT, Verdict.PROVED, ENGINE_ROLES, ms(), cert,
                  detail=t("roles.proved", n=len(V), m=len(E), k=len(props),
                           how=t("roles.found") if proposed else t("roles.given")),
                  meta=meta)


ENGINE_COVERING = "certo/bernstein-covering"


@honours_timeout("covering", ENGINE_COVERING)
def covering(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    """A box, conditions and alternative obligations: the leaves, each with
    its reason, or the leaves left unresolved, or a counterexample."""
    from fractions import Fraction

    from .. import covering as C
    from ..budget import tick
    from ..certificate import conditioned_cover_certificate
    from ..obligation import _obligations

    t0 = time.perf_counter()
    ms = lambda: (time.perf_counter() - t0) * 1000  # noqa: E731

    def refuse(msg):
        return Result("covering", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_COVERING, ms(), None, detail=str(msg))

    try:
        ring = tuple(spec.domain)
        domain = C._box(spec.domain, ring)

        def P(x):
            if isinstance(x, Poly):
                if x.vars != ring:
                    raise C.NotACovering(t("poly.ring_mismatch", got=", ".join(x.vars),
                                           want=", ".join(ring)))
                return x
            if isinstance(x, (int, Fraction)):
                return Poly.const(ring, x)
            return Poly.from_z3(x, ring)

        obls = [(n, rel, P(e)) for n, rel, e in _obligations(spec.obligations)]
        if not obls:
            return refuse(t("covering.no_obligations"))
        if any(rel not in (">", ">=") for _n, rel, _e in obls):
            return refuse(t("covering.relation"))
        conds = [(str(n), P(g)) for n, g in (spec.conditions or [])]
        roots = [C._box(b, ring) for b in spec.leaves] if spec.leaves else None
        if getattr(spec, "cuts", None):
            if roots:
                return refuse(t("covering.cuts_and_leaves"))
            roots = C.cut_at(domain, spec.cuts)
        if roots:
            ok, why = C.tiles(domain, roots)
            if not ok:
                return refuse(t("covering.supplied_tiling", why=why))
    except (C.NotACovering, ValueError, TypeError, KeyError) as e:
        return refuse(e)

    leaves = C.build(domain, obls, conds, max(0, int(spec.subdivide or 0)),
                     roots=roots, deadline_check=lambda: tick(64))
    ce = C.counterexample(leaves, obls, conds)
    unresolved = [l for l in leaves if l["by"] == "unresolved"]
    holds = False if ce is not None else (None if unresolved else True)
    payload = {"parameters": list(ring), "domain": C._text(domain),
               "conditions": {n: g.serialize() for n, g in conds},
               "obligations": {n: {"relation": rel, "poly": q.serialize()}
                               for n, rel, q in obls},
               "leaves": [{"box": C._text(l["box"]), "by": l["by"], "name": l["name"]}
                          for l in leaves],
               "holds": holds,
               "counterexample": None if ce is None else {
                   "point": {n: str(v) for n, v in ce.items()}},
               "title": spec.title}
    depth = int(spec.subdivide or 0)
    cert = conditioned_cover_certificate(payload).stamp(spec_path or None)
    counts = {"obligation": {}, "excluded": {}}
    for l in leaves:
        if l["by"] in counts:
            counts[l["by"]][l["name"]] = counts[l["by"]].get(l["name"], 0) + 1
    meta = {"leaves": len(leaves), "unresolved": len(unresolved),
            "by_obligation": counts["obligation"], "excluded_by": counts["excluded"],
            "unresolved_boxes": [C._text(l["box"]) for l in unresolved[:5]]}
    if ce is not None:
        meta["counterexample"] = {n: str(v) for n, v in ce.items()}
        return Result("covering", Status.SAT, Verdict.REFUTED, ENGINE_COVERING, ms(),
                      cert, detail=t("covering.refuted", point=", ".join(
                          "{} = {}".format(n, v) for n, v in ce.items())), meta=meta)
    if unresolved:
        return Result("covering", Status.UNKNOWN_SOLVER, Verdict.INCONCLUSIVE,
                      ENGINE_COVERING, ms(), cert,
                      detail=t("covering.unresolved", n=len(unresolved), total=len(leaves),
                               depth=depth), meta=meta)
    return Result("covering", Status.UNSAT, Verdict.PROVED, ENGINE_COVERING, ms(), cert,
                  detail=t("covering.proved", n=len(leaves),
                           obligations=", ".join("{} {}".format(n, k) for n, k in
                                                 sorted(counts["obligation"].items())),
                           excluded=sum(counts["excluded"].values())), meta=meta)


@honours_timeout("number", ENGINE_NUM)
def number(spec, limits: Limits | None = None, spec_path: str = "") -> Result:
    from .. import numbers

    t0 = time.perf_counter()
    n = int(spec.n)

    if spec.question not in ("prime", "factor"):
        return Result("number", Status.OUT_OF_THEORY, Verdict.INCONCLUSIVE,
                      ENGINE_NUM, 0.0, None,
                      detail=t("engine.number.bad_question", got=spec.question))

    if spec.question == "factor":
        tree = numbers.factorisation(n)
        checks = numbers.verify_factorisation(tree)
        ms = (time.perf_counter() - t0) * 1000
        cert = number_certificate("factor", tree, spec.title).stamp(
            spec_path or None)
        factors = " * ".join("{}^{}".format(f["p"], f["e"])
                             for f in tree["factors"]) or "1"
        return Result("number", Status.UNSAT, Verdict.PROVED, ENGINE_NUM, ms,
                      cert, detail=t("engine.number.factored", n=n,
                                     factors=factors),
                      meta={"factors": factors, "checks": len(checks)})

    try:
        tree = numbers.pratt(n)
    except (ValueError, RuntimeError) as e:
        # A composite is a real answer, not a failure to find one.
        return Result("number", Status.SAT, Verdict.REFUTED, ENGINE_NUM,
                      (time.perf_counter() - t0) * 1000, None,
                      detail=t("engine.number.composite", n=n, detail=str(e)))

    checks = numbers.verify_pratt(tree)
    ms = (time.perf_counter() - t0) * 1000
    cert = number_certificate("prime", tree, spec.title).stamp(spec_path or None)
    return Result("number", Status.UNSAT, Verdict.PROVED, ENGINE_NUM, ms, cert,
                  detail=t("engine.number.prime", n=n, checks=len(checks)),
                  meta={"witness": tree.get("witness"), "checks": len(checks),
                        "nodes": _nodes(tree), "depth": _depth(tree)})


def _nodes(tree) -> int:
    return 1 + sum(_nodes(f["cert"]) for f in tree.get("factors", []))


def _depth(tree) -> int:
    return 1 + max((_depth(f["cert"]) for f in tree.get("factors", [])),
                   default=0)
