"""What a result IS, in one word a program can read.

`unsat` closes a theorem in `prove`, a finite case in `sweep`, the absence of
a candidate in `synth` and infeasibility in `opt`; `proved` is said by a
covering, a construction and an optimum. The messages already told these
apart -- in prose. A consumer that reused `unsat` as "success" across
commands was reading a theorem and a covering as the same thing.

`outcome(res)` names the state from the result's verdict, command,
certificate and typed metadata -- nothing is parsed from text -- as
`{"state", "conclusive", "basis"}`:

    THEOREM_PROVED            the claim holds under the hypotheses
    UNIVERSAL_WITH_IMPORTED_THEOREM  ... resting on cited lemmas or bridges
    COUNTEREXAMPLE            a point where the hypotheses hold and the claim fails
    HYPOTHESES_VERIFIED       a model of the hypotheses: the regime is inhabited
    PARAMETER_SYNTHESIZED     a candidate that works on the bounded domain
    PARAMETER_OPTIMUM         ... and nothing better within the template
    SYNTHESIS_PROVED_UNIVERSAL  the candidate, proved for the general statement
    NO_PARAMETER              no candidate in the template on the domain
    FINITE_DOMAIN_COVERED     every case of a finite domain checked
    CONTINUOUS_OPTIMUM        an exact LP optimum
    INTEGER_OPTIMUM           an integer optimum, certified
    BOUND_ONLY                a certified bound, the optimum not closed
    FEASIBLE_POINT            a point meeting every constraint; nothing optimised
    INFEASIBLE                the constraints cannot hold together
    TARGET_MET                a required count reached (assign, cover, exists)
    OBJECT_EXHIBITED          an object exists and was checked (a cover, a
                              design): a bound you HAVE, not shown optimal
    PHYSICAL_WITNESS_VERIFIED a physical object rebuilt and checked (no
                              resource or edge used twice)
    CONSTRUCTION_VERIFIED     every contract of a construction re-derived
    ALGEBRAIC_CONDITION_DERIVED  a resultant: necessary for a common root
    REFUTED                   the claim is false, with its witness
    SATISFIABLE               an object exists, and is exhibited
    UNCHECKED                 a certificate written whose check did not finish:
                              `verify` with more time decides
    INCONCLUSIVE              no answer -- of any kind
"""
from __future__ import annotations

STATES = (
    "THEOREM_PROVED", "UNIVERSAL_WITH_IMPORTED_THEOREM", "COUNTEREXAMPLE",
    "HYPOTHESES_VERIFIED", "PARAMETER_SYNTHESIZED", "PARAMETER_OPTIMUM",
    "SYNTHESIS_PROVED_UNIVERSAL", "NO_PARAMETER", "FINITE_DOMAIN_COVERED",
    "CONTINUOUS_OPTIMUM", "INTEGER_OPTIMUM", "BOUND_ONLY", "FEASIBLE_POINT",
    "INFEASIBLE", "TARGET_MET", "OBJECT_EXHIBITED", "PHYSICAL_WITNESS_VERIFIED",
    "CONSTRUCTION_VERIFIED", "ALGEBRAIC_CONDITION_DERIVED", "REFUTED",
    "SATISFIABLE", "UNCHECKED", "INCONCLUSIVE",
)


def _state(res):
    v = getattr(res.verdict, "value", str(res.verdict))
    cmd = res.command
    cert = res.certificate
    kind = getattr(cert, "kind", None)
    meta = res.meta or {}
    if str(meta.get("self_check", "")).startswith("inconclusive") and cert is not None:
        return "UNCHECKED", "the certificate is written; re-checking it did not finish"
    if v == "inconclusive" and meta.get("proof_state") == "unchecked" and cert is not None:
        return "UNCHECKED", "the certificate is written; its check stopped on the clock"
    if v == "inconclusive":
        return "INCONCLUSIVE", "no answer: " + str(getattr(res.status, "value", res.status))
    if kind == "construction":
        return "CONSTRUCTION_VERIFIED", "every contract re-derived from the data"
    if cmd == "synth":
        if kind == "synth_proved":
            return "SYNTHESIS_PROVED_UNIVERSAL", "found bounded, proved general"
        if kind == "synth_optimum":
            return "PARAMETER_OPTIMUM", "optimal within the template and domain"
        if kind == "cegis":
            if meta.get("vacuous"):
                return "PARAMETER_SYNTHESIZED", "vacuous: the candidate's domain is empty"
            dom = meta.get("input_domain") or {}
            if dom.get("unbounded"):
                # The template is bounded; the inputs are not -- and the
                # check covered all of them. "Bounded domain" said less than
                # was proved, and named the wrong thing as bounded.
                return ("PARAMETER_SYNTHESIZED",
                        "works on every input of the domain (unbounded in {}); "
                        "the candidate is the template's".format(
                            ", ".join(dom["unbounded"])))
            return "PARAMETER_SYNTHESIZED", "works on the bounded domain only"
        if kind == "cegis_none" or v == "unsatisfiable":
            return "NO_PARAMETER", "no candidate in the template on the domain"
    if cmd in ("opt", "mixed", "farkas") or kind in ("lp_dual", "farkas_ray"):
        scope = meta.get("scope")
        if v == "unsatisfiable" or scope == "infeasible":
            return "INFEASIBLE", "a Farkas ray"
        if scope == "feasible":
            return "FEASIBLE_POINT", "objective zero: nothing optimised"
        if scope == "bound":
            return "BOUND_ONLY", "the relaxation bounds the integer optimum"
        if scope == "optimum":
            if meta.get("integer_solution"):
                return "INTEGER_OPTIMUM", "an integral point meeting the certified bound"
            return "CONTINUOUS_OPTIMUM", "primal and dual, exact"
        if cmd == "mixed" and meta.get("optimality_certified"):
            return "INTEGER_OPTIMUM", "branch and bound closed"
    if cmd == "eliminate" or kind == "resultant":
        # a resultant is DERIVED: a necessary condition on the remaining
        # variables, not a theorem and not a point
        return "ALGEBRAIC_CONDITION_DERIVED", "a resultant: necessary for a common root"
    if cmd in ("sweep", "cases") and v == "proved":
        return "FINITE_DOMAIN_COVERED", "every case of the finite domain checked"
    if cmd == "closure" and v == "proved":
        return "FINITE_DOMAIN_COVERED", "every target state excluded by the rule"
    if cmd == "check" and v == "satisfiable":
        return "HYPOTHESES_VERIFIED", "a model of the hypotheses: the regime is inhabited"
    if cmd == "assign" and v == "proved":
        if meta.get("physical"):
            return "PHYSICAL_WITNESS_VERIFIED", "no resource twice on a receiver; the target met"
        return "TARGET_MET", "the required number placed"
    if cmd in ("cover", "exists") and v == "proved" and meta.get("target") is not None:
        return "TARGET_MET", "the required count reached"
    if cmd == "compose" and v == "proved":
        if meta.get("cited") or meta.get("bridges"):
            return "UNIVERSAL_WITH_IMPORTED_THEOREM", "rests on cited lemmas or bridges"
        return "THEOREM_PROVED", "every lemma linked"
    if v == "proved" and cert is not None:
        from .evidence import evidence_class

        if evidence_class(cert) == "feasible":
            # A cover found and checked is an OBJECT, not a theorem: 0.37
            # said THEOREM_PROVED beside `evidence: feasible`, and a reader
            # had to know the convention to see they were the same fact.
            return "OBJECT_EXHIBITED", "an object exists and was checked; not shown optimal"
    if v == "proved":
        return "THEOREM_PROVED", "the claim holds under the hypotheses"
    if v == "refuted":
        if kind == "model":
            return "COUNTEREXAMPLE", "hypotheses hold, the claim fails, at this point"
        if cert is None:
            return "REFUTED", "the input was checked here and refused; nothing to replay"
        return "REFUTED", "the claim is false, with its witness"
    if v == "unsatisfiable":
        return "INFEASIBLE", "no object satisfies the constraints"
    return "SATISFIABLE", "an object exists, and is exhibited"


def outcome(res) -> dict:
    state, basis = _state(res)
    return {"state": state, "conclusive": state not in ("INCONCLUSIVE", "UNCHECKED"),
            "basis": basis}


def reading(res) -> dict:
    """The three answers a result holds, apart -- a report asked for exactly
    this after reading a valid cover as `status: unsat`, `THEOREM_PROVED` and
    `evidence: feasible` at once:

        solver_status   what the engine's backend answered (`unsat`, `sat`,
                        `timeout`, ...) -- a convention of the engine, not a
                        statement about mathematics
        verification    whether the certificate was re-derived just now:
                        `valid`, `invalid`, or `not_run`
        conclusion      what is established, typed (`outcome`), with
                        `conclusive`, the `evidence` class and the `scope`
    """
    from .evidence import evidence_of
    from .scope import scope_of

    o = outcome(res)
    sc = (res.meta or {}).get("self_check")
    ev = evidence_of(res.certificate)
    return {"solver_status": getattr(res.status, "value", str(res.status)),
            "verification": {"ok": "valid", "FAILED": "invalid"}.get(sc, "not_run"),
            "conclusion": o["state"], "conclusive": o["conclusive"],
            "why": getattr(res, "why", None),
            "evidence": ev["class"] if ev else None,
            "scope": scope_of(res.certificate)}
