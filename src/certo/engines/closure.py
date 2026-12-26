"""`closure`: is every target state excluded, round by round?

The engine proposes -- a search, or rounds somebody else found -- and what it
returns is only what `replay` or `check_live` accepted afterwards.
"""
from __future__ import annotations

import time

from .. import closure as C
from ..budget import honours_timeout
from ..i18n import t
from ..limits import Limits
from ..status import Result, Status, Verdict

ENGINE = "certo/state-closure"


def _model(spec):
    """The spec's model, and whether the caller's code answers for it."""
    if spec.moves is not None:
        for name in ("respond", "outcomes", "initial"):
            C._need(getattr(spec, name) is not None, "closure.spec.callables",
                    name=name)
        C._need(callable(spec.moves) and callable(spec.respond)
                and callable(spec.outcomes), "closure.spec.callables",
                name="moves, respond, outcomes")
        return C.CallableModel(spec.targets, spec.initial, spec.moves,
                               spec.respond, spec.outcomes, spec.canon)
    C._need(spec.respond is None and spec.outcomes is None and spec.canon is None,
            "closure.spec.callables", name="moves")
    targets = spec.targets
    if targets == "all":
        targets = {"all": True}
    elif isinstance(targets, (list, tuple)):
        targets = {"templates": list(targets)}
    return C.WordModel({
        "kind": "words", "rule": C.RULE, "positions": spec.positions,
        "colours": spec.colours,
        "signs": None if spec.signs is None else list(spec.signs),
        "blocks": [list(b) for b in spec.blocks or []],
        "responses": spec.responses, "renaming": spec.renaming,
        "targets": targets, "initial": spec.initial})


@honours_timeout("closure", ENGINE)
def closure(spec, limits: Limits | None = None, spec_path: str = "",
            rounds=None, prune: bool = True, max_states=None) -> Result:
    """Exclude the targets by the rule, or exhibit the states nothing
    excludes. `rounds` (or the spec's) are exclusions found elsewhere: they
    are replayed as given, and nothing is searched."""
    from ..certificate import state_closure_certificate

    t0 = time.perf_counter()

    def ms():
        return (time.perf_counter() - t0) * 1000

    def none(status, detail, **meta):
        return Result("closure", status, Verdict.INCONCLUSIVE, ENGINE, ms(),
                      None, detail=detail, meta=meta)

    given = rounds if rounds is not None else spec.rounds
    try:
        model = _model(spec)
        if given is not None:
            found = {"rounds": C.read_rounds(given), "live": {}, "states": None}
        else:
            found = C.search(model, prune=prune,
                             max_states=max_states or C.MAX_STATES)
        if isinstance(model, C.CallableModel):
            # What the caller's functions said, written down: from here on the
            # table is the model, and the functions are not called again.
            model = C.TableModel(model.table(found["rounds"], found["live"]))
        rep = C.replay(model, found["rounds"])
        targets = model.targets()
    except C.BadModel as e:
        return none(Status.OUT_OF_THEORY, str(e), stopped_by="model")
    except C.TooManyStates as e:
        return none(Status.RESOURCE_EXHAUSTED, str(e), stopped_by="states")

    residual = [s for s in targets if s not in rep["excluded"]]
    n = rep["counts"]
    meta = {"closed": not residual and not rep["problem"], "counts": n,
            "rounds": len(found["rounds"]), "residual": residual[:20],
            "residual_total": len(residual),
            "imported": given is not None,
            "model": model.data["kind"]}
    if found["states"] is not None:
        meta["states_met"] = found["states"]
    if rep["problem"]:
        return none(Status.OUT_OF_THEORY,
                    t("engine.closure.bad_rounds", why=rep["problem"]),
                    **dict(meta, stopped_by="rounds"))
    if residual and given is not None:
        # Valid exclusions that stop short. That they stop is no evidence that
        # nothing else would do it: only a search says that.
        return none(Status.UNKNOWN_SOLVER,
                    t("engine.closure.short", n=len(residual),
                      some=", ".join(residual[:4])), **meta)
    if residual:
        why = C.check_live(model, found["live"], rep["excluded"])
        if why:  # the search's own claim did not survive its check
            return none(Status.UNKNOWN_SOLVER, why, **meta)
        meta["live"] = len(found["live"])

    cert = state_closure_certificate({
        "model": model.data, "rounds": C.write_rounds(found["rounds"]),
        "closed": not residual, "residual": residual, "live": found["live"],
        "counts": n, "title": spec.title}).stamp(spec_path or None)
    if residual:
        return Result("closure", Status.SAT, Verdict.REFUTED, ENGINE, ms(), cert,
                      detail=t("engine.closure.open", n=len(residual),
                               targets=n["targets"], live=len(found["live"]),
                               some=", ".join(residual[:4])), meta=meta)
    return Result("closure", Status.UNSAT, Verdict.PROVED, ENGINE, ms(), cert,
                  detail=t("engine.closure.closed", targets=n["targets"],
                           initial=n["initial"], k=n["exclusions"],
                           rounds=len(found["rounds"]),
                           responses=n["responses"]), meta=meta)
