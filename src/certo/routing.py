"""Which command answers which question, as data rather than as a print.

Forty commands and twenty-one spec types is a lot of choosing for somebody
-- or something -- that just wants to know whether a claim holds. The routing
knowledge existed and lived inside a terminal renderer, which meant the only
way to use it was to read it.

So it lives here, and three things consume it: the terminal table, an MCP tool
that a model calls FIRST when it knows what it wants to establish but not
which tool establishes it, and `certo ask`, which takes a spec and routes on
its type.

THE ORDER OF THE COLUMNS IS THE POINT. Read the question, not the name. A
command called `peak` tells you nothing; "which integer is best for every n"
tells you whether it is yours.

Each row also carries what the answer COSTS to re-check -- whether the
certificate stands on its own arithmetic or needs a solver again -- because
for a model choosing between two routes to the same fact, that is usually the
deciding difference and it is invisible from the name.
"""
from __future__ import annotations

from .i18n import t as _t

#: command -> the spec class it loads, for `ask` and for the table. A command
#: with no spec type takes a directory or a file instead.
SPEC_OF = {
    "prove": "Spec", "check": "Spec", "core": "Spec", "farkas": "Spec",
    "induct": "InductSpec", "synth": "SynthSpec", "opt": "LPSpec",
    "mixed": "LPSpec", "bisect": "BisectSpec", "bounds": "BoundSpec",
    "order": "OrderSpec", "parametric": "ParametricSpec", "peak": "PeakSpec",
    "entry": "EntrySpec", "moment": "MomentSpec", "ratio": "RatioSpec",
    "family": "FamilySpec", "cover": "CoverSpec", "exists": "CoverSpec",
    "sweep": "SweepSpec", "cases": "CNFSpec", "shrink": "SweepSpec",
    "ideal": "IdealSpec", "eliminate": "EliminateSpec", "sos": "SOSSpec",
    "number": "NumberSpec", "compose": "ProofSpec", "lint": "*",
    "audit": "*", "reduce": "SymmetrySpec", "matrix": "MatrixSpec", "solve": "LinearSystemSpec",
    "quotient": "EquitableQuotientSpec", "cone": "ConeSpec",
    "semigroup": "SemigroupSpec", "profile": "ProfileSpec",
    "columns": "CliqueLPSpec", "atlas": "AtlasSpec", "nonneg": "NonnegSpec", "pin": "PinSpec", "assign": "AssignmentSpec", "closure": "ClosureSpec",
    "range": "Spec", "cycle": "CycleSpec",
    "bind": "BindSpec", "covering": "CoveringSpec", "roles": "RoleSpec",
    "step": "StepSpec",
}

#: Which commands leave a certificate that re-checks with NO solver.
SOLVER_FREE = {
    "cone", "semigroup", "columns", "atlas", "nonneg", "pin", "assign", "closure", "profile", "quotient", "range", "cycle", "solve", "matrix", "reduce", "farkas", "parametric", "peak", "entry", "moment", "ratio", "exists", "covering", "roles", "step",
    "cover", "ideal", "eliminate", "sos", "number", "order", "bounds",
    "cases",
}

BY_QUESTION = (
    ("commands.group.true", (
        ("commands.q.prove", "prove"),
        ("commands.q.core", "core"),
        ("commands.q.farkas", "farkas"),
        ("commands.q.induct", "induct"),
    )),
    ("commands.group.sane", (
        ("commands.q.regime", "check --hypotheses-only"),
        ("commands.q.lint", "lint"),
        ("commands.q.audit", "audit"),
        ("commands.q.status", "status"),
        ("commands.q.doctor", "doctor"),
        ("commands.q.report", "report"),
    )),
    ("commands.group.size", (
        ("commands.q.opt", "opt"),
        ("commands.q.optimal", "mixed --prove-optimal"),
        ("commands.q.bisect", "bisect"),
        ("commands.q.bounds", "bounds"),
        ("commands.q.order", "order"),
        ("commands.q.reduce", "reduce"),
        ("commands.q.quotient", "quotient"),
        ("commands.q.matrix", "matrix"),
        ("commands.q.cone", "cone"),
        ("commands.q.semigroup", "semigroup"),
        ("commands.q.profile", "profile"),
        ("commands.q.columns", "columns"),
        ("commands.q.atlas", "atlas"),
        ("commands.q.nonneg", "nonneg"),
        ("commands.q.covering", "covering"),
        ("commands.q.step", "step"),
        ("commands.q.pin", "pin"),
        ("commands.q.assign", "assign"),
        ("commands.q.range", "range --var X"),
        ("commands.q.cycle", "cycle"),
        ("commands.q.solve", "solve"),
        ("commands.q.parametric", "parametric"),
        ("commands.q.peak", "peak"),
        ("commands.q.entry", "entry"),
        ("commands.q.moment", "moment"),
        ("commands.q.ratio", "ratio"),
        ("commands.q.family", "family"),
        ("commands.q.exists", "exists"),
    )),
    ("commands.group.every", (
        ("commands.q.sweep", "sweep"),
        ("commands.q.cases", "cases"),
        ("commands.q.shrink", "shrink"),
        ("commands.q.witnesses", "sweep --witnesses"),
        ("commands.q.closure", "closure"),
        ("commands.q.enum", "enum"),
    )),
    ("commands.group.algebra", (
        ("commands.q.ideal", "ideal"),
        ("commands.q.eliminate", "eliminate"),
        ("commands.q.sos", "sos"),
        ("commands.q.number", "number"),
        ("commands.q.cover", "cover"),
        ("commands.q.roles", "roles"),
    )),
    ("commands.group.keep", (
        ("commands.q.synth", "synth"),
        ("commands.q.compose", "compose"),
        ("commands.q.verify", "verify"),
        ("commands.q.bind", "bind"),
        ("commands.q.export", "export --lean"),
        ("commands.q.ledger", "ledger"),
        ("commands.q.promote", "promote"),
        ("commands.q.batch", "batch"),
        ("commands.q.find", "find"),
        ("commands.q.pack", "pack"),
        ("commands.q.mcp", "mcp status"),
    )),
)


def table() -> dict:
    """The routing table, translated, with the cost of re-checking attached."""
    groups = []
    for group, rows in BY_QUESTION:
        out = []
        for question, command in rows:
            base = command.split()[0]
            out.append({
                "question": _t(question),
                "command": command,
                "spec": SPEC_OF.get(base),
                # True means ALWAYS. `opt` read `false` beside a continuous LP
                # whose `lp_dual` re-checks by rational arithmetic, and that
                # was taken for "always needs a solver". Route on the
                # three-state answer: yes, depends (on the flag or the
                # result), no.
                "certificate_rechecks_without_a_solver": base in SOLVER_FREE,
                "rechecks_without_a_solver": TIER.get(base),
            })
        groups.append({"group": _t(group), "rows": out})
    return {"header": _t("commands.header"), "groups": groups,
            "footer": _t("commands.footer")}


#: Spec types that ARE a question but arrive in a different shape: a packing
#: is a linear program once it is written out, a finite domain is a sweep. The
#: CLI has always converted these; the routing table had not, so `ask` refused
#: two of the most used spec types in the corpus.
ALSO = {"PackingSpec": "opt", "DomainSpec": "sweep",
        "ParametricSymmetrySpec": "reduce"}

#: Spec types a command takes BESIDES its own. `farkas` reads a linear
#: program as hypotheses with the claim False: is it infeasible, and why?
ALSO_TAKES = {"farkas": ("LPSpec", "PackingSpec"), "solve": ("DivisibilitySpec",),
              "compose": ("ConstructionSpec",), "induct": ("StrengthenSpec",)}


def command_for(spec) -> str | None:
    """The command that runs this spec object, by its type.

    What `ask` routes on. A spec knows what it is, so the choice of command
    is not a choice -- which is the point: the friction was never the routing,
    it was having to know the routing.
    """
    name = type(spec).__name__
    for command, wants in SPEC_OF.items():
        if wants == name:
            return command
    return ALSO.get(name)


def prepared(spec, command=None):
    """The spec in the shape its runner wants.

    A `PackingSpec` becomes the linear program it describes; everything else
    is already what it is. Kept beside the routing rather than inside each
    caller, so `ask`, the MCP tool and the tests cannot disagree about it.

    A `HypergraphSpec` depends on the COMMAND: under `cover` a matching is a
    packing and a transversal a cover, under `exists` a transversal is a
    cover, and anywhere else it is its 0-1 program. It used to become the
    program everywhere, so `api.run("cover", h, maximum=True)` -- what the
    CLI answers -- was refused as "cover wants a CoverSpec, got a LPSpec".
    """
    if type(spec).__name__ == "PackingSpec":
        return spec.to_lp()
    if type(spec).__name__ == "HypergraphSpec":
        if command == "cover":
            return spec.to_packing() if spec.problem == "matching" else spec.to_cover()
        if command == "exists":
            return spec.to_cover()
        return spec.to_lp()
    return spec


#: command -> (module, function). Only the commands `ask` can run with no
#: flags: a question that needs a mode -- which variable to eliminate, whether
#: to prove optimality -- is a question with a missing piece, and guessing the
#: piece would answer something else.
#: The certificate kind each command emits on its conclusive path.
#:
#: DECLARED rather than derived, because an engine may emit different kinds on
#: different paths -- `prove` gives an `unsat_core` or a `model` depending on
#: the answer, and `shrink` gives `mus` or `shrink_graph` depending on the
#: spec. What keeps it honest is `tests/run_examples`, which compares this
#: against the kind every example actually produces.
#: What tier of certificate each command delivers, because that is the
#: question somebody asks BEFORE running it: a certificate re-checkable by
#: arithmetic is what you archive, and one that needs a solver is a weaker
#: artefact to hand a referee.
#:
#: `SOLVER_FREE` below is the set this used to be read off, and it was wrong
#: for six commands -- `opt` among them, whose `lp_dual` is the most re-checked
#: certificate in the project. Every error ran the same way: the table
#: UNDERSTATED what is solver-free, which pushes a reader away from an artefact
#: they already have. A user comparing tools reported `opt`/`ratio`/`farkas` as
#: solver-free and was right while the table said otherwise.
#:
#: Three values, because a boolean cannot say the true thing about `prove`: it
#: gives a `model` on a refutation, which re-checks by substitution, and an
#: `unsat_core` on a proof, which is solver-free only when the core is linear
#: arithmetic and carries its Farkas multipliers.
#:
#: `tests/run_examples` compares this against the `solver_free` flag of every
#: certificate the examples actually produce.
YES, DEPENDS, NO = "yes", "depends", "no"

TIER = {
    # Arithmetic, evaluation, counting: nothing to trust.
    "mixed": YES, "farkas": YES, "ratio": YES, "parametric": YES,
    "peak": YES, "entry": YES, "moment": YES, "cover": YES, "exists": YES,
    "cases": YES, "number": YES, "sos": YES, "ideal": YES, "eliminate": YES,
    "matrix": YES, "solve": YES, "quotient": YES, "cone": YES, "semigroup": YES, "profile": YES, "columns": YES, "atlas": YES, "nonneg": YES, "pin": YES, "assign": YES, "closure": YES, "reduce": YES,
    "order": YES, "bounds": YES, "check": YES, "enum": YES, "shrink": YES,
    "range": YES, "cycle": YES, "covering": YES, "roles": YES, "step": YES,

    # It depends on the answer, or on what you handed in.
    # `opt` alone gives `lp_dual`, which re-checks by rational arithmetic.
    # `opt --gap` gives a `gap`, which carries an INTEGER optimum proved by
    # branch and bound and re-solves. Same command, two tiers, and the flag
    # decides -- which is why a per-command boolean was never going to be
    # right. Found by the check below, on its first run.
    "opt": DEPENDS,
    "prove": DEPENDS,      # `model` always; `unsat_core` only when linear
    "core": DEPENDS,       # same, per goal
    "sweep": DEPENDS,      # on the predicate: bare bool replays the spec
    "bisect": DEPENDS,     # on its children

    # Re-solves, and says so.
    # `compose` re-solves a ProofSpec's final step; a ConstructionSpec of
    # contracts re-derives by counting, unless it embeds a solver certificate.
    "compose": DEPENDS,
    "audit": NO, "induct": NO, "synth": NO, "family": NO,
    "bind": NO,

    # Report or route; they make no claim of their own.
    "lint": None, "status": None, "doctor": None, "ask": None,
    "commands": None, "repro": None, "verify": None, "export": None,
    "ledger": None, "report": None, "pack": None, "mcp": None,
    "promote": None, "batch": None, "find": None,
}


KIND_OF = {
    # A command may emit more than one kind, and a single name would make the
    # check below fail on a spec that is simply a different shape: `core` on a
    # `MultiSpec` gives a table of cores, not one core.
    "prove": ("unsat_core", "model", "propositional_refutation"), "check": "model",
    "core": ("unsat_core", "core_matrix", "mus"),
    "audit": "hypothesis_audit", "farkas": "farkas",
    "compose": ("proof", "construction"),
    "induct": "induction",
    # `--prove-candidate` adds the universal half to the bounded one.
    "synth": ("cegis", "synth_proved", "cegis_none", "synth_optimum"),
    # `--gap` pairs the relaxation with an integer optimum, and that
    # pairing is its own kind -- the same flag that makes the tier
    # `depends` rather than `yes`.
    "opt": ("lp_dual", "gap"),
    # `mixed --prove-optimal` runs branch and bound, which now leaves an
    # artefact when its budget runs out instead of only a status report.
    "mixed": ("mixed_design", "branch_bound", "branch_frontier"), "order": "asymptotic", "bounds": "ball",
    "ideal": "ideal", "eliminate": "resultant",
    "parametric": ("parametric_bound", "parametric_family"), "peak": "integer_peak",
        # `--parametric` asks the same question about a family.
    "reduce": ("symmetry_reduction", "parametric_symmetry"),
    # `question="inertia"` or `"psd"` is a symmetric rational matrix, and a
    # congruence rather than a unimodular transform.
    "matrix": ("integer_matrix", "symmetric_inertia"),
    "solve": "linear_system", "quotient": "equitable_quotient",
    "cone": "toric_cone", "semigroup": "affine_semigroup", "profile": "capacity_profile",
    "columns": "clique_lp", "atlas": "parametric_atlas",
    "nonneg": "polynomial_nonneg", "pin": "pinned_value", "assign": ("assignment", "weighted_assignment"), "closure": "state_closure",
    "range": "variable_range",
    "cycle": "dependency_cycle", "bind": "lean_binding",
    "covering": "conditioned_cover", "roles": "role_transport", "step": "bound_step",
    "family": "family_extremum", "ratio": "ratio_bound",
    "moment": "first_moment", "entry": "first_entry", "exists": ("drat", "cnf_model", "exact_cover"),
    "cover": ("exact_cover", "repair_refusal", "cover_refusal", "recurrence_table", "sat_optimum"), "sos": "sos", "number": "number",
    # A satisfiable CNF gives a model; an unsatisfiable one gives the proof.
    "cases": ("drat", "cnf_model"), "enum": "graph_set",
    # A sweep over a graph family, any finite domain, or with the orbits of
    # its counterexamples decomposed: three shapes, three kinds.
    "sweep": ("sweep", "domain_sweep", "sweep_range", "orbit_witnesses"),
    "shrink": ("mus", "shrink_graph", "shrink_domain"),
    "bisect": "bisect",
    # These report or route; they make no claim of their own.
    "lint": None, "status": None, "doctor": None, "ask": None,
    "commands": None, "repro": None, "verify": None, "export": None,
    "ledger": None, "catalogue": None, "report": None, "pack": None,
    "mcp": None, "promote": None, "batch": None, "find": None,
}


RUNNERS = {
    "prove": ("certo.engines.smt", "prove"),
    "check": ("certo.engines.smt", "check"),
    "core": ("certo.engines.smt", "core"),
    "farkas": ("certo.engines.farkas", "farkas"),
    "induct": ("certo.engines.induct", "induct"),
    "opt": ("certo.engines.lp", "opt"),
    "bisect": ("certo.engines.bisect", "bisect"),
    "bounds": ("certo.engines.bounds", "bounds"),
    "order": ("certo.engines.order", "order"),
    "parametric": ("certo.engines.algebra", "parametric"),
    "peak": ("certo.engines.algebra", "peak"),
    "entry": ("certo.engines.algebra", "entry"),
    "moment": ("certo.engines.algebra", "moment"),
    "ratio": ("certo.engines.algebra", "ratio"),
    "reduce": ("certo.engines.algebra", "reduce_symmetry"),
    "reduce_parametric": ("certo.engines.algebra", "reduce_parametric"),
    "matrix": ("certo.engines.algebra", "integer_matrix"),
    "solve": ("certo.engines.algebra", "linear_system"),
    "quotient": ("certo.engines.algebra", "equitable_quotient"),
    "cone": ("certo.engines.algebra", "toric_cone"),
    "semigroup": ("certo.engines.algebra", "affine_semigroup"),
    "profile": ("certo.engines.algebra", "capacity_profile"),
    "columns": ("certo.engines.algebra", "clique_lp"),
    "atlas": ("certo.engines.algebra", "atlas"),
    "nonneg": ("certo.engines.algebra", "nonneg"),
    "pin": ("certo.engines.algebra", "pin"),
    "assign": ("certo.engines.algebra", "assign"),
    "closure": ("certo.engines.closure", "closure"),
    # `range` stays out on purpose: it needs `--var`, which is a decision
    # `ask` cannot make. `cycle` and `bind` need nothing, so routing them
    # is the whole point of having one entry point.
    "cycle": ("certo.engines.algebra", "dependency_cycle"),
    "bind": ("certo.engines.algebra", "lean_binding"),
    "covering": ("certo.engines.algebra", "covering"),
    "roles": ("certo.engines.algebra", "roles"),
    "step": ("certo.engines.algebra", "step"),
    "family": ("certo.engines.algebra", "family_max"),
    # `CoverSpec` answers two questions: `cover` checks one you have, and
    # `exists` asks whether any does. `ask` takes the first as the default,
    # because "is this a cover" is the question somebody writing a CoverSpec
    # has already decided to ask; `exists` is a different question about the
    # same object and is asked by name.
    "cover": ("certo.engines.algebra", "cover"),
    "exists": ("certo.engines.algebra", "exists"),
    "ideal": ("certo.engines.algebra", "ideal"),
    "eliminate": ("certo.engines.algebra", "eliminate"),
    "sos": ("certo.engines.algebra", "sos"),
    "number": ("certo.engines.algebra", "number"),
    "sweep": ("certo.engines.graphsearch", "sweep"),
    "shrink": ("certo.engines.shrink", "shrink_domain"),
    "sweep_domain": ("certo.engines.domain", "sweep_domain"),
    "cases": ("certo.engines.sat", "cases"),
    "synth": ("certo.engines.cegis", "synth"),
}


def runner_for(spec):
    """The (command, callable) that answers this spec, or (command, None).

    `None` means the command exists but needs a decision `ask` will not make
    for you -- `mixed` without knowing whether you want optimality proved,
    `compose` over a proof rather than a question.
    """
    import importlib

    command = command_for(spec)
    if command is None:
        return None, None
    # One command, two engines underneath, twice over: a finite domain and a
    # family of graphs are both `sweep` to a reader, and one program and a
    # whole family are both `reduce`. Routing on the command alone would hand
    # a parametric spec to the single-instance engine, which is how `ask`
    # would quietly answer a weaker question than the one it was asked.
    name = type(spec).__name__
    key = command
    if command == "sweep" and name == "DomainSpec":
        key = "sweep_domain"
    elif command == "reduce" and name == "ParametricSymmetrySpec":
        key = "reduce_parametric"
    where = RUNNERS.get(key)
    if where is None:
        return command, None
    return command, getattr(importlib.import_module(where[0]), where[1])
