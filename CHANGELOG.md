# Changelog

Notable changes per release. Dates are ISO. This project uses semantic
versioning; while the major is 0, a minor bump may change a certificate
payload — each such change says so and what still reads the old shape.

## [Unreleased]

## [0.41.0] — 2026-12-26

**Finite games on states, a clock that is obeyed, and refusals one can keep.**
One new command (63) and three new kinds (70); the schema stays 5 and no
existing payload changes. New API `ClosureSpec`, `AssignmentSpec.weights` /
`sense` / `complete`, `CoverSpec.max_size_each_step`, `Result.category`,
`Result.replayable`.

### Added

- **`certo closure`**: is every target of a finite game excluded, round by
  round, whatever the response? The shape of Kempe exchanges, reducible
  configurations and extensions of a precolouring. The model is DATA --
  positions, colours, which pairings a response may use, what is excluded from
  the start -- so `verify` rebuilds the targets, enumerates every response
  again and makes each exclusion lean only on earlier rounds. A target that
  resists gives a set of states no move excludes, certified the same way.
  `--rounds` replays exclusions found by another program; a system given as
  functions is certified over the table they wrote, with degree `relative`.
  Certificate `state_closure`; `examples/closure_birkhoff.py` (Birkhoff's
  diamond), `examples/closure_kempe_gap.py` (one that does not close).
- **Its Lean export** imports nothing: a checker, the theorem that a replay
  evaluating to `true` proves the conclusion, the data, and `decide +kernel`.
  Lean enumerates the responses itself; no `sorry`, no `native_decide`, no
  axiom beyond Lean's own.
- **`assign` with weights**: the best assignment and not the largest, with a
  price per item and per receiver that no assignment beats
  (`weighted_assignment`, `examples/assignment_weighted.py`).
- **A refused cover has a certificate** (`cover_refusal`,
  `examples/cover_refused.py`): the elements missed, repeated or foreign.
- **`max_size_each_step`** bounds every partition of a repair chain and names
  the step that breaks it; `max_size` alone still bounds the final one.
- **`category` and `replayable`** on every result: a refutation, a refusal of
  the data and an unanswered question were told apart only by reading the
  detail.

### Fixed

- **The time limit is a wall clock on products of integers.** z3 does not read
  its own there: two seconds asked became fifty. `prove`, `check` and the
  re-solving of their certificates now run that fragment in child processes
  that are stopped when the time is up. Three settings run side by side, and
  some questions that timed out now close.
- `docs/COMMANDS.md` said that a refused repair has no certificate; it has had
  one, `repair_refusal`, for several releases.

## [0.40.0] — 2026-11-12

**CEGIS without quantifiers, and a check that did not finish is not a bug.**
The 0.39 sessions -- about 110 of them, some 10 000 certificates replayed --
found no wrong answer, and most of what went wrong had one cause: the
`forall helpers` inside the counterexample search and inside its check. No
new commands (62) and no new kinds (67); the schema stays 5, every payload
change an optional field: `cegis.helper_witnesses`, `cegis.vacuous`. New API
`api.SelfCheckInconclusive`, `api.run(receipt_dir=)`,
`SynthSpec.CE_REALISABLE` / `CE_RELAXATION`, `scope["note"]`. New outputs
`meta["helper_search"]`, `meta["stalled"]`, `meta["input_domain"]`,
`meta["vacuous"]`, `meta["work"]`, and `phases_ms` split by step.

### Changed

- **The counterexample search asks no quantified query** when the helpers
  appear only in the correctness: an input no known helper value saves, then
  a helper value that saves it, until none does (a real counterexample) or
  every input is saved. The quantified query is the fallback after 64 tries.
  A shape where z3 answered `incomplete quantifiers` now finds its optimum in
  under a second (`examples/synth_helpers.py`).
- **The `cegis` certificate keeps the strategy** (`helper_witnesses`):
  `verify` checks that every input is saved by one of the recorded helper
  values with ONE quantifier-free query -- the same answer under load, where
  the quantified replay was not -- and falls back to the quantified check
  when they do not close. A witness must assign exactly the declared helpers.
- **An optimised synthesis counts every search at the top**: `iterations`,
  `counterexamples` and `trace` (each row with its `search`) are all of them;
  `last_candidate` keeps the search that found the optimum, and
  `better_value_refutation` gains the `inputs` that block a better value and
  the `decisive` few. Three sessions read `iterations: 1, counterexamples: 0`
  off runs of eight searches.
- **A cegis scope line says "the input domain"**, not "the bounded input
  domain": when the inputs are unbounded the check still covered them all.

### Added

- **`api.SelfCheckInconclusive`** -- a self-check that could not be FINISHED
  (z3 `unknown`, or the clock) raises this subclass of `SelfCheckFailed`
  instead of reporting a bug; the CLI says it on stderr without a bug report,
  and the reading is `UNCHECKED`. `api.run(receipt_dir=...)` writes the
  result, the certificate and the report there before either exception. The
  message lists each failing check WITH what it saw.
- **A vacuous synthesis is said**: a candidate whose domain is empty meets
  every contract -- headline `VACUOUS`, payload `vacuous`, and `verify` warns.
- **`meta["input_domain"]`** -- the inputs a found candidate's domain leaves
  unbounded; the reading then says "works on every input of the domain", not
  "on the bounded domain only".
- **`meta["stalled"]`** on an inconclusive synthesis: the step that did not
  finish (candidate, counterexample, helpers, quantified, domain verifier,
  rounds, clock), z3's reason, the round, the sizes, the rlimit spent and the
  candidate it was examining; `phases_ms` adds `search.<step>`.
- **`SynthSpec.scope["note"]`**, free text; `SynthSpec.CE_REALISABLE` and
  `CE_RELAXATION` for `counterexamples`, and the refusal names both.
- **`farkas` splits a conjunction** given as one premise into one row per
  conjunct (`name[1]`, `name[2]`, ...), and says before running that an
  EQUALITY goal is two inequalities to prove (or `prove`).

### Fixed

- **A self-check z3 could not decide was reported as a bug in certo** and
  turned the verdict `invalid`; its message named the check but not what it
  saw ("fails its own verifier: the core really is unsatisfiable").
- **`catalogue.commands()` returned an empty `help` for all 62 commands**.
- **Which named obligation a counterexample breaks** is decided without a
  quantifier once the input is concrete.
- **HiGHS 1.16 printed its banner to standard output** from its constructor,
  before any option could silence it: `--oneline` and `--json` gained two
  lines. Its construction and PuLP's HiGHS solves now run with the process's
  stdout pointed elsewhere.

## [0.39.0] — 2026-11-02

**A witness found elsewhere gets in, and an inconclusive says why.** The P1
the 0.34-0.37 sessions kept raising -- multipliers and Bernstein forests made
outside certo, checked by hand because there was no way in -- and the
parametric obligation several sessions called their universal one: a program
feasible on a whole domain by a family of bases. No new commands (62); one
new kind, `parametric_family` (67); the schema stays 5, every payload change
an optional field. New optional fields `NonnegSpec.multipliers`, `.witness`,
`.products`; `ParametricSpec.pieces`; `SynthSpec.domain_verifier`,
`.domain_verifier_version`; `InductSpec.facts`, `.initial`; new spec
`StrengthenSpec` (under `induct`); new outputs `why` and `meta["phases_ms"]`
on every result; new API `certo.build_info`, `certificate.entailment`.

### Added

- **`NonnegSpec(multipliers=...)`** -- constants on the region's conditions
  and their products (`"g*h*k"`, any order, up to six factors), CHECKED and
  not searched: each a known term and `>= 0`, the remainder certified by
  Bernstein, halving as `subdivide` allows. What fails is named. CLI
  `--multipliers JSON`, MCP `multipliers`.
- **`NonnegSpec(witness=...)`** -- an external Bernstein tree or FOREST
  imported and re-checked: `nonneg_leaves`' shape, certo's `{"tree": ...}`
  or a `polynomial_nonneg` certificate, or a path to any of them. Bound to
  the obligation first (polynomial, ring, box, region); the leaves must tile
  the box, turned into certo's tree by cuts no leaf crosses; every leaf
  recomputed, and the witness's own coefficients compared and the
  disagreements counted. CLI `--witness FILE`, MCP `witness_path`.
- **`NonnegSpec(products=3)`** -- products of three or more ACTIVE
  conditions built on demand when pairs are not enough. `verify` builds a
  product term from the conditions themselves.
- **`ParametricSpec(pieces=[...])`, certificate `parametric_family`** -- a
  program FEASIBLE on the whole box, by a family of bases: from each basis
  the exact solution `N(t)/D(t)` (Cramer with Bareiss' fraction-free
  elimination), `A N = D d` checked as a polynomial identity, `D` of one
  sign, `N >= 0` and every slack `>= 0` on the piece's region by Bernstein;
  the basis itself a checked claim; the pieces covering the box as the leaves
  of a tree of box cuts and frontier cuts (`g >= 0` | `-g >= 0`), walked by
  `verify`. `claim=` bounds the optimum on every piece. Solver-free;
  `verify --obligation` compares the program row by row.
- **`SynthSpec(domain_verifier=fn)`** -- a program that knows the real
  problem, called on every candidate the model accepts; a rejection excludes
  the candidate (and teaches its counterexample), each call's input hash,
  result hash and version joined to the trace. A `cegis_none` that rests on
  rejections says so: its degree is `relative`.
- **`StrengthenSpec`, under `induct`** -- CEGIS for induction: a true `P(k)`
  that is not inductive is strengthened by `Q_c(k)` from a template, the
  coefficients found by counterexamples grounded from the model, then `P and
  Q` proved by `induct`. The certificate records the strengthening and
  `verify` checks that what was proved implies `P`. None in the template is
  `template_too_small`, never a statement about P.
- **`InductSpec(facts=..., initial=...)`** -- a sequence given by a
  recurrence: the definitions as the theorem's hypotheses, premises of the
  step and base links, kept in the certificate, checked consistent and said
  on every verification.
- **`why` on every inconclusive result** -- `clock`, `resource`,
  `negative_coefficient`, `negative_point`, `physical_counterexample`,
  `template_too_small`, `rounding`, `solver_unknown`, `out_of_theory`,
  `unchecked` -- in `Result.why`, the JSON, `reading` and the CLI; and
  `meta["phases_ms"]` (construction, search, extraction, check, self_check)
  where the engine measures them.
- **The coverage map** -- `certo report --coverage` prints command x reason
  with counts and the sizes seen; `--json` adds `by_reason`, `by_why`,
  `by_version` and the map. Each coverage line now records its `reason`;
  lines written before are classified on reading.
- **A wheel that knows what it is** -- the build writes `certo/_build.json`
  (commit, clean tree, build date) into the sdist and the wheel;
  `certo --version` and `doctor` print it, `certo.build_info()` returns it.

### Fixed

- **`entails` read a solver's `unknown` as False**: a composed proof, an
  induction or a binding whose link z3 could not decide was INVALID. It is
  `inconclusive` with z3's reason; `compose` and `induct` say the link was
  not decided rather than wrong; and a nested certificate that could not be
  re-checked leaves its parent open, not failed.
- A region leaf whose remainder is zero accepted a negative degree.

## [0.38.0] — 2026-11-02

**An answer is valid, invalid or inconclusive -- never one for another.** The
bugs the 0.37 sessions and two outside reports found, none of them a false
certificate accepted, two of them a wrong answer given: an LP called
infeasible on the solver's word, and a re-check left `unknown` graded
invalid. No new commands (62) and no new kinds (66); the schema stays 5. New
optional field `SynthSpec.original`; new outputs `verification` and `reason`
(`verify`), `reading` (results, CLI `--json` and MCP), outcome
`OBJECT_EXHIBITED`, `solver_was_wrong`, `counterexamples_in_original`; new
API `certo.lp_view`, `certo.nonneg_leaves`, `Poly.to_sympy`.

### Fixed

- **`opt` answered `unsat`, conclusive, with no certificate** when the solver
  said infeasible and no Farkas ray could be rebuilt -- `exact_required` or
  not. On two programs a user then showed feasible with exact weights. A
  program of up to 40 000 entries is now decided by certo's exact simplex: a
  Farkas ray, certified, or the proof that none exists and the exact optimum
  (`solver_was_wrong`). Larger, it is `inconclusive`.
- **A re-check that z3 left `unknown` was graded `invalid`**, exit 1 (unsat
  cores, `cegis`, `cegis_none`, `synth_optimum`). It is `inconclusive`, with
  the reason, and `verify` exits `2` -- the code the README always gave for
  inconclusive, which `verify` had not honoured for a timeout either.
- **`same_obligation` of a `ParametricSpec` with `primal=` and a claim**
  reversed the claim's direction (a regression of 0.37): a primal bounds a
  minimisation from above. Reported in eight sessions; the binding was being
  avoided by hand.
- **A cover found and checked read `THEOREM_PROVED`** beside `evidence:
  feasible`. It is `OBJECT_EXHIBITED`: an object you have, not shown optimal.
- **A SAT search the clock stopped was `resource_exhausted`**, and its detail
  -- like the binary's and pysat's -- was Spanish whatever the locale. It is
  `timeout`, localised, and says what to try.
- **A certificate built by hand with `Fraction`s** (`farkas_ray_certificate`,
  ...) could not be written: `to_dict`, `to_json` and `digest` now write exact
  numbers as `exact.serialize` does. A certificate of plain data serialises
  and digests exactly as before.

### Added

- **`reading`**: `solver_status`, `verification` and `conclusion` apart, in
  `--json` and the MCP -- three answers a reader had to tell apart by
  convention.
- **`--cert` refuses a name that differs only in case** from a file in the
  folder (one file on Windows and macOS: reported four times), and says when
  it replaces a certificate of another obligation.
- **`certo.lp_view(result)`**: an LP answer typed -- `optimum`, `feasible`,
  `bound`, `infeasible` -- with only the fields it has. `as_leq_system()`
  returns named fields; the fourth names the ROWS.
- **`lint`**: hypotheses inside an implication goal (`core` sees none), a
  negated goal used to find an object, and an `IdealSpec` claim that expands
  to zero (the `ideal` result says it too).
- **`certo.nonneg_leaves(cert)`**: a `polynomial_nonneg` certificate as its
  leaves -- exact boxes, degrees, multipliers -- the walk `verify` makes.
- **`SynthSpec(original=...)`**: each counterexample evaluated against the
  real domain; the result says how many lie outside the relaxation's.
- **`Poly.to_sympy`**, the way back from `Poly.from_sympy`.
- An unsat core's check says it RE-SOLVES the core with z3, and points to
  `prove --drat` for a boolean core checked without a solver.

## [0.37.0] — 2026-10-23

The bugs the 0.36 sessions reported, a DRUP checker that finishes, and one
answer to "does this prove my claim". No new commands and no new kinds; the
schema stays 5. New optional fields: `NonnegSpec.degree`; new outputs `claim`
(`verify`), `bernstein_degrees` and `region_terms` (`nonneg`), outcome
`UNCHECKED`, `ignored_deletions` in a proof check.

### Fixed

- **`synth` with `minimize=-k`** was proved and then refused by `verify`: the
  value was printed `(- 1)` and compared with the numeral `-1` unsimplified.
- **`same_obligation` refused a correct synthesis or model contract** now and
  then: the canonical form was z3's printer, which names its `let`s by
  internal ids, and those are recycled once a term is freed. Formulas are now
  printed as a DAG numbered by its own traversal. A construction written by
  0.36 still reads: its recorded digest is recomputed both ways.
- **`same_obligation` of a `ParametricSpec`** compared parameters, objective
  and constraints only: a bound for a maximisation bound a minimisation spec.
  Sense, witness (dual or primal), free columns, region, box and the claim are
  now compared.
- **An `AtlasSpec` whose claim differed** raised `ValueError` instead of
  naming the difference.
- **`CNF.add` accepted a literal of an undeclared variable**, which DIMACS then
  read as another formula. Refused, naming `cnf.var`.
- **`linear_system`'s `kernel_dimension`** was the size of the basis returned
  (0 for an inconsistent system); it is now `columns - rank`, with
  `kernel_basis_returned` beside it.
- **`cases` threw an UNSAT proof away when its check ran out of time** and
  answered `error`. The certificate is kept: `INCONCLUSIVE`, outcome
  `UNCHECKED`, and the detail says how long would finish it.
- **`verify` stopped by the clock** said "which the failures above refute":
  nothing was refuted.
- **A DRUP proof cut mid-line** passed with a shorter last lemma; a line that
  does not end in `0` is refused.
- **Exact numbers over 4300 digits**: Python's int/str cap stopped writing and
  reading them. The command line and the MCP server lift it in their own
  process; `certo.exact.unbounded_digits()` does it for a host.
- **A sympy expression** failed as `'Add' object has no attribute 'get_id'`.
  It is read exactly where the ring is known (`Poly.from_sympy`); elsewhere a
  `TypeError` names the type.

### Changed

- **The DRUP checker** watches two literals and checks backwards, the core
  only. The built-in CDCL halves its learnt clauses by LBD past 2000
  conflicts and logs each deletion. 9 pigeons in 8 holes: solved in about 50 s
  (was 180) and checked in about 80 (0.36 had not finished in 600). A
  deletion of a clause that forced a level-0 value is ignored, as in
  drat-trim, and counted.
- The optimum of a synthesis says it is optimal **for the constraints as
  written**, not a constant of the problem they model.

### Added

- **`verify --obligation SPEC --expect CLASS --complete`**, and `expect`,
  `complete` in the MCP `verify`: `claim`, with `proves_claim` true, false
  with its reasons, or null when no obligation was given.
- **`NonnegSpec.degree`**: the Bernstein test at a degree above the
  polynomial's. The result names the degrees used and every region term.

## [0.36.0] — 2026-10-20

**Results say what they are, and a construction checks what it means.** A
core selector and an adversary reduction; typed outcomes; bindings for nine
more certificate families; six findings of an external review of 0.35.0, the
bugs the 0.35 research sessions reported. No new commands (62) and no new
kinds (66); the schema stays 5. New optional fields: `claim_scope`
(`lp_dual`), `integer_tightened` (`farkas`), `occupied`, `occupied_from`
(hosting), `declared_only`, `required_backing` (cegis), `cuts`
(`CoveringSpec`); new outputs `outcome`, `established`,
`assignment_feasible`, `edge_disjoint_realization_verified`,
`obligation_binding`, `backed_parameters` / `unbacked_parameters` /
`declared_only_parameters`. A construction certificate of 0.35.0 still reads.

### Fixed (an external review of 0.35.0: construction contracts)

- **`hosting` with a graph counted per host, not per edge**: two names for
  one base on two hosts, the same triangle reached from two bases, or a base
  that is another piece's spoke passed. The pieces are now rebuilt and every
  edge of the graph is used at most once (and not if already `occupied`).
- **A binding to an obligation was read, not computed**: `same: true` with a
  null fingerprint tied a valid certificate of A to B. `verify` now
  recomputes the certificate's fingerprint and requires the obligation's,
  non-null and equal; a kind that keeps only a core gives
  `obligation_binding: unsupported` and a relative step.
- **`glue` accepted an owner that was not the declaring block** (crossed
  owners passed).
- **Labels were merged by their text** (`1` and `"1"`: a path read as a
  triangle) in `ConstructionSpec` and in `AssignmentSpec`; they are refused.
- **Fields inside a step were not strict**: an unknown field (`targte`) was
  ignored and a nested float reached `int()` (a target of 1.9 checked as 1).
  Each contract has a schema; counts are naturals; floats are refused at
  every depth, in `dataspec` too.
- **`cegis` let one backed parameter cover for another**: every parameter is
  now backed or declared unbacked by name.

### New (an external report on 0.35.0: FIRE)

- **`core_selector`**, a construction contract: the PEO checked, the maximal
  bags derived from it, EVERY core of a size evaluated -- `core_found` or
  `no_core` (each core with the adversary that breaks it). A declared
  catalogue of bags must be the derived one. Example:
  `construction_core_selector.json`.
- **`adversary_reduction`**: a witness map, each witness simplicial and
  seeing no more than its vertex (`N(w) - {x}` within `N(x)`), checked edge by
  edge; a selector then asks only the witnesses, for the omissions objective.

### MCP

- `verify(..., tamper=true)`: the forgery batteries (fields, structural,
  coherent) as data -- `--tamper` was CLI-only.
- `dsl_guide` lists every `ConstructionSpec` contract with its fields, and
  `find` indexes them (`contract:core_selector`, ...), derived from the
  checker's schemas.
- Every answer carries `outcome`; `compose` returns a construction's steps.

### Fixed (the 0.35 research sessions)

- **`same_obligation` answered `None`** for `synth_optimum` (and every
  synthesis kind), `ratio_bound` and `resultant`, and was asked for `peak`,
  `step` and `parametric`: all nine now compare part by part, with
  fingerprints. A synthesis contract is compared after re-reading its SMT-LIB
  in one context (the same formula printed `$x18` in one run, `$x11` in another).
- **`SynthSpec.scope` was checked when the engine ran**; a free text in
  `counterexamples` is now refused when the spec is made.
- **The clock in `nonneg` now reaches the expansion** to the unit box and the
  grid of candidate points, not only the tensor.
- A resultant's outcome is `ALGEBRAIC_CONDITION_DERIVED`, not a bare
  `satisfiable`.
- `CoveringSpec(cuts={"x": [...]})`: start at declared frontiers rather than
  halving until an overlap resolves.

### Fixed (an external report on 0.35.0)

- **Notes that contradicted the check**: a linear `unsat_core`, verified by
  Farkas fractions, said "requires re-solving"; an exact LP with a zero
  objective said "optimality certified". The note is now chosen from the
  payload's evidence, also for a certificate read back.

### New

- **`outcome`** on every result (`Result.outcome`, `--json`, MCP): what it IS,
  typed -- `THEOREM_PROVED`, `FINITE_DOMAIN_COVERED`, `FEASIBLE_POINT`,
  `INTEGER_OPTIMUM`, `PARAMETER_SYNTHESIZED`, `PHYSICAL_WITNESS_VERIFIED`,
  `CONSTRUCTION_VERIFIED`, `UNIVERSAL_WITH_IMPORTED_THEOREM` and the rest
  (`certo.outcome.STATES`) -- read from verdict, command, certificate and
  metadata, never from prose.
- **`farkas` over the integers**: a strict row linear over `Int` variables is
  tightened (`t < 0` as `t <= -1`) when the real relaxation has no
  certificate, recorded in `integer_tightened` and re-derived by `verify`.
- **`claim_scope`** in `lp_dual` certificates, recomputed by `verify`.
- **Typed numbers**: `opt` gives `relaxation`, `integer_solution`,
  `integer_bound`; an optimised `synth` gives `last_candidate` and
  `optimization` (`total_rounds`, `improvements`, the searches, the
  better-value refutation). The old keys stay.
- Each construction step reports what it `established`, typed (object,
  coverage kind -- a lift's cover is a triangle transversal, not an edge
  partition -- verified cost, dependencies, unproved bridges).
- Forgeries of MEANING in the adversarial battery: the numbers kept, the
  object changed, the summary recomputed by the forger.

## [0.35.0] — 2026-10-19

**Contracts across a construction; seven defects of 0.34 fixed; the scope of
an LP typed; physical conflicts in `assign`.** No new commands (62); one new
kind (66): `construction`. The schema stays 5; new optional fields:
`resources` and `physical` (`assignment`).

### New

- **`ConstructionSpec`, run by `compose`**: graphs and resources under stable
  names, and steps that are contracts over them -- `lift` (resources carried
  from a child graph to its parent, the final packing and cover REBUILT and
  checked), `catalogue` (every one-vertex extension generated by the checker
  and mapped by an isomorphism or excluded by a forbidden induced subgraph;
  one omitted extension invalidates it), `credit` (owners partitioning the
  bases, every local state declared and covered, one cut distribution, the
  global sum in fractions), `hosting` (a matching per host, tied to the
  graph's edges), `glue` (ports consumed once, one owner per interior, no
  perforated cover taken for a closed one, a joint value only from a global
  witness), `certificate` (embedded, verified, tied to its obligation),
  `cegis` (a synthesised parameter backed by a certified resource), `charts`
  (an atlas: leaves recomputed, each chart's certificates tied to its
  selectors) and `substitution` (a change of coordinates with its
  denominator, inverse and inclusion checked). One `construction`
  certificate, re-derived by `verify` from its own file. Two examples:
  `construction_split.json` and `construction_charts.json`.
- **`AssignmentSpec(resources=...)`**: no resource twice on a receiver. The
  relaxation's optimum that repeats one is named as such, not as a physical
  packing; a physical assignment is found and checked beside it.
- **Typed LP scope**: `meta["scope"]` is `optimum`, `feasible`, `bound`,
  `float_candidate` or `infeasible`. A zero objective now reports an EXACT
  FEASIBLE point, not an optimum, in `opt` and in `verify`.
- `same_obligation` binds `sos` certificates to their `SOSSpec`;
  `same_program` binds a `farkas_ray` to its program.
- Polynomials as text in data specs (`certo.polynomials.parse_text`): exact
  numbers, names, `+ - * /`, `^`, parentheses -- nothing else is read.

### Fixed

- **A region's products were named in the spec's order** (`g2*g10`) and
  looked up in the verifier's (`g10*g2`): valid `nonneg` certificates failed
  their own self-check. Names are now canonical, a condition named with `*`
  is refused, and a certificate written by 0.34 still reads.
- **`nonneg` ignored `--timeout`**: the Bernstein tensor and the simplex of
  the multipliers now look at the clock, and a run stopped by it is TIMEOUT
  (and a verification stopped by it, inconclusive).
- A `Fraction` carrying `gmpy2.mpz` parts crashed exact elimination
  ("cannot create fmpz/fmpq"); foreign exact rationals are now read exactly
  (a `gmpy2.mpq` was rounded to a denominator of 10^12 before).
- A sum built with `+=` over 1500 terms passed Python's recursion limit when
  read; the reader is now iterative.
- `synth --prove-candidate --oneline` (and `--json`) printed the search's
  line while writing the combined certificate; they now print the combined
  result, the one the file holds.
- A constant polynomial needed a box in `nonneg`; its sign is now read.
- `same_obligation` answered `None` for `sos` certificates.
- **A clean install on Python 3.12+ could not `import pulp`**: PuLP 4.1.0
  (like 4.0.1) imports numpy without declaring it. certo now declares
  `numpy` there.
- With CBC through PuLP 4, an infeasible LP came back "Undefined" and
  inconclusive; an exact Farkas ray is now sought and, checked, settles it.

## [0.34.0] — 2026-10-17

**CEGIS finds functions and says which counterexamples decide; branch and
bound takes your incumbent and runs twice as fast; options tested in
combination.** No new commands (62) and no new kinds (65); the schema stays
5. New optional field: `decisive` (`cegis_none`).

### New

- **Templates in `synth`** (`certo.templates`: `polynomial`, `combination`):
  the found object is a function, named in the result, optimised and proved
  unbounded with `--prove-candidate`.
- **Decisive counterexamples**: a minimal set that forces "none" (or "nothing
  better"), checked by `verify` -- alone sufficient, none removable.
- **`mixed --prove-optimal --incumbent FILE` and `--progress`**, and the same
  through `certo.api.run("mixed", spec, prove_optimal=True, ...)`.
- **`DivisibilitySpec` for `solve`**: the incidence matrix built for you, Q and
  Z, and the obstruction when Q says yes and Z says no.
- **`CERTO_WORKSPACE_EXTRA`**: extra directories the MCP server may read.
- **Every option in combination** is now tested: `synth`, `cover`, `nonneg`,
  `step`, `covering`, `compose`.

### Faster

- A branch-and-bound node on the 1048-column packing: 0.92 s to 0.45 s.

### Changed

- `certo report` writes to the user's data directory by default.

### Fixed (0.33.1, never published on its own)

- **`synth --prove-candidate` after an optimised synthesis** (`minimize` /
  `maximize`) ended with `KeyError: 'implementation'`: the `synth_optimum`
  certificate keeps the candidate in the half that found it. The CLI, the
  MCP tool and the verifier of the combined `synth_proved` certificate now
  read the candidate from either shape (`cegis.implementation_of`).

## [0.33.0] — 2026-10-16

**HiGHS spoken to directly, a step between bounds checked, a packing by
table.** One new command (62): `step`; one new kind (65): `bound_step`. The
schema stays 5; new optional fields: `problem` and `maximum`
(`recurrence_table`).

### New

- **HiGHS through `highspy`, not PuLP**, for every continuous solve: the
  optimal basis feeds the exact route (one elimination on it, before any
  rounding), duals oriented by strong duality, Farkas rays sought on an IIS's
  rows, and branch and bound started from HiGHS's MIP incumbent (re-certified
  by `mixed`) with HiGHS's bound reported as `solver_bound`.
  `CERTO_HIGHS_DIRECT=0` restores the PuLP route.
- **`certo step`** (`StepSpec`): from `D <= f` and substitutions `x <= u`,
  does `D <= g` follow on a box? Monotonicity, ranges and the comparison, each
  a certified sign (`bound_step`, solver-free); a wrong step with its point
  and the bound that does follow.
- **`cover --maximum` by the packing recurrence** up to 62 elements,
  solver-free; `--sat` keeps the SAT route.
- **Coherent forgeries in `verify --tamper`**: the claim changed with its
  metadata fixed to match, all caught.
- **`certo.existence.estimate_cliques`**: the size of a clique LP before it is
  built -- columns, non-zeros, dense and sparse memory.
- `verify --obligation` ties a standalone `farkas_ray` to your program.

### Fixed

- A Farkas proof of a claim was labelled a refutation of the hypotheses; it is
  a proof.

## [0.32.0] — 2026-10-16

**Every engine within its budget, a search that says what is not there,
conditioned coverings, roles moved on one graph, and the best candidate.**
Two new commands (61): `covering` and `roles`; three new kinds (64):
`conditioned_cover`, `role_transport`, `synth_optimum`. The schema stays 5;
new optional fields: `profiles` (`affine_semigroup`), `cleared`
(`polynomial_nonneg`), `pending`, `needs`, `not_closed` (`proof`).

### Fixed

- **Seventeen engines ignored the time budget** (`semigroup`, `number`,
  `shrink`, `parametric` among them): each now runs under its `timeout_ms`
  and the run's deadline, stops inside its loops, and a test runs every one
  past its deadline. `semigroup` keeps what it decided.
- **A semigroup's status read as one answer for many questions**: each point
  now says `member`, `not_member` or `undecided`, and the scope says these are
  COUNTS, not physical objects.

### New

- **`certo covering`** (`CoveringSpec`): a box, conditions and alternative
  obligations; the leaves, each with its reason, tile the box, boundaries
  included (`conditioned_cover`, solver-free). Unresolved leaves are listed; a
  point where everything fails is a counterexample.
- **`certo roles`** (`RoleSpec`): roles exchanged on one graph without
  changing it -- the automorphism, and each declared property before and after
  (`role_transport`, solver-free).
- **The best candidate**: `SynthSpec(minimize=...)` / `maximize`, certified by
  the candidate and the refuted search for a better one (`synth_optimum`).
  `correctness` as `{name: formula}` names which obligation each
  counterexample breaks.
- **Prerequisite chains** in `compose`: `ProofSpec.pending(...)` and
  `lemma(..., needs=[...])`; a theorem resting on a pending prerequisite is
  NOT CLOSED, said as the verdict.
- **Semigroup profiles**: the least value of a free coordinate with the point
  in S, every smaller value excluded.
- **`NonnegSpec(clear_denominators=True)`**: the sign of the denominator
  proved on the box, and the numerator certified with that orientation.
- **Why a question did not settle**: a `timeout` or `unknown` from `prove` or
  `check` reads the theory, floors, products and the hypotheses that bring
  them, and says what to try (`meta["hardness"]`).
- **`find` answers with a verdict** -- `found`, `not_available` (why, and what
  instead) or `not_in_certo` -- each result with its confidence, what it does
  not establish, an example and the call for the CLI, MCP and the API;
  `find --spec FILE` says what can be done with a spec. Spec methods indexed.
- `verify --obligation` covers `atlas` and `covering` certificates, and a
  `nonneg` with cleared denominators.

## [0.31.0] — 2026-10-13

**Inputs kept as written, and a certificate tied to its obligation.** No new
commands (59) and no new kinds (61); the schema stays 5. New optional fields:
`cleared` (`ideal`) and `scope` (`cegis`, `cegis_none`).

### Fixed

- **A binary variable kept its bounds only above.** `variable("x", 1, 1,
  kind="binary")` came back as `(0, 1)`, and `opt` certified the minimum of a
  program where x could be 0. The bounds are now intersected with {0, 1}; an
  empty range is refused.
- **Hypergraph and cover labels that print alike were merged.** `[1, 2]` and
  `["1", "2"]` became one hyperedge (a matching of 2 reported as 1), and a
  JSON spec read `"1"` as a number. Labels stay as written, and two different
  elements with the same printed identity are refused before any verdict.
- **A hypergraph with no hyperedges** (a triangle-free graph) is nu = tau = 0
  with its certificate, not an error.
- **The API ran a `HypergraphSpec` as its LP under every command**, so
  `api.run("cover", h, maximum=True)` was refused; it is now read by the
  command, and `cover` takes `minimum`, `maximum` and `sat` in the API too.
- `verify --spec` with the right hash at another path no longer warns that
  the spec is gone; it says the file moved.
- `synth`'s `on_round` is also called for the accepted round.

### New

- **`ideal --clear-denominators`**: `N / D` certified as `N`, each `D`
  recorded in `cleared` and assumed non-zero (`relative`), checked by
  `verify`.
- **`verify --obligation SPEC`** and `certo.obligation`: is a certificate
  about THIS obligation -- ideal, nonneg, cover, CNF, LP, or a `prove` proof
  hypothesis by hypothesis -- with a canonical fingerprint. A valid
  certificate of `0 = 0` standing in for a claim is named.
- **Evidence classes** on every result, the card and `status`: proof,
  refutation, identity, sign, counterexample, witness, feasible, LP optimum,
  optimum, relaxation bound, finite check, synthesis, composition, ...
- **`SynthSpec.scope`**: the model searched, what is over-approximated, and
  whether counterexamples are realisable, said by the certificate.

## [0.30.0] — 2026-10-09

**Optima by SAT with a proof, faster exact arithmetic, and a program tied to
its certificate.** No new commands (59); one new kind (61), `sat_optimum`;
the schema stays 5.

### New

- **`cover --minimum --sat` and `cover --maximum`**: the optimum of a cover,
  partition or packing (a hypergraph matching) by SAT -- pysat proposes, when
  installed -- certified by the chosen parts, counted, and a DRUP proof
  refuting certo's own encoding of the bound beyond it (`sat_optimum`).
  `--minimum` takes this route by itself past 62 elements.
- **`exists` takes a transversal `HypergraphSpec`**: `--max-parts k` refuted
  is tau > k, by DRAT.
- **`LPSpec.to_data()`**: the program as a JSON spec, bounds and kinds kept;
  **`certificate.same_program(cert, spec)`** names what differs between a
  certificate's program and yours.
- `VerifyReport.method`; `LPSpec` points `.var()` and friends to their names;
  a DRAT refutation with no steps says unit propagation closes it.

### Faster

- **The exact simplex in GMP rationals** (`gmpy2`, optional): the same
  answers, measured 3.9 times faster. **FLINT** solves the exact systems of
  the float-basis route and multiplies large integer matrices for `matrix`.
- **Branch and bound keeps a node's Farkas ray only** -- sparse, never
  serialising the dense matrix twice per infeasible node -- and reads its
  discrete variables without walking every column.

## [0.29.0] — 2026-10-09

**The least concentrated optimum, the best constant, both signs of an
objective, and hypergraphs.** No new commands (59) or kinds (60); the schema
stays 5.

### New

- **`opt --diffuse`**: among the optimal solutions, the least possible
  largest joint load of a pair of resources, certified by the dual of a
  second program that holds the optimum -- whether a concentrated support is
  this solution's or every optimal one's.
- **The best constant on a refutation**: a refuted bound on one variable,
  with linear hypotheses, comes back with the constant they do give and its
  `variable_range` certificate (`best_constant`).
- **`HypergraphSpec`** (matching, transversal; JSON too) under `opt`, `mixed
  --prove-optimal` and `cover --minimum`; `triangle_packing` and
  `triangle_cover` give nu(G) and tau(G).
- **`cover --minimum` with the LP bound** and the gap, in one output.

### Fixed

- **A minimisation's objective, both ways**: `opt` and the card give the
  declared value and the canonical one the certificate stores, with the sense;
  a harness read `-1/8` for a minimum of `1/8`. The card says `exact: false`
  for a valid `partial` certificate.
- The card no longer counts an LP's row names as hypotheses used.

## [0.28.0] — 2026-10-08

**Negatives and Boolean refutations as certificates, an ideal you can steer,
and Lean reading the declaration a binding names.** No new commands (59);
three new kinds (60): `propositional_refutation`, `recurrence_table`,
`repair_refusal`. The schema stays 5, with optional fields (`eliminated`,
`nonzero` on `ideal`; `lean`, `mode` on `lean_binding`).

### New

- **`prove --drat`**: a Boolean core -- incidences and counts `Sum(If(b, 1,
  0)) <= k` included -- encoded by certo and refuted by a DRUP proof that
  `verify` checks by unit propagation, with no solver in the trusted base.
- **`cover --minimum`**: the minimum number of candidates partitioning (or
  covering) a universe, proved by a recurrence over masks whose whole table
  is the certificate -- optimality and exhaustiveness, solver-free.
- **A refused repair is a certificate** (`repair_refusal`): the step and the
  reasons, re-derived by `verify`.
- **`ideal`**: SUPPLIED cofactors checked with no search; linear definitions
  eliminated first and the cofactors lifted back to the original equations,
  each substitution replayed by `verify`; `nonzero` denominators as declared
  obligations (relative degree, owed in `status`); `--progress`.
- **`bind` with Lean**: the elaborated type, its hash and its axioms are
  recorded; a binding without `discharges` asks Lean's kernel whether the
  declaration's type IS certo's export of the certificate -- PROVED and
  `kernel_checked`, or REFUTED. `verify --elaborate` asks again.

### Fixed

- **`export --theorem NAME` declared `Certo.NAME`**: the exporters' namespace
  wrapped the named theorem. Named theorems are written outside it.
- **The exact LP from the float basis reads the matrix sparsely**: a 66 017 x
  218 program certified its exact optimum (218) where 0.27 stopped partial at
  its budget, never building the dense matrix.

## [0.27.0] — 2026-10-08

**What a result is, one clock for a run, and an exact LP that closes.**
No new commands (59) or kinds (57); the schema stays 5, with one optional
field on every kind (`card`).

### New

- **The card.** A spec declares its result's role (`consumer`, `existence`,
  `refutation`, `finite_check`), the link of the chain it belongs to, and
  what it is still PENDING on: `s.role(...).link(...).pending("CP7")`, on
  every spec type, or `"card": {...}` in a JSON spec. The certificate
  carries it (optional field `card`, in the digest); `verify` prints the
  card -- kind, degree, role and link, scope, hypotheses used and cited,
  what is NOT established here, and the provenance (producing and verifying
  versions, schema, id; interpreter and package in `--json`, the MCP and the
  API). All of it labelled DECLARED: nothing about it is checked.
- **Aggregates that say how much is checked.** `status` counts the degrees
  (with `--verify`), the declared roles, and how many certificates rest on
  something pending -- a PASS there is conditional -- and lists pending
  dependencies and cited hypotheses with what is still owed. `--oneline`
  adds a seventh field, `pending=k`, only when there is something pending.
- **The regime that matters.** `s.regime("l_ge_6", l >= 6, integers=["l"])`
  declares where the result is meant, which is not a hypothesis; `prove`
  reports for each regime whether the hypotheses are inhabited there or
  EMPTY (the theorem vacuous where it was meant). `check --hypotheses-only
  --regime NAME`, and `--integers`.
- **One clock for a run.** `--deadline` (and each MCP call) sets a run
  deadline that every solver call, the engines with clocks of their own
  (`ideal`, the exact LP, `profile`, CEGIS), sweeps and branch and bound
  read: a run stops with TIMEOUT and what it had -- a sweep with the items
  not reached named, branch and bound with its frontier certificate --
  instead of being killed. Children (`geng`, `cbc`, `lake`) end with certo.
  The hard stop stays as the backstop. `--timeout-ms` keeps its meaning.
- **The MCP server under a watchdog.** Each tool call has a run deadline
  (`CERTO_MCP_CALL_S`, 600 s); a call that does not come back is answered
  without it, and past two such calls still running the server refuses new
  work until they end (`CircuitOpen`).
- **`cliques_of`**: every clique of a graph as a candidate, for "no
  partition into k cliques" (`examples/clique_partition.py`).
- **FLINT for large polynomial products** (`fmpq_mpoly`), exact, with the
  Python loop as the fallback (`CERTO_NO_FLINT=1`): the parametric examples
  run in 8.2 s instead of 11.7.

### Fixed

- **The exact LP on a large degenerate quotient closes.** A 4130-column
  program never certified in a two-minute budget; the float dual is basic,
  and its basis is now solved exactly (denominators past the ladder, 2598216
  here), the primal from the float support: 3.5 s, verified complete. The
  exact simplex solves a wide program as its primal, pivots sparsely, and its
  phase 2 keeps the deadline (it ran past budgets).
- **A Farkas core with an equality failed its own self-check.** An equality
  is two rows and one name; requiring a name per row made `prove` report
  INVALID for a correct proof.
- A `check` model was labelled with a CNF witness line whose `{n}` and
  `{names}` were never filled.
- Branch and bound stopped by the run's deadline before its first design
  says so, instead of blaming the residual LP.

## [0.26.3] — 2026-10-07

**Corrections from four reports on 0.26.2, two of them wrong answers.**
No new commands (59); one new kind (57), `cegis_none`; the schema stays 5.

### Correctness

- **`synth` said "no object exists" for a spec that has one.** The search
  learned `behavior AND correctness` at each counterexample; when the domain
  depends on the implementation (`x >= k`), that excluded every candidate
  the counterexample is not an input of -- `k = 1` was refuted by `x = 0`,
  found against `k = 0`. It learns `behavior IMPLIES correctness` now. Never
  a false PROVED: the found object is always re-checked.
- **`prove_candidate` refuted a correct candidate** when `universal_behavior`
  mentions an implementation variable: the domain kept it free, so the
  obligation read "for every k". The candidate is substituted in the domain
  too (a user's report, with the workaround that confirmed it).
- **A `capacity_profile` source's `value` and `parameter_load` are checked.**
  Both are derived from the masses and shown to the reader; changing 108/5 to
  0 verified as complete.

### Fixed

- **`capacity_profile` finds a profile from a degenerate endpoint dual.** A
  dual optimal at an end but not the profile's line crossed the other line AT
  the end, and the bisection ran to its depth limit ("nested deeper than any
  real profile"). A line equal to the profile at both ends covers the
  interval, by concavity, and prices it.
- **`capacity_profile` keeps its time budget.** `limits` was taken and never
  read; the search and each of its linear programs now stop at the clock --
  TIMEOUT, `stopped_by: time`, no certificate.
- **`prove_candidate` takes the candidate in either shape**, `{name: value}`
  from `meta` or `{name: [sort, value]}` from the certificate, and refuses
  an unknown or missing name by name instead of `cannot unpack`.
- **`Certificate.to_dict()` returns a copy.** It handed out the payload
  itself, so editing "its" dict edited the certificate.

### New

- **A synthesis negative carries a certificate**, `cegis_none`: the
  constraints with the contract instantiated at each counterexample are
  unsatisfiable, and the counterexamples assign inputs only. `synth` results
  also print their scope -- the bounded input domain, or the implementations
  and inputs a negative is about.
- **`export --lean --theorem NAME`**: a named `theorem` instead of an
  anonymous `example` (`NAME_k` for several; the namespace for a semigroup),
  checked for correspondence as before and compiled in the Lean gate.

## [0.26.2] — 2026-10-06

**From a user's report on 0.26.1: one fix and the frictions around it.**
No new commands (59) or kinds (56); the schema stays 5, with one optional
field (`citations` on `unsat_core`).

### Fixed

- **A binary is 0..1 however it was declared.** `variable(kind="binary")`
  set the bound, but `kinds[v] = "binary"` written into the dict left it at
  `(0, None)`: `mixed --prove-optimal` answered "no upper bound" for a 0-1
  variable, and the relaxation was of an unbounded program. The bound is
  settled wherever a search or a certificate reads it, and an integer with
  no bound says how to give it one.

### New

- **A refutation says what it suggests about the spec.** A counterexample
  that is not integral, for variables declared real, says so and how to
  declare integers (a value like `nu = -1/2` for a count is often spurious);
  a refuted claim that bounds a quantity by a constant points to `certo
  range`, which gives the best constant with its certificate.
- **`assume(name, expr, cite="...")`.** A hypothesis that is a published
  result carries its source. The certificate lists the cited hypotheses it
  used (optional field `citations`), and `verify` names each as external and
  not audited. The degree is unchanged: it is about the implication, which
  is checked.
- **`--oneline`**: one tab-separated line -- verdict, status, kind, digest,
  certificate path, detail -- for scripts, on every command and on `verify`.
- **Orphaned MCP servers.** A server now exits when the client that started
  it is gone (a parent that exits in the first seconds is a launcher, and is
  not watched; `CERTO_MCP_NO_PARENT_WATCH=1` turns it off). `certo mcp
  status` marks the orphaned ones, `restart --yes` stops them with the stale
  ones, and `certo doctor` counts the servers running, stale and orphaned.
  A user found 28 alive at once.
- **`find` says what `cover` is not.** A search for a hitting set,
  transversal, vertex cover or set cover is told that `cover` partitions a
  graph into cliques, and how to write those as a 0-1 program for `mixed
  --prove-optimal` or `opt`.

## [0.26.1] — 2026-10-04

**A soundness fix and honest rejections, from four reports on 0.26.0.**
No new commands (59) or kinds (56); the schema stays 5.

### Soundness

- **A `none` linear system accepted any domain.** Edited to say "2x = 1
  has no REAL solution", it verified by the INTEGER argument -- the branch
  read every domain but "rational" as the integers. The domain and the
  status are validated before any branch now.

### Fixed

- **No rejected certificate keeps an affirmative summary.** A rejected
  `ideal` said "the claim vanishes on every common root", a rejected cover
  "7 parts covering 20 elements exactly once each" -- built from the
  payload's declarations. `verify` writes the summary of every rejection from
  the first check that failed, and labels what the certificate CLAIMED.
- **`ideal` keeps its time budget.** `max_pairs` bounded the steps, not
  what a step cost: a 3-second ideal ran ten minutes. The clock is checked
  inside the reductions; past it, TIMEOUT (`stopped_by: time`), told apart
  from the pairs budget.
- **The exact LP reconstruction keeps the time budget.** It bounded only
  the floating-point solve: a 4130-column quotient ran past a 60 s budget by
  more than a minute. One clock now covers the call; past it the answer is
  the floating-point one, said so (`stopped_by: time`), or with
  `--exact-required` a TIMEOUT with no certificate.
- **A rejected `lp_dual` names the row**: "row cap: load 3 > bound 2, excess
  1", a `>=` row in its own orientation and name (not `name_geq`), and for
  the dual the variable that falls short -- the request repeated most in one
  report.
- **CEGIS keeps the helpers existential.** The contract is exists impl .
  forall input . exists helper; the counterexample search left the helpers
  free -- an input where SOME helper failed -- so `h = x` never converged
  (a user's probe). Never a false PROVED: "no input fails for any helper" is
  the stronger statement. The search, `verify` (with the helpers recorded in
  the certificate, optional field `helpers`) and `prove_candidate` now
  quantify them as the contract reads.
- `invalid sense` lists the senses; `CNF.from_dimacs(strict=True)` refuses
  at reading what the verifiers refuse later (a header that disagrees, a
  second header, a negative count); the docs say how a minimisation's
  objective is stored.

## [0.26.0] — 2026-10-03

**What this week's users asked for.** One new command (59) and one new kind
(56); the schema stays 5, with optional fields (`cases` on `proof`, a
sequence in `repair`).

### New

- **`certo assign` / `AssignmentSpec`**: items to receivers under
  capacities -- pages to the hosts each may use. The largest integral
  assignment, and a Hall set `U` with `cap(U) + |items not confined to U|`
  equal to its size, so it is maximum by counting: no LP, no matrix. With a
  target out of reach, REFUTED and `U` names the bottleneck -- too few items,
  too little capacity, or a set of receivers the items are stuck on. Kind
  `assignment`; checked against 300 random instances by brute force. The
  user who asked had been rebuilding the assignment matrix by hand, and an
  exact optimum of a wrong matrix is still exact.
- **Proofs by cases**: `ProofSpec.case(name, when=..., proves=...)`.
  `compose` proves the cases exhaust the hypotheses as a certificate of its
  own, and `verify` links it; a gap is refused with the instance in it.
  Asked for in three sessions, where the coverage was audited by hand.
- **`opt --exact-required`** (MCP `exact_required`): no floating-point
  fallback -- INCONCLUSIVE with the failed exact check named. Reported over
  five sessions: `use_exact=True` returned a `partial` float certificate.
- **`opt --primal`** (MCP `primal`): certify an exact optimum you already
  have, its dual found by complementary slackness or the exact simplex.
- **MCP prompts**: `first-spec`, `certify-lp`, `prove-polynomial-nonneg`,
  `assign-with-hall` -- short routes whose spec interfaces are read from the
  code.

### Changed

- `opt` and `assign` report `optimality_certified` beside `SATISFIABLE`.
- `ideal` refusing says what is LEFT of the claim: its normal form modulo
  the equations (the factor a user had dropped).
- Self-check time is reported apart from the engine's (`self_check_ms`).
- `cover` takes a SEQUENCE of repairs, each step checked against the
  partition the previous one left; an owner frozen at any step stays frozen.
- The README says it plainly: `pip install certo-math`, `import certo`.

## [0.25.1] — 2026-10-03

**Soundness fixes in the DIMACS reader and in `linear_system`, from two
users' reports and a QA campaign over MCP.** No new commands (58) or kinds
(55); the schema stays 5.

### Soundness

- **An empty DIMACS clause was dropped, and a model of nothing verified.**
  `p cnf 1 1` / `0` is the empty clause, unsatisfiable. The reader went line
  by line and dropped a line with no literal before its `0`, so the formula
  read as having no clauses and `verify` accepted a `cnf_model` for it --
  reproduced on 0.24.0 and 0.25.0. The reader is a stream of literals now:
  a `0` closes a clause wherever it is, an empty one included; two clauses on
  one line are two clauses (they were one, with a literal 0 in it); an
  unterminated last clause is refused; and `cnf_model` and `drat` check the
  file holds what its `p cnf V C` line declares. A DRAT proof line with a 0
  inside is malformed rather than a lemma. No certificate produced by certo's
  own engines carries an empty clause it did not have, but a stored file
  could be read as another formula, and was.
- **A kernel was counted, not checked to be a basis** (`linear_system`).
  Over Q, two copies of one vector, two zero vectors, or vectors shorter than
  the system passed for a nullity of two; over Z, an empty kernel made any
  system `unique`, and `[[0, 2]]` -- the even values only -- passed for the
  kernel of `x = 0` in Z^2. The kernel must now have the nullity's number of
  independent vectors of the right length, and over Z be integral and
  SATURATED (its Smith invariants all 1); `unique` is read off the rank.
- **A verification stopped by its clock said `invalid`.** A DRAT re-check
  that ran out of time reported the degree a false certificate gets. It is
  `inconclusive` now (`timed_out` in the report): not accepted, not shown
  wrong -- raise the time limit.

### Fixed

- `Poly / number` multiplies by the exact inverse (`T*T/1` died on an
  unsupported operand); `Poly / Poly` is refused by name.
- `api.options("packing")` says a packing spec runs with `opt`.
- The routing table adds `rechecks_without_a_solver` -- `yes`, `depends`,
  `no` -- beside the boolean, which means ALWAYS: `opt` read `false` beside an
  `lp_dual` that re-checks by rational arithmetic.
- **A stale MCP server says so first in every answer**: when the server
  runs the installed package and the installed version is another, every
  response opens with a `WARNING` to restart it.
- `verify --tamper` calls a field `excused` only when its mutation SURVIVES:
  the excuse lists are by field name across kinds, and `objective` was
  excused (a restatement in `parametric`) while `verify` rejects it in
  `lp_dual` -- read as "not checked".
- `cover` over MCP labels its three numbers -- the cover you have, the
  relaxation's bound, the integer optimum -- and saves the branch-and-bound
  certificate that proves the optimum, which the `exact_cover` one does not.
- Every MCP response carries `runtime`: the interpreter and the certo
  package that answered. A user's PATH and MCP ran 0.24.0 while PyPI had
  0.25.0; the version alone did not say where the code came from.

## [0.25.0] — 2026-10-03

**Bridges: from a certificate to the proof that uses it.** No new commands
(58) or kinds (55); the schema stays 5, with one optional field (`repair` on
`exact_cover`). From four reports on 0.24.

### New

- **`export --lean` for `ideal`**: one `example` closed by
  `linear_combination` with the certificate's cofactors -- Lean searches
  nothing, `ring1` checks the identity. The ring is in the statement: integer
  data in every commutative ring, a denominator in every field of
  characteristic zero, an inconsistent system as `False`. MEASURED before it
  shipped: 67 emissions (a user's 16 certificates, the engine's, odd variable
  names, both rings, inconsistent systems, up to the size limit) compiled
  against Mathlib v4.28 with no error and no warning. Past 120 terms `ring1`
  ran out of Lean's budget in 24 of 24 cases, and five times the budget did
  not rescue them, so past 100 terms the file is refused -- as is an identity
  whose claim expanded to `0 = 0`, which compiles and says nothing. The text
  is read back against the certificate (hypotheses, claim, ring, cofactors),
  and CI compiles three cases with the other exporters.
- **A change of a received partition, certified as a change**:
  `CoverSpec(repair={"before", "withdraw", "insert", "frozen", "new",
  "balance"})`. The withdrawn owners exist and go once, no frozen owner is
  touched, the inserted pieces cover exactly what was freed, the balance is
  the declared one -- a valid final cover is not enough. On K4, `abc` frozen
  refuses `abc, ad, bd, cd -> abd, ac, bc, cd`; a piece taking an edge of an
  owner not withdrawn is refused even though the edge is in the graph.
  `verify` re-derives the change.
- **`compose` reads what a stored certificate states**: a
  `lemma(..., certificate=...)` was always a bridge; a `polynomial_nonneg`, a
  `farkas` or an `unsat_core` now LINKS when the lemma's negation entails what
  it refutes -- box (no ceiling on a ray), region, `poly >= 0`. A certificate
  on `[0, 1]` does not link to a lemma about `x >= 0`, or to another
  polynomial; `lemma(..., proves=NonnegSpec(...))` discharges it in place.
- **The exported semigroup's DATA is read back** and compared with the
  certificate: generators in order (and the order named), dimension,
  grading, each membership, each separator, the integer inverse. A user's
  real export matched on all nine.
- **The scope beside the success**: `scope` on the result line, in the JSON
  and over MCP -- the box or the parameter floors, the region, a restricted
  clique family, a finite case, a relaxation bound, a cover not shown
  minimum, the bridges and cited results a proof rests on.
- **A closed form proposed for a number** (`certo.closedform`, PSLQ through
  `mpmath.findpoly`): an explored value `10.66666656` comes back with `32/3`,
  a `bisect` threshold with `sqrt(2)`, always labelled a CONJECTURE; only a
  small rational or a quadratic irrational, and only when the match is
  significant for its size (`(3 + 5 sqrt 7)/4` had been `32563/8026` to nine
  digits). `promote` says whether the exact value was it.

### Changed

- **The MCP tools take what the commands take**: `reduce parametric`,
  `shrink` on a `DomainSpec` with `item`, `objective` and `from_cert`,
  `sweep witnesses` (one certificate for the orbits and their minimal
  witnesses), `status manifest` / `expect`. The parity test declares what
  remains CLI-only and why.
- **`lint` checks `PeakSpec`**: the variable and its degree, the declared
  parameters against the ring, an integral argmax, a concave objective.

## [0.24.1] — 2026-10-03

**Corrections from four reports on 0.24.0.** No new commands (58) or kinds
(55); the schema stays 5. None of the four found a forged certificate
accepted -- every rejection held. What they found is below.

### Fixed

- **A polynomial with no variables could not be read back.**
  `Poly.const((), c)` was written under the key `""`, and reading it did
  `int('')`: a `PeakSpec` with no parameters self-checked as FAILED, and had
  since 0.22. The detail no longer reads "for all , ...".
- **The JSON said `proved` after a failed self-check.** The check ran after
  the JSON was printed; it runs first now, and a failure is
  `"verdict": "invalid"`, with what the engine claimed kept as
  `candidate_verdict` and `meta.self_check: "FAILED"`. The exit code (1) and
  stderr were already right.
- **`ideal` with `equations=[]` died on an `IndexError`.** The ideal is
  {0}, so the question is an identity: PROVED when the claim expands to the
  zero polynomial, REFUTED with a point where it is non-zero otherwise.
  `lint` accepts it with a claim, and says so.
- **`lint` refused `MatrixSpec(question="inertia")`**, which the engine
  answers and `verify` checks completely; it reads the matrix the way the
  engine does now (rational, symmetric).
- **A rejected `lp_dual` said `optimum = 153/2`** -- the objective of the
  tampered vectors, not the certified 149/2. A rejection says "the primal
  objective recomputed", never "optimum".
- **`find` did not know `PackingSpec`** (or `CNFSpec`): only `spec.py` was
  indexed. Every exported spec class is now, "packing" no longer stems to
  the `pack` command, and Spanish ("empaquetamiento de triángulos") finds it.

### Changed

- **`lint` says whether it checked**: `checked: false` for a type with no
  rules, where `ok: true` meant only that the file loaded. `NonnegSpec` and
  `CoverSpec` have rules now (the box and which test it selects; the parts
  against the universe), and `command` is filled for every routed type.
- **A zero dual in a `ParametricSpec` is a note, not a warning**: with
  `y = 0` the content is in the dual feasibility residuals -- `c(p) <= 0` on
  the whole domain -- which is how a sign certificate is written, and the
  warning made `ok` false for certificates that verified.
- **The MCP tools take what the commands take**: `opt` gained `gap` (both
  optima of a packing, one certificate), `target`, `no_exact` and
  `dual_direction`; `mixed` gained `prove_optimal`, `max_nodes`,
  `wall_timeout_ms` and `freeze`, and takes a `PackingSpec` as the command
  did; `cover` gained `optimize` and `prove_optimal`. A test now fails when a
  command's option is on neither its tool nor a declared CLI-only list.
- **`opt` on an integer program prints both numbers, labelled**: the
  integral point found and the relaxation bound the dual certifies (and the
  rounded bound with `--round`). The point is called the integral point, and
  `--top 0` prints all of it.
- **`nonneg` says which test ran** in `meta["method"]` -- `bernstein` or
  `shift` -- and the documentation and `dsl_guide` show a box mixing a ray
  with bounded sides.

## [0.24.0] — 2026-10-02

**Discoverable: what certo can do, found by what you need.** One new command
(58), no new kinds (55); the schema stays 5, with two optional fields.

### New

- **`certo find`**: is it in certo, and where? Every command, flag, spec
  field, certificate kind and Python API function, searched by what you need
  in English or Spanish, each hit with how to call it. `--exact NAME` returns
  one contract -- a command with its flags and API options, a spec with its
  fields and defaults (`opt.round`, `NonnegSpec.region`,
  `polynomial_nonneg`); `--json` the rows. The index is DERIVED from the
  argument parser, the routing table, the spec dataclasses with their field
  comments, the verifiers and the public API, so it cannot drift from what
  ships. Agents kept rebuilding what a flag already did; golden queries in the
  suite hold the ones that were missed.
- **MCP `find` and `run`**, and **`certo-mcp --compact`** (or
  `CERTO_MCP_COMPACT=1`): four tools -- `find`, `run` (any command that takes
  a spec, by name), `verify`, `dsl_guide` -- instead of sixty-one, with
  nothing out of reach. `dsl_guide`'s second half is derived from the code;
  it had lagged `ParametricSpec` and `AtlasSpec` for releases.

### From users' reports

- **`farkas` asks infeasibility directly**: a claim of `False` (or none), or
  an `LPSpec` / `PackingSpec`, read as its bounds and constraints, each a
  named hypothesis. PROVED carries the multipliers, is not called vacuous,
  and goes to Lean as `example ... : False := by linarith only [...]` (it was
  a `True := sorry` placeholder). When no combination exists and a point
  satisfies the hypotheses -- and the negated claim, for an ordinary one --
  the answer is REFUTED with that point (`model`), where it was
  `unknown_solver`. An integer program is decided over the reals when that is
  infeasible, and the point offered is integral.
- **`nonneg` on a ray**: `box={"x": (0, None)}` failed reading the box. It is
  the shift test `v -> lo + u` now, using the region's conditions and the
  ceilings the box does have, re-derived by `verify` by arithmetic (optional
  field `ray`). Sufficient, not necessary, and declared: what it misses is
  INCONCLUSIVE, never REFUTED without a point. `(None, hi)` is refused with
  the substitution that turns it into one.
- **`opt` says what it is doing above 500 variables**, on stderr: the size,
  the float solve, the exact reconstruction, and first where to go if it
  stalls (`columns`, `--explore`, `--no-exact`). About 1000 variables had run
  twelve minutes on a terminal that printed nothing. `CERTO_QUIET=1`
  silences it.

### Soundness

- **`variable_range` re-derives an EMPTY regime**: the certificate carries
  the Farkas combination of its rows (optional field `farkas`), and `verify`
  checks it -- the `partial` of 0.23 stays only for certificates without one.
- **A strict empty regime was not empty**: `a < 1, a >= 1` passed the
  inhabitation LP, which reads `<` as `<=`, and came back as the interval
  `[1, 1)`. With a strict row the Farkas search, which tells them apart, is
  asked too.

### Platforms and Lean

Every failed release so far passed locally and failed on a clean runner, and
none of them was about the platform: a test reading `out/`, which only the
examples make; doctor tests reading this machine; a file nobody had added;
PuLP 4 renaming `lowBound` and the CBC command; a missing `nauty-geng`.

- **`tests/prerelease.py`** runs what CI runs, here, before a tag: a fresh
  worktree of exactly what would be tagged (untracked files left out, and
  named), the suites in `publish.yml`'s order, the examples, and with
  `--lean` every exporter against Mathlib. A step that did not run counts as
  failing.
- **`tests/run_lean.py` compiles every exporter**, and fails when one has no
  case: a Farkas combination of 170 rows, an exact LP bound, an infeasible LP
  as `False`, the Smith form of a 3x3 matrix, a unimodular cone in dimension
  4 and a partial semigroup -- two exporters had never been compiled. A file
  that compiles WITH warnings counts as failing. CI's `lean` job runs it,
  with a missing Mathlib a failure there.

## [0.23.0] — 2026-10-02

**Every kind in the battery, a report rooted at the target, and semigroups
in Lean.** No new commands (57) or kinds (55); the schema stays 5.

### Soundness: the battery over every kind

The structural forgeries of 0.22 ran over 29 kinds. They run over all 55 now,
and the suite fails when a kind joins without a fixture. On the 25 new ones
they found nine more conclusions nothing recomputed:

- **`toric_cone`**: `regular`, `height_one`, `crepant`, `heights`, the
  determinant and the rest were carried beside the checks and compared with
  nothing -- the conclusions a formalisation of smoothness rests on. The whole
  report is rebuilt by the producer's `certify` and compared field by field.
- **`linear_system`**: `status` was not tied to the rank -- `unique` could be
  said of a system with free variables -- and an unknown `domain` skipped the
  integrality check.
- **`branch_frontier`**: the two holes `branch_bound` had in 0.22, no root
  required and a branch's values not its variable's domain.
- **`equitable_quotient`**: the row and column classes, and the physical
  totals, are tied to the sizes the double count uses.
- **`parametric_symmetry`**: `checked`, `failed`, `ok`, `regimes` and
  `objects_text` are recomputed from the points.
- **`shrink_graph`**: the start is a counterexample too, no smaller than the
  minimum, and both graphs are written exactly.
- **`induction`**: a declared variable the goal does not have is refused
  instead of guessed past.
- **`lean_binding`**: what it discharges is a hypothesis of the source, and
  the formula checked is that hypothesis's.
- **`variable_range`**: the interval and `empty` are what the two ends say,
  and an EMPTY regime -- accepted on its word -- is reported as not
  re-derived until it carries a Farkas ray.
- **Everywhere**: a `sense` that is neither `max` nor `min` is refused (it
  was read as `max`), and `farkas_ray` checks its shapes.

### From a user's report (a new use: certifying a paper's finite cases)

- **`opt` on an infeasible LP returns the exact Farkas ray** (`farkas_ray`),
  self-checked, instead of "infeasible" with no certificate -- cross-cutting
  rule 1, broken in the one case where the evidence is the whole answer. `mixed`
  keeps it when the relaxation is already infeasible.
- **`nonneg` cuts where a zero touches**: at the rational roots of the
  polynomial and its derivative, recorded in the tree and rechecked.
  `x^2 >= 0` on `[-1, 0.99]` was INCONCLUSIVE; it is proved, and the hint
  names the root.
- **`pin` takes its `max_size` to the cover it runs**, and a cover certificate
  without one is refused by naming the field.
- **`export --lean` for large Farkas certificates**: `maxRecDepth` sized to
  what is emitted, `linarith only` over the core, the unused-variable noise
  silenced. 170 rows compile against Mathlib; they stopped at the default
  depth.

### New

- **`status --root CERT`**: the report UNDER one target -- the tree it is
  built from, each node's degree of checking, every obligation still open
  beneath it (bridges, cited results, assumptions, finite windows, hypotheses
  discharged in Lean), and what in the directory is OFF the route.
  `--since FILE` compares with an earlier report: what was discharged, added
  or changed under the target. Over MCP: `status(root=, since=)`.
- **`export --lean` for `affine_semigroup`**, in four stages, every fact
  decided by Lean and every consequence proved in the file: membership,
  pointedness, irreducibility of each generator (by a separating functional;
  a generator in the cone of the others is left out and said), and for a
  unimodular generator matrix its integer inverse and freeness. Compiled
  against Mathlib with no `sorry`.
- **A proof as mathematics**: for a core, the hypotheses it used and the ones
  it did not; for a Farkas certificate, the combination as an identity; for
  an LP dual, which rows are tight and what each is worth. In `verify`, as
  `explained` in JSON, and with `--md`.
- **`api.run(..., self_check="all")`** also self-checks certificates that
  need a solver.


**What three reports asked for, and eleven more holes closed.** There are 57
commands (`nonneg`, `pin`, `batch`) and 55 kinds (`polynomial_nonneg`,
`pinned_value`). The schema stays 5: every new payload field is optional. A
battery of STRUCTURAL forgeries -- the shapes the 0.20.0 audit used -- now runs
over every kind in the test suite, and found eleven more claims `verify`
did not re-check. There is no 0.21: this is one release.

### Soundness: found by the structural battery

Each was a forgery of the shape the audit wrote -- an emptied list, a vector
of the wrong length, two fields edited together -- and each is now a check
and a test.

- **`branch_bound`**: a tree with no nodes verified (nothing missing, nothing
  open), and a branch listing only `x = 0` never examined `x = 1`. The root is
  required, and every branch must list exactly its variable's values, by the
  producer's own function.
- **`mixed`**: the residual LP was compared over its own `var_names` --
  emptied, nothing was compared -- and extra rows, which shrink the residual
  and make "optimal given the discrete part" false, were never read. It is
  rebuilt exactly, and `conditional` and `discrete_gain` are recomputed.
- **`parametric_bound`**: with `variables` emptied no column was checked, and
  any `y >= 0` proved any bound. Every variable the program mentions must be
  a checked column.
- **`hypothesis_audit`**: a `redundant` verdict -- the goal follows without the
  hypothesis -- was never asked again. A needed hypothesis relabelled
  redundant verified, and a reader would drop it. `redundant` and `domain`
  are re-checked, and every hypothesis has exactly one row.
- **`dependency_cycle`**: the closing comparison read its two classes from the
  payload, so the steps decided nothing. They are tied to the steps.
- **`synth_proved`**: the candidate shown was not tied to the one found, nor
  the universal proof to the candidate. Both are, the second by rebuilding
  the universal statement from the spec.
- **`sweep_range`**: no entry per size was required; `entries: []` checked
  nothing.
- **`affine_semigroup`**, **`toric_cone`**, **`linear_system`**, **`lp_dual`**,
  **`mixed`**, **`ball`**, **`nonneg`**: vectors read with `zip` at the wrong
  length -- a point with a coordinate dropped was checked on the ones it
  kept. Every vector has the length its role gives it, and a semigroup's
  positive answers must carry their coefficients. A Hilbert basis entry's
  whole evidence is compared, not two flags.
- **`proof`**: `bridges`, `used` and `unused` -- the lists a reader quotes --
  were not compared with anything, and reversing `assumptions` relabelled
  every hypothesis. All are recomputed, and each name is its formula.
- **`unsat_core`**: `names` were not tied to the rows or the formulas.
- **Everywhere**: `Poly.parse` refuses an exponent with the wrong number of
  entries for its ring, and a payload naming a variable twice is refused.
  `capacity_profile`'s stated lines are recomputed.

### New

- **`certo nonneg`**: a polynomial >= 0 on a box, or on the part a region
  `g >= 0` cuts -- Bernstein coefficients, or the point where it fails with
  its exact value. A region also writes an algebraic endpoint exactly:
  `[0, sqrt(3/40)]` is `[0, 1/2]` with `3/40 - x^2 >= 0`.
- **`certo pin`**: `cp_r(G) = X` from both sides -- an exact cover by cliques
  above, a clique LP rounded up below -- both re-verified and tied to one edge
  list before their numbers are compared. Otherwise, the certified range. A
  lower bound from a program of your own is accepted with `assumption=`, and
  the result is relative to it.
- **`certo batch COMMAND DIR`**: every spec in a directory through one
  command, in one process or `--jobs N`, one certificate per spec. A worker
  that dies at start-up has its specs run in-process instead of lost.
- **`opt --round`**: with an integer objective, `integer optimum <=
  floor(LP)` as part of the certificate, recomputed by `verify` from the dual
  bound. When an integral point reaches it, the integer optimum is proved.
- **`opt --cuts clique`**: the clique cuts of the conflict graph, each with
  the row that forces every pair it joins, re-derived by `verify`. The bound
  is then on the integer optimum -- what closed a symmetric instance branch
  and bound could not.
- **The degree of checking**, in every report: `complete`, `with_solver`,
  `relative` (resting on bridges, cited results, a declared symmetry -- listed)
  or `partial` (part of it not re-derived -- listed). `--json` carries
  `degree`, `partial` and `assumed`.
- **A counterexample as mathematics**: each formula evaluated exactly at the
  point -- both sides, the slack, the margin by which the claim fails, and
  which inequalities are active. In the refutation, in `verify`, as
  `explained` in JSON, and as a Markdown table with `verify --md`.
- **`atlas` carries its claim**: `claim=("<=", T)`, or `claim=T` with the
  pieces' direction; a piece proving its own bound `B` counts where
  `T - B >= 0` on its box, checked by Bernstein. The refusals say what is
  missing -- "needs a claim" was the relation read from the pieces alone --
  and name the pieces that are about another program, and in what.
- **`certo doctor --launcher DIR`** writes `certo-nosite`: certo started
  without running the `.pth` hooks doctor warns about, their paths kept.
- **`verify --tamper`** runs the structural forgeries too.
- **`Poly`**: `p ** k`, unary minus, and numbers on either side of `+ - *`;
  combining polynomials of different rings is refused instead of silently
  mixing their exponents.
- **`pack DIR`** without `-o` writes `DIR.zip`; `--cert` also names it.

### Documentation

- The commands, certificates and specs references and `dsl_guide` cover the
  new commands, flags and spec fields.


**Ten soundness fixes from an external audit of 0.20.0.** Nine let `verify`
accept, or `PROVED` report, something false; the tenth let an MCP `verify`
run a spec from outside the workspace. The common cause: a sub-certificate
was verified and then believed to be about something it never named. Each
case is now a test in `tests/test_adversarial.py` or `tests/test_mcp.py`,
written as the forgery the audit wrote. The schema stays 5; the new payload
fields are optional, and what an older certificate lacks is said, not
assumed.

### Soundness

- **`prove`: a user's Bool named like certo's indicator** (`__p___goal__`)
  collided with it, and a false claim came back `proved`. Indicators are
  fresh constants now, and the core is read back by identity, not by name.
- **`shrink` (MUS): `mus_indices: []` and no witnesses** passed a MUS that
  was not minimal. Every clause kept must have a unique, in-range index into
  the original, be that clause, and have its witness.
- **`number`: a Pratt tree for 9**, with the factor 8 carrying a certificate
  of 2, proved 9 prime; a factorisation of 9 as 9^1 did the same. Each
  sub-certificate must be about the factor beside it; in a Pratt tree that
  factor must divide n - 1, in a factorisation it must be at least 2 with an
  exponent at least 1.
- **`mixed`: `globally_optimal` was read, not derived.** Editing `bound`,
  `globally_optimal` and `level` made a design worth 1 optimal where 3 is
  attainable. The bound is now the certified optimum of the relaxation in the
  payload, rebuilt from its rows, objective and variable bounds and compared
  exactly. A new optional `bounds` field records the bounds; for an older
  certificate a binary is taken to be at most 1, and nothing else is assumed.
- **Integrality gap: `mu`, `nu` and `gap` were only checked against each
  other.** They are now the numbers the two halves certify, and
  `_same_packing` compares the fractional LP with the integral system
  coefficient by coefficient, not by row names.
- **`eliminate`: A = B = resultant = 0** is a Bezout identity (0 = 0) and was
  accepted as the resultant. The Sylvester determinant is recomputed.
- **`matrix`: a pivot of -1** let a non-Hermite matrix through with the wrong
  determinant. Pivots must be integers in range.
- **`induct`: a step proved under `k >= 10`, filed with `step_from = 0`**,
  joined a base at 0 and "proved" P(1) for P(k) = (k = 0 or k >= 10). The
  step certo requires is rebuilt from the step's own goal P(k+1):
  (k >= step_from and P(k)) -> P(k+1). The induction variable is recorded
  (`k`); when the goal mentions several integers, declare it with
  `InductSpec(k=...)`, or certo says it cannot tell (`out_of_theory`). A base
  case that is a proof must prove P(n).
- **`bisect`: the same proof of `True` at both ends** certified a threshold.
  The good end must be a proof and the bad end a counterexample, each about
  the query asked at its own t (`good_instance` / `bad_instance`, new optional
  fields), and both queries the spec's family at those t when the spec is
  there. An older certificate verifies with a warning that this is not
  checked.
- **MCP: `verify` confined the certificate's path, not the spec its payload
  names.** A certificate inside the workspace could name a spec outside it,
  and the replay executed it. `load_spec` refuses paths outside
  `CERTO_SPEC_ROOT`, which the MCP server sets to the workspace for each call.

### Documentation

- The README's second cross-cutting rule lists seven states, with
  `explored`.
- `api.run`'s self-check covers solver-free certificates only; the docstring
  and README said more.
- `docs/COMMANDS.md` says what the induction step must prove, and when to
  name the index; `SECURITY.md` says the MCP confinement covers a replayed
  spec. The Spanish `SECURITY.md` still said the schema was frozen at 4.

## [0.20.0] — 2026-09-26

**One statement from N boxes, schema 5, and what thousands of runs needed.**
There are 54 commands (`atlas`, `promote`, `pack`, `mcp`) and 53 kinds
(`parametric_atlas`), a seventh status and verdict (`explored`, `likely`), and
the certificate schema moves to 5 once, for one removal. A schema-4 certificate is read exactly as before, and the installed
0.19.0 verifies a schema-5 one. Most of the rest answers three reports from
users running certo at scale, one of them filed as a GitHub issue. The only
soundness fix is in the cover verifier, which did not tie its report to its
parts.

### `--explore`: a cheap look before paying for a certificate

While a route is being searched, most answers are thrown away, and paying for
each certificate first is the wrong order. An LP takes 1.3 ms in floating point
and seconds through exact reconstruction. An integer optimum HiGHS finds in a
second took branch and bound over an hour.

- **The same question, the cheap way,** for `opt`, `mixed`, `parametric` and
  `sweep`: floating point, a grid of parameter points, a seeded sample of the
  family. On MCP it is `explore=true` on those four tools.
- **Labelled for what it is.** The seventh status is `explored` and the
  seventh verdict `likely`, never `proved`. There is no certificate, and the
  exit code is 2, so a script branching on it treats the answer as the
  inconclusive one it is. Other commands have no cheaper route; they run
  certified and say so.
- **A counterexample is still certified.** A parametric claim that fails at a
  sampled point is re-solved exactly at that point and comes back `refuted`,
  with the exact certificate of that instance. A "no" is cheap to certify, and
  the "yes" is what costs.
- **`certo promote FILE`**, the 54th command, reruns an exploration (saved
  with `--record FILE`) certified, and says whether the two agree. Floating
  point can be wrong near a degenerate optimum, and that disagreement is
  exactly what it reports.

`verify` refuses a record by name: it claims nothing. Found on the way: the
record needs the command line the call actually received, not `sys.argv`,
which is the host's when certo runs in-process.

### Where a box check failed, and what to cut

A "not proved" named the column and no more, and a user running thousands of
box certificates could not tell where to split. It now names the column, its
most negative Bernstein coefficient, and what that means:
- **at a vertex**, the coefficient is the polynomial's value there, so no
  subdivision will show otherwise, and that box needs another dual, a smaller
  box or a region;
- **inside the box**, it names the coordinate and the point to split at, the
  Greville point of that coefficient;
- **on a ray**, it names the most negative shifted monomial.

In the test case, splitting where it said proves the bound. The same record is
in `meta["diagnosis"]`.

### Compressed certificates, and one archive for thousands

About 9 000 certificates came to 9.4 GB, and listing their directory took
minutes. Measured on eight box certificates of one program:
- **gzip:** 7.8x smaller;
- **a zip of them:** the same 7.8x, as one file;
- **xz:** another third, at fifty times the time;
- **sharing the program between boxes:** 1.4x, and nothing on top of
  compression, so that is not done.

What ships:
- **`--cert x.json.gz`** writes gzip, and everything that reads a certificate
  reads it. The digest is over the content, so it does not change.
- **`certo pack DIR -o family.zip`** writes one zip, each member compressed on
  its own, with a manifest of names, digests, kinds and boxes.
- **`certo verify family.zip`** checks every member and the manifest (`--jobs
  N` in parallel), and `family.zip#member` is accepted wherever a path is,
  including in `atlas`.

### Stale MCP servers: `certo mcp`

A server started before a `pip install` keeps the old code.
- **Every MCP answer** now carries `certo_version`, and `stale: true` with a
  note when the installed package is newer than what the server loaded.
- **`certo mcp status`** lists the running servers and marks the ones started
  before the install.
- **`certo mcp restart --yes`** stops those, so the client starts fresh ones.

certo cannot start a server, because only the client can, so stopping is
behind a flag.

### A cover's report was not tied to its parts, and a partition's order was not bounded

Found from two user reports, one of them filed as a GitHub issue:
- **The `exact_cover` verifier did not tie the parts to their vertex sets.**
  It checked that each reported vertex set is a clique, and never that it
  **is** the part beside it, so a report of small cliques next to parts that
  were something else verified. It now requires one entry per part, with that
  part's edges exactly the pairs of its vertex set. The `max_size` the
  certificate carries, which was stored and never checked, is recounted.
- **`Outcome.clique_partition(..., max_size=r)`** bounds the order of the
  pieces. Without it, K5 as one part was "a partition into one clique": true,
  and not what a `cp≤4` partition claims.
- **`check(universe, clique_parts(...))`** answered "covered 0" for a correct
  partition, because the pair `(parts, report)` was taken for two parts. It is
  refused by name, and `clique_parts` now says what it returns.

### Robustness for programs that call certo thousands of times

- **`python -m certo` works.** There was no `__main__`. It is the entry point
  to use from `subprocess` on Windows: `certo.exe` is a launcher, and a timeout
  that kills it leaves the interpreter child holding the pipes. A user's
  driver waited on those for 40 to 70 minutes. Under load the launcher could
  also fail with `WinError 2`.
- **`--json` always writes JSON.** A failure that left stdout empty, whether
  an exception (exit 3) or a refusal (exit 1), now writes
  `{"status": "error", "exit": ..., "message": ...}`. A user counted 51 empty
  outputs in one campaign. Those were native deaths at start-up, which this
  cannot catch; the ones certo *could* answer, it now does.
- **`doctor` finds Lean without installing anything.** Its probe ran
  `lake --version` where no toolchain is pinned, and elan began downloading
  one. A user was left with 1.2 GB of a half-installed toolchain and a disk at
  97%. The probe now asks `elan toolchain list`, runs `lake` only pinned to a
  toolchain already installed, and reports the real error.
- **Every MCP answer carries `certo_version`.** A server started before a
  `pip install` keeps the old code, and results from two versions were
  mixing silently.
- **`report --coverage` with nothing to report prints the summary** instead
  of writing a bug-report folder and a zip. An empty coverage record says why
  it is empty: only inconclusive runs are recorded.
- **The `nauty` row in `doctor` shows where `geng` is**, instead of its usage
  text.

### `certo atlas`: N boxes, one statement

A parametric bound proved box by box leaves one sentence unproved: "so it holds
on the whole domain". That is where a missing sliver hides. One user audited
that sentence with scripts of their own (exact tiling, gaps, boundaries) over
about 2 000 boxes. `atlas` is the 51st command and `parametric_atlas` the 53rd
kind. It checks four things:
1. every piece verifies;
2. all pieces are the same program (objective, constraints, sense, free
   variables) with the same claim in the same direction;
3. no piece assumes a region condition the domain does not;
4. the pieces cover the domain.

The covering is exact. The domain is split at the pieces' edges, and each cell
either lies inside a closed piece or is shown outside the region by a
condition whose Bernstein coefficients are all negative there. A cell that is
neither is named, with its coordinates.

- **Pieces by path are referenced by digest**, not copied, so an atlas of two
  thousand boxes stays small. `verify` finds each piece where it was recorded,
  or by name in the working directory, and refuses one that changed.
- **A shift-test certificate on a ray** covers everything above its floors.
- **`cited` boxes** are covered by an external result instead: the statement
  is then relative to them, and every verification lists them.
- **Not yet: charts.** Several coordinate systems need the change of
  coordinates checked too.
- **A cell that only touches the region's boundary needs a piece.** Excluding
  a cell requires a condition to be strictly negative on it, closed. This is
  conservative in exactly the place the user's own scripts are careful.

Checked by the tamper battery: every payload field of an atlas changes a check.

### `SCHEMA_VERSION` 5

The freeze moves once, for the removal it had held back since 0.18. A
`parametric_bound` row whose residual has more than 64 terms is now recorded by
its size (`residual_terms`, `shifted_terms`, `recomputed: true`) instead of
written out. These are copies that no verifier has ever read, and they were
most of a large certificate. Digests of certificates with such rows change.
Those without such rows are unchanged, byte for byte apart from the `schema`
number.

- **Every schema-4 certificate is read exactly as before.**
- **A schema-4 reader verifies a schema-5 certificate.** This was checked
  against the installed 0.19.0, since it never read those fields.
- **The number is read now**, where before it was only written. A certificate
  keeps the schema it was written in, so a schema-4 certificate embedded in an
  atlas still says 4, and one from a schema newer than the reader knows is
  verified with a warning saying so.
- **The freeze stands at 5**, with the same rules: new kinds and optional
  fields, nothing removed or renamed.

## [0.19.0] — 2026-09-25

**PuLP 4 supported, a sweep predicate certified in one line, a box cut by a
region, and a partition that cannot exist proved to be one.** A minor: still
50 commands and 52 kinds. The additions are optional fields: `max_size` and
`farkas` on `clique_lp`, `at_most` on `exact_cover`, `not_cliques` and
`not_edges` inside `lp_dual`'s `map`, and multipliers in a Bernstein leaf.
On Python 3.12+ the dependency is now `pulp[cbc]`. No existing payload changes
shape, and certificates from 0.18 verify unchanged.

Checked the other way, against the installed 0.18.0:
- **It accepts** a `columns` certificate with `max_size`, but only when its
  dual also closes the unbounded family, so what it reads is true. It also
  accepts a sweep of clique partitions, without comparing each cover with its
  graph, which is the check 0.19 adds.
- **It refuses** the Farkas certificate, a box cut by a region, and a map with
  declared outside parts. That is the safe direction.

### PuLP 3 and PuLP 4

PuLP 4.0.0 appeared the morning 0.18.0 was tagged, rebuilt in Rust and for
Python 3.12 and later only, and 0.18.0 bounded it out. It is supported now,
beside PuLP 3, through five helpers in `engines/lp.py`, the only place either
is spoken to. Five things changed shape at once:
- a variable is made by the problem;
- constraints are looked up by a method;
- `solve` returns a stats object whose status is an enum;
- the `LpStatus` table is gone;
- CBC is no longer bundled.

On Python 3.12+ certo requires `pulp[cbc]`, which brings CBC back through the
`cbcbox` wheel, and 3.11 keeps PuLP 3. Without CBC, integer solves fall to
HiGHS, or are refused with a message saying why, and `doctor` has a `cbc` row
because `pulp` importing no longer means CBC is there.

Two differences only showed up by running the suite on PuLP 4:
- **"Optimal (within gap tolerance)"**, CBC's own line, is `Optimal` in PuLP 3
  and `GapLimit` in PuLP 4, so `mixed` reported "no design" for an example that
  has one. A gap stop *with a solution* keeps PuLP 3's name. Nothing takes a
  solver's word for optimality anyway; the exact route and branch and bound
  decide that.
- **The sign of the duals.** On `max a+b+c` over three `<= 1` rows, whose duals
  are all +1/2, PuLP 3 gave CBC +1/2 and HiGHS -1/2, and PuLP 4 gives -1/2 for
  both. The sign is now read from that measurement. Only speed depended on it,
  since the exact route tries both signs, but a wrong guess sent every solve
  past its cheapest pass.

And one test was wrong. It called an LP non-degenerate while three of its rows
were tight at the optimal vertex in the plane. PuLP 3's two solvers happened to
return the same optimal dual; PuLP 4's return two different ones, both optimal.

The whole suite passes on both versions: 786 tests and 73 examples on PuLP
3.3.2 in the global Python, and the same on PuLP 4.0.0 in a venv built from
wheels.

### A sweep predicate certified in one line

`return Outcome.clique_partition(g, parts, at_most=k)`. `cover` checks that
the vertex sets partition the graph's edges into cliques, and that there are
no more than `k`. The certificate travels with the item, and with `--cert-all`
the sweep reaches the certified level. A user had covered their predicate with
another tool because building this by hand was too much. A partition that does
not work leaves the item **inconclusive**, never a counterexample: another
partition might work.

It closed a hole on the way. A certificate stored for a sweep item was verified
on its own terms, as a true statement about *something*, and never compared
with the item. A partition of one graph filed under another verified. `verify`
now checks that every stored cover is a cover of its own entry's graph.

### A box cut by a region

`box` and `region` together were refused. Now a residual only has to be
non-negative where the conditions hold, and certo writes it as `Σ λ·g + s`:
constant `λ ≥ 0` on the conditions and their pairwise products, and `s` with
non-negative Bernstein coefficients on the box. The `λ` come from an exact LP
and are stored in the leaf, and `verify` subtracts and reads signs. With
`dual="bernstein"`, the same `λ` become unknowns of the dual's own LP, so certo
finds a dual that leans on the region. The multipliers are constants, and a
region leaf is not subdivided.

### `columns`: bounded families, and infeasibility proved

- **`max_size`** limits the cliques from above, for example to edges and
  triangles only. The pricing search stops growing a clique at that size, and
  its bound stays valid.
- **A partition that cannot exist is certified.** With `min_size > 2` a
  partition need not exist, and that used to be refused. A phase one now
  decides it with the same column generation. When the answer is no, its dual
  is a Farkas vector with `r·y > 0` and no allowed clique summing above zero on
  it, and the verifier reruns the pricing search over the whole family to
  confirm that second part. K4 minus an edge cannot be split into triangles,
  and the certificate for that has 12 nodes.

### The part of a packing that is not the graph

A map (`graph=`/`cliques=`/`edges=`) used to be all or nothing, so a packing
with radial items or vertex capacities could not declare the part that *was* a
graph. `not_cliques=[...]` and `not_edges=[...]` now name what is outside. The
rest is checked as strictly as before, and every verification says how much
was left out.

### Smaller ones

- **`certo report --stderr FILE`** reads the stack dump of a run that already
  died and says what kind of stop it was: a native crash, a `--deadline` stop,
  or the C-level watchdog behind it. It labels every frame as certo's, the
  spec's, a library's, or the interpreter's **start-up**, and a death in the
  start-up, before any certo code ran, is triaged `environment`.
- **`certo doctor --register-mcp --venv DIR`** registers the MCP server with
  that venv's interpreter. Before writing anything it checks that the venv can
  import `certo` and `mcp` (with `PYTHONPATH` cleared, since the client will
  not have it) and that it runs no known start-up hook. It creates nothing.
- **The `proof` kind in the tamper battery**, for the first time. Its first run
  found a hole: a hypothesis the final step does not name could lose its name,
  while its formula still entered the step, and the certificate then listed one
  hypothesis fewer than it rests on. Names and formulas are now tied one to
  one.

### Read, and measured, rather than built

- **The coverage map, read again.** It holds three lines on this machine, all
  from before `why` existed, and the users' own maps are on their machines.
  There is nothing to read yet. The next step is to ask a user for their
  summary (`certo report --coverage`, or the `coverage` section of
  `doctor --json`).
- **Does the support pass help branch and bound?** No. Over about 6 000 node
  certifications on triangle packings of dense graphs, it ran zero times: the
  reconstruction ladder or complementary slackness closed every node first.
  The cost of the 1048-column case is on the ladder.

## [0.18.0] — 2026-09-25

**Parametric certificates that verify in seconds, a packing that says what
its rows are, runs that leave a trace when they die, and two more silent
substitutions closed.** A minor: no new command and no new kind, still 50 and
52. What is new is optional fields -- `dual_selection` and `map` on `lp_dual`,
`witness: "pieces"` with `pieces` and `split` on `parametric_bound`, `cited`
on a proof's lemma -- a third Lean exporter, and `--deadline` and
`--heartbeat` on every command. No existing payload changes shape, and a
certificate written by 0.17 verifies unchanged. Checked the other way, against
the installed 0.17.0: it verifies the new `lp_dual` fields, which it ignores,
and it REFUSES the two new shapes -- a parametric bound by pieces, and a proof
resting on a cited lemma. That is the safe direction, since an older reader
refuses what it cannot check rather than accepting it, but verifying those
needs 0.18.

The substitutions are the same failure as 0.17's two: an answer for a
different problem from the one written. `opt --gap` and `mixed` rebuilt a
packing without its loads, and the integer optimum was another packing's.

**PuLP is bounded below 4.** PuLP 4.0.0 came out the morning this was tagged.
It supports Python 3.12 and later only, and it removed `LpVariable(lowBound=)`
and `PULP_CBC_CMD`. With `pulp>=2.7` and no upper bound, every 3.12 and 3.13
job installed it and failed, while 3.11, which cannot have it, passed. The tag
was stopped before anything reached the index. 0.18.0 requires `pulp<4`.
**An install of 0.17.0 or earlier on Python 3.12+ made from now on gets PuLP
4 and a broken `opt`**: upgrade to 0.18.0, or pin `pulp<4` yourself.

### One dual per box

`subdivide` checked ONE dual on every leaf of a box, and a user's workflow is a
dual per box. With `dual="bernstein"` and `subdivide=d`, certo now finds a dual
on the box and, where there is none -- or it misses the `claim` -- halves the
box and finds one on each half. The certificate carries the split tree and one
piece per leaf; `verify` recomputes the tiling, halving the declared box
exactly as the tree says, and verifies every piece on its own leaf. With
`claim=T` the statement of the whole is `opt <= T` on the box. A constant dual
bounds `1/(2-p)` by 1 on `[0, 1]` at best; `p/2 + 11/20` takes seven boxes.
And a claim that is false -- `opt <= 9/10` on `[0, 1]`, where `opt(1) = 1` -- is
not proved by cutting finer: the boxes near 1 are named, and nothing is
certified.

### Branch and bound, sparse from end to end

A node of `mixed --prove-optimal` now builds its system, its solver model and
its exact check from the non-zeros only: `LPSpec.as_leq_sparse` is the one
definition of the program, `as_leq_system` densifies from it, and the exact
route materialises the dense matrix only if it reaches its last pass, the
exact simplex. Honestly: the user's 1048-column instance still does not
finish in 20 minutes -- 99 nodes, from 90. What remains is measured and in the
backlog: the exact check runs 11 times a node, and the frontier certificate
serialises the whole system at the stop.

### A run that dies or hangs leaves a trace

A user reported a `parametric` that sat 70 minutes at 0% CPU on a spec that
takes six seconds, and runs that ended under load with NO output -- no error,
no JSON -- and proved when relaunched. The same shape had been seen here three
times on a loaded machine and put down to the load: a native crash
`0xC0000409`, and two examples hung 900 seconds that take seconds alone. None
reproduced in isolation, and every one left only an absence behind.

So first, evidence. `faulthandler` is on for every CLI run: a crash in native
code now prints the stack of every thread instead of ending the process
silently -- checked first that z3 raising and catching its own exceptions
prints nothing. `--deadline S` (or `CERTO_DEADLINE_S`) bounds the whole run:
at S seconds every thread's stack goes to stderr and certo exits 2,
inconclusive, with `faulthandler`'s C watchdog behind it for a hang inside a
native call that never gives the interpreter back. `--heartbeat S` (or
`CERTO_HEARTBEAT_S`) says the run is alive. None of this fixes a cause; it
makes the next one say where it was.

**And then the cause, found by measuring.** Hundreds of interpreters started
in parallel under the load this machine already had: with the site hooks, 9,
13 and 14 of 120 died natively with `0xC000070A` about 2.5 seconds in; with
`python -S`, none of 120, and ten times faster. Every death's stack ended in
`pip_system_certs`, whose `.pth` creates an SSL context from the system trust
store at EVERY interpreter start -- before any certo code runs, which is why
nothing was ever printed. The certo examples that had hung here, repeated 90
times in parallel: 7 deaths and one hang past its own `--deadline` from the
global Python, and 0 of 90 from a venv without the hook, three times faster.
`doctor`'s own history already had half of it: a `certo --help` that never
returned on a corporate network, traced to the same trust-store call. So the
reporter's two symptoms -- 70 minutes at 0% CPU, and runs ending with no
output that succeed on relaunch -- are one hook, outside certo, and certo
cannot reach it. What it can do: `doctor` now names the hook whenever it is
present, with the remedy -- run certo from a venv without it -- and the verdict
page says which exit codes are certo's and which are a native death or a kill.

### A packing can say what its rows are -- and `verify` checks it

A certified LP that was badly translated leaves the original problem unproven,
and certo accepted rows with no idea where they came from. A `PackingSpec`
built from a graph can now declare `graph=` (its edges),
`cliques={item: vertices}` and `edges={resource: (u, v)}`. certo refuses,
by name, an item that is not a clique, a resource that is no edge of the
graph, two capacities on one edge, the same clique twice, and an item whose
resources are not exactly its clique's edges. The map goes into the
certificate as an optional `map` field, and `verify` checks it against the
certificate's own matrix: each edge row's support must be exactly the cliques
holding that edge, with coefficient 1. So a row edited afterwards fails even
though the map is untouched. A variable's own bound row is accepted for what
it is, a single ±1 on its column, and not because of its name. What this does
NOT check, deliberately and repeated in every verification, is which cliques
belong in the family, and the capacities. That stays with the user's
independent reconstruction, the only check that does not share certo's
assumptions.

### Two more silent substitutions: `--gap` and `mixed` dropped the loads

Found while wiring the map through. The integer half of `opt --gap`, and a
`PackingSpec` handed to `mixed`, were rebuilt by listing the fields to keep,
and `loads` was not on the list. With a load forbidding every triangle of K4,
the integer half still reported ν = 1, the optimum of a different packing.
Both copies now go through `dataclasses.replace`, which carries every field,
the new map included.

### Parametric certificates: verification 8x faster, the dual found in seconds

Measured on synthetic instances at the size users reported, since none of
theirs was at hand. Three causes, three fixes:

- **`verify`** spent 17 of its 19 seconds in `shift`, which added one term at
  a time to an accumulated polynomial and copied it at each step, so its cost
  was quadratic. It now accumulates into one dictionary, and `Poly` arithmetic
  no longer re-normalises coefficients that are already exact: **19.0 s →
  2.4 s** on 19 columns in three parameters.
- **Finding a Bernstein dual** went to the exact simplex. The vertices of that
  LP have denominators near 10²⁹, no rung of the reconstruction ladder reaches
  them, and 660 rational pivots took 97 of 101 seconds. A new pass reads only
  the *support* of the float solution (which columns are positive, which rows
  bind) and solves those square systems exactly. It is two eliminations, and
  `check_lp` still decides: **101 s → 2.3 s**, the same exact bound. A
  degree-6 box with 19 columns that did not finish in 10 minutes takes 10
  seconds. The pass sits after the ladder and before the exact simplex in
  `exact.certify`, so anything that already certified certifies exactly as
  before.
- **Size.** Indentation was nearly half of a large file (0.69 MB written for
  0.37 MB of content). A certificate past a megabyte is now written without
  indentation. The digest is over the content, so it does not change, and a
  smaller certificate is byte-for-byte what it was. The payload is untouched:
  `rows[*].residual` and `shifted` are most of what remains, and `verify`
  rebuilds them and never reads them, but the schema is frozen and dropping
  them is a removal, so it waits for a schema decision (in the backlog).

### A lemma certo cannot recompute, cited with its source

`ProofSpec.cite(name, states, source)` puts a published result, or one proved
in another tool, into a composed proof as what it is: a statement with a
source and no certificate. The proof is then true RELATIVE to it, and the
result says so (`RELATIVE to 1 cited lemma(s)`). Every verification lists
each cited lemma with its source and statement, and says whether the final
step actually used it. A cited lemma carrying a certificate, or with an empty
source, is refused.

### Which optimal dual: `opt --dual-direction ROW=W,...`

On a degenerate LP there are many optimal duals, and the solver's is
arbitrary. `--dual-direction` asks for the optimal dual maximising a weighted
sum of named constraints' multipliers, found by a second exact LP
(`max d·y` over `Aᵀy ≥ c`, `b·y ≤ v*`). That LP's own certificate travels as
the optional `dual_selection` field, and `verify` rebuilds that second program
from the certificate, verifies it, and checks that its optimum is the dual
given. An unknown constraint name is refused, with the known ones listed.

### Three smaller ones

- **The `claim` as a constraint.** With `dual="bernstein"` and a `claim`,
  the dual LP now includes `bound ≤ claim` (`≥` for a minimisation) on the
  box's Bernstein coefficients, so certo looks for a dual that meets the
  claim, not merely one that bounds. A claim no dual of that degree meets is
  reported as such.
- **An exact LP bound to Lean.** `certo export --lean` gains `lp_dual`: the
  bound as weak duality, `c·x ≤ v` from the rows the dual weights and the
  signs the reduced costs need, closed by `linarith`. Compiled against the
  pinned Mathlib, and added to the CI job that compiles. Inexact
  certificates, and programs past 200 variables or rows, are refused rather
  than emitted.
- **`in_cone: false` without a separator is searched again.** A semigroup
  certificate's point declared outside the cone with no separating functional
  was taken at its word; `verify` now reruns the membership test.

## [0.17.0] — 2026-09-24

**Six user reports, a command, three certificate kinds, and two silent
substitutions found and closed.** A minor: `columns` is the 50th command and
`clique_lp`, `symmetric_inertia` join the kinds -- 52 now -- and `numerics`
gains highspy, `polyhedra` is a new extra for pycddlib. No existing payload
changes shape; every new field is optional, and certificates from before
still verify, with a warning where they say less than a new one would.

The two that mattered most were answers certo gave for a DIFFERENT problem
than the one written, without a word: a free variable read as `x >= 0`, which
certified 0 for an optimum of -5, and `n = 0` enumerated as the graph on one
vertex. Both are fixed, and the rest of this entry is what the reports asked
for, measured.

### `parametric` on a box, by Bernstein coefficients -- and the dual found

Ranked first, twice, by the user who writes parametric certificates for a
living: the shift test proves non-negativity on a RAY `p >= p0`, so every
bounded box was reparametrised by hand as `p = lo + h t/(1+t)`, the Bernstein
coefficients computed in Python -- 20 seconds a box -- an exact LP solved at
every control point, and the polynomial dual assembled from the pieces.

**`box={p: (lo, hi)}`** decides every non-negativity in the certificate -- the
dual, every column, the claim, a primal -- by Bernstein coefficients on the
box, exactly: they are non-negative, so the polynomial is a convex combination
of non-negative numbers at every point. Sufficient and not necessary, like the
shift test it replaces there. **`subdivide=d`** halves the box up to `d` times
where one set of coefficients is not enough, and the certificate records the
splits -- `verify` recomputes the coefficients of every leaf, and a negative
CORNER coefficient, which is a value at a vertex, ends the search at once.

**`dual="bernstein"`, `dual_degree=k`** finds the polynomial dual: its
Bernstein coefficients are the unknowns of ONE exact LP, since the residuals'
coefficients are linear in them by the product formula, and `opt` certifies
it. On `max x, (2-p) x <= 1` over `[0, 1]`, whose optimum 1/(2-p) is not a
polynomial, it finds `p^2/4 + p/4 + 1/2`: tight at both ends, above the
optimum between them. What it finds is checked like any dual somebody brought.

Measured before shipping: the coefficients agree with the polynomial at every
vertex, the basis round-trips exactly, and on 60 random polynomials no box was
ever called non-negative where a grid found the polynomial negative. The
certificate now also records, per polynomial, the degree it is checked at --
a dual found at degree `k` is non-negative there, and its residual's
coefficients at the residual's own, lower, degree can be looser. `box` with
`region` is refused for now; the region's multipliers are found for the ray.

### Free variables, equality rows, a claimed target, and a primal witness

Four things one user did by hand for every parametric box, and one they did
for every price in `LPSpec`.

**`LPSpec` free variables, natively.** `opt` splits each `lo=None` variable
into `x_pos - x_neg`, certifies the split program in the standard form, and
records the split; `verify` checks the two columns are exact negatives in
every row and in the objective, which is what makes the certified program the
image of the one written. `min x` over `x >= -5` now certifies -5 -- the
program that, before this release, was certified as 0. Other engines that
read an `LPSpec` still refuse a free variable rather than guess.

**`ParametricSpec`: `"=="` rows and `free=[...]`.** An equality row's dual has
no sign, so its `y >= 0` is not asked; a free variable's column must balance
exactly -- the residual identically zero -- instead of being non-negative.
Neither splits anything.

**`claim=T(p)`.** The certificate also proves `bound <= T` on the region
(`>=` for a minimisation) by the same shift test, instead of the target being
encoded as a variable and two rows. When the shift test does not show it the
bound is still certified and the verdict is INCONCLUSIVE: a bound that falls
short of the claim is not the claim.

**`primal={var: x(p)}`** instead of a dual proves the other direction: every
row holds and every non-free `x >= 0` for all `p`, so a minimisation is at
most `c.x(p)` and a maximisation at least. Any row sense is allowed, since
only feasibility is checked. It replaces passing a primal off as the dual of
a max program, sign by sign.

### `sweep`: filters pushed into `geng`, edge ranges, and the sizes where a statement is empty

**The filters reach `geng`.** A user's chordal sweep at n=9 enumerated 274 668
graphs to keep 125, because only `connected` was passed on. `-d`/`-D` for the
degrees and the edge range always go now, and `triangle_free`, `k4_free` and
`chordal` when the installed `geng`'s own help lists them. Every filter is
applied again in Python afterwards, so pushing one can only save time -- and
because a pushed flag that excluded MORE than the filter would lose graphs
silently, a test compares the two routes where `geng` is installed, and CI now
installs nauty on Linux so that it runs. It earned its place on its first
run: `geng -d2 1` exits with an error where certo's filter keeps nothing, so
an impossible degree or edge bound is now an empty family rather than a call.
certo also finds `geng` under Debian's name, `nauty-geng`, which it never
looked for.

**`edges=A:B`, `min_edges=K`, `max_edges=K`**: `edges=K` was exact only.

**n = 0 was the graph on one vertex.** The Python enumeration starts from one
vertex, so a sweep "at n=0" examined K1 and reported it as the case n=0 -- at
the size most likely to break a statement, which is where a user's did. It is
the empty graph now, and a negative n is refused.

**Vacuity, named.** `sweep --n-range` already existed -- the user who asked
for it had not found it -- and now says, per size and in the certificate,
where the family is EMPTY and the statement holds only because it has no
instances; `verify` recomputes the list. `lint` looks below the swept size:
a predicate that fails at n = 0, 1 or 2, or a family empty there, is reported
with the graph, since a statement swept at n=7 and meant for every n is still
a statement about n=0.

### Branch and bound: no certificate at every node

A node of `mixed --prove-optimal` kept only the dual and the primal of its LP,
and `opt` built a whole `lp_dual` certificate for it anyway -- on 1048 columns,
97 million `serialize` calls in 71 nodes. Nodes now take the two vectors, from
the same exact check, and `as_leq_system` builds rows from their non-zeros.
Honestly: the 1048-column instance still does not finish in 20 minutes (90
nodes, from 71); the matrix is still materialised densely per node, and making
it sparse end to end is the next step, recorded in the backlog.

### Three bugs from two more reports, one of them a silent substitution

**A free variable was read as non-negative.** `LPSpec.variable("x", None,
None)` -- "free" -- and a negative lower bound were both taken as `x >= 0`
without a word, so `min x` over `x >= -5` came back "EXACT optimum certified:
0". The certificate was right about the program certo solved, and that was not
the program written -- the failure this tool exists to refuse. `opt` already
rejected a negative bound; nothing rejected `None`, and every other engine
that reads an `LPSpec` accepted both. The check now sits in `as_leq_system`,
which all of them go through, and the message says how to write it: a free
variable as the difference of two, a negative bound as a shift. Supporting free
variables natively is in the backlog.

**`doctor` called a user-site install a source tree.** `pip install --user`,
or pip on a machine without admin rights, installs into the USER
site-packages, and `doctor` only looked at the system ones -- so it warned
about metadata that `pip show` correctly called installed.

**`doctor --register-mcp` could only write to the current directory**, though
the function underneath always took a path. `--mcp-path FILE` passes one.

### `certo columns`: an LP over every clique of a graph, without listing them

A user wrote their own column generation because `opt` needs every column up
front, and the columns they needed were "every clique of this graph". The
50th command, and the 52nd certificate kind, `clique_lp`: `packing`, `cover`
or `partition` over the cliques of size at least `min_size`, one row per edge,
with a weight linear in the clique's counts.

The restricted LP is solved and certified exactly by `opt`, as before. What is
new is the claim about the columns NOT generated -- that none has positive
reduced cost against the exact dual -- and that claim is not a promise from an
oracle: it is an exact search over the cliques, pruned by a bound valid for
every extension of a partial clique, and `verify` runs the same search again
and must reach the same largest reduced cost, the same clique and the same
node count. Weak duality then makes the optimum the optimum over all cliques.

Measured honestly, including against itself: on the user's 30-vertex split
graph with 1048 cliques, listing them for `opt` took 0.5 s after this
release's LP fixes, and `columns` 2.3 s. It is for the graphs where listing is
the problem, and the page says so. Checked against the explicit LP on 84
random graphs across the three problems, with no disagreement. A `cover` edge
in no allowed clique is reported infeasible with the edge named; a
`partition` with only larger cliques is refused, because proving it
infeasible needs a Farkas certificate over implicit columns.

### The coverage log, read for the first time -- and what it could not say

The first reading of the log on a machine that had used certo for three days
said five entries -- and two of them were not use at all: they were the MCP
test suite, run by hand, appending its deliberately unsettled questions to the
log of whoever ran it. No test file pointed the log anywhere else, and neither
did the examples runner, several of whose examples are inconclusive on
purpose. Every one of them now sends the log to a temporary file unless its
caller chose one, and the entries the tests had written were removed.

What was left is three: `family` twice and `semigroup` once, all
`out_of_theory`. Too few to rank anything, which was expected. What was not
expected is that **every `shape` was empty**:
an `out_of_theory` usually carries a sentence and no `meta`, and the sentence
-- the only thing saying WHICH gap it was -- was not kept. At that rate the
log would have filled without ever being able to become a map.

Each entry now records `why`: the catalogue key of the message that explained
the result, matched against the catalogue in either language. `family.max_only`
is a fact about certo -- `family` does not minimise -- and carries nothing of
what was asked; the values filled into the sentence are never written, and a
test puts a marker in them to check. `summary` counts by it.

### The budget reaches every backend a question runs

0.13.0 bounded the one call that had no bound at all. The rest were bounded by
constants nobody could move: `drat-trim` got 60 seconds whatever
`--timeout-ms` said, Clarabel inside `sos` had no clock, `export --check`
compiled Lean for up to 900 seconds, and `geng`'s clock existed in `Limits` but
no flag reached it. Now `--timeout-ms` reaches z3, HiGHS and CBC, Clarabel,
the SAT binaries and `drat-trim`; `--enumerate-timeout-s` and
`--max-output-mb` reach `geng`, separate from a solver's clock as `Limits`
always intended; and `export --check-timeout-s` bounds the Lean build. Two
things stay outside it, and the options page says so: `doctor`'s probes and
the provenance `git` call, with short bounds of their own, and cddlib's facet
computation, which runs in-process where a C call cannot be interrupted.

### What a result means, on one page -- and `opt` saying how to close a gap

A user read `conditional_optimum` as close to a proof, was confused by an
`unsat` status on a proved optimum, and found certified branch and bound by
reading the code -- although `mixed --prove-optimal` has existed since 0.4.0.
All three were findable only by someone who already knew. **`docs/VERDICTS.md`**
is now the one place that says what each status and verdict means, why they
differ, the four optimisation results that look alike on screen and establish
different things, and `false` against `null` in a certificate. And every
message that leaves an integer optimum open -- `opt` with a gap, `mixed` at
`feasible` or `conditional_optimum` -- now ends by naming
`certo mixed SPEC --prove-optimal`.

### `matrix` answers the inertia of a symmetric rational matrix

The same user computed 120 479 inertias elsewhere, under a 32 by 32 limit,
because `matrix` did integers only. `question="inertia"` takes a symmetric
matrix of exact rationals and answers with a congruence -- `S A S^T = D` and
`S S_inv = I` -- so by Sylvester's law the signs of `D` are the inertia and a
verifier multiplies twice. `question="psd"` is PROVED by the same congruence
or REFUTED by a vector `x` with `x^T A x < 0`. The 51st certificate kind,
`symmetric_inertia`.

`sos` already had an exact LDL^T, and it stops at a zero pivot whose column is
not zero -- right for `sos`, fatal for an inertia: `[[0,1],[1,0]]` has no usable
pivot and inertia (1, 1, 0). Adding one row and column to another makes the
pivot `2 a_kj`, and that is a congruence too, so it goes into `S` with its
inverse.

A certificate is not what a loop over a hundred thousand matrices wants, and
the certified path measured 150 ms at 20 by 20. So `certo.inertia.signature`
gives the three numbers exactly by fraction-free elimination, 3.5 ms at 20 by
20 and 11 at 32 by 32, and says in its name and its docstring that it is not a
certificate. Checked against the certified path on 2000 random matrices and
against numpy's eigenvalues wherever they are unambiguous.

**Found on the way:** the table of certificate kinds said "forty-seven" and
was missing `branch_frontier`, `affine_semigroup` and `capacity_profile`,
three releases after the first of them. A test now compares that table with
the verifier registry, in both languages.

### `semigroup` decides with the facets, and "not pointed" needs a proof

**A claim with nothing behind it, found while measuring something else.** When
no grading was found, the certificate said `pointed: false` -- "I did not find
one" written as "there is none". The subset search that looks for gradings
missed 63 of 140 random pointed cones, so this was not rare. `pointed` is now
`true` with the grading, `false` with **non-negative integers, not all zero,
that combine the generators to zero**, and `null` when neither was found.
Looking for that combination one generator at a time is complete: a line in
the cone has a generator on it, so `-a_i` is in the cone for that `i`. A
certificate from before this still verifies, and its warning says what it never
showed.

**pycddlib, as `certo[polyhedra]`.** The double description gives the facets of
the cone exactly, and with them pointedness, cone membership and the separator
are decided instead of searched, and the grading is the one with the smallest
largest degree, by an exact LP. Measured before integrating: gradings for 140
of 140 pointed cones against 77; on 26 generators in dimension 5, a point
outside the cone decided in a hundredth of a second where Caratheodory gave up
after twelve. The separators, which were the reason for trying it, turned out
not to need it -- the subset search found 633 of 633 -- which is why this was
measured first.

Nothing cddlib returns is believed: a facet is a candidate vector, checked by
the same dot products as without it, and "outside the cone" is only said with
the separator that shows it. A test hands the code a facet that cuts the cone
and checks the point inside is still inside. Its own extra rather than part of
`numerics`, because pycddlib ships wheels only for Windows and elsewhere builds
against cddlib and GMP; CI tries to install it on all three systems and
warns, rather than fails, where it cannot. `doctor` has a row for it, and the
certificate says which backend answered.

**Also found:** a point Caratheodory gave up on was never offered to the
separator search, so it stayed "unknown" when the answer was a dot product
away. It is now tried, with or without cddlib.

### The semigroup search, 60 times faster, and gmpy2 measured and left out

gmpy2 was next on the list, on the promise that its rationals are 10 to 100
times faster than `Fraction`. Measured here they are 2 to 4.6 times faster,
most of the cost being the Python loop rather than the arithmetic -- and across
all 69 examples `Fraction` is **2%** of the profiled time, 2.5 seconds of 136.
A dependency for that is not worth having.

The one place it was not 2% was `semigroup` on 26 generators, at 17 seconds, 85%
of it in `dot`. The fix was not faster rationals but none: the graded search
recomputed `<u, cand>` at every node, and the degree is linear, so a step adds
the generator's degree -- an integer addition. 17.2 s became 0.29 s, and a
comparison against the previous version on 1104 random searches returned the
same answer, the same bound and the same node count in every one, which matters
because the node count is the budget.

### Rows named like edges lost their duals, and branch and bound paid for it

A user's certified branch and bound took 47 seconds on a 17-column packing
that their own took 0.2 on. Profiled, 175 of 177 seconds were the exact
route ENUMERATING duals at every node -- because the solver's dual had come
back empty. PuLP rewrites the characters it dislikes, `0-1` becoming `0_1`,
and certo read the duals back by the name it had given; every row named like
an edge, which is how anyone names a packing's rows, had none. Nothing was
wrong -- the exact route derives the dual from the problem when it has to,
which is why this cost time and never a certificate -- but deriving it meant
trying some 300 candidates a node where rounding one would have done.

The solver now sees positions, never names. On the user's four instances,
same optima, all `PROVED`: 47.0 s to 4.0, 132.8 to 6.7, 94.9 to 8.2, 21.2 to
4.4. The same rewriting made two names that differ only in such a character
the same name to PuLP -- refused as rows, and crashing CBC as columns -- and
positions cannot collide.

### HiGHS for every continuous solve, CBC kept for the integral ones

`opt` solved every LP by starting CBC as a subprocess and passing it files.
On a six-variable LP that took 258 ms, and HiGHS in-process, through highspy,
took 1.3. HiGHS was expected to be faster on integer programs too, and was
measured before it was trusted with them: on random MILPs it was 1.5 to 2
times SLOWER than CBC. So the split follows the measurement -- HiGHS for LPs
and for the relaxation of an integer program, CBC for the integral solve.
highspy joins `numerics`, since it needs numpy; without it every solve is CBC,
as before.

Every example was run both ways. Where LPs are many it shows: `family` 22.9 s
to 3.7, a sweep that certifies an LP per case 9.6 s to 3.5, `bisect` over a
bound 8.4 s to 3.9. Over all 68 that write a certificate the answers were
identical. Seventeen payloads differed; in every one both certificates
verified, twelve differed only in timestamps and the new `backend`, and five
in which optimal vertex a degenerate program returned.

Nothing about correctness moved: the exact route reconstructs and checks
whatever either solver returns. Two things were found on the way. HiGHS
reports the duals of a maximisation with the opposite sign to CBC's, on every
problem measured, so they are turned round on the way in and the exact route
starts from the same dual. And on a DEGENERATE program the two return
different optimal vertices, so two correct certificates of the same optimum
can now differ in `primal` and `dual` -- a first test said "identical" and was
wrong about the hexagon. The certificate records its `backend`, and
`CERTO_LP_SOLVER=cbc` puts every solve back on CBC for anyone reproducing an
earlier run.

### `certo report`: whose bug is it, and a folder to file it with

Almost every report this project received could not say whose fault the
failure was. An adapter's `AttributeError` filed as the user's own mistake was
certo's; a constraint `restricted()` dropped was found by hand, because no
solver could see it; a download that failed was the network. So the part worth
automating was never the form -- it was the TRIAGE, and certo already had the
pieces: `doctor` for the machine, `lint` for the spec, its own verifier for its
own certificates.

What it did not have was the traceback. `cli.main` turns every exception into
one line, which is right at a terminal and useless for deciding anything.
`report` re-runs the command keeping it, and names whose CALL failed by the
innermost frame belonging to certo or to the spec -- skipping library frames,
which is the version that survived its own test: the first rule took the
innermost frame outright, and would have filed certo handing numpy garbage as
nobody's.

**Nothing is sent**, and a test checks the module imports nothing that could.
The folder holds the spec, which may be unpublished; the printed link opens a
pre-filled issue carrying only version, platform and triage, or the private
advisory form for a certificate that verifies and is false. Home paths become
`<user>` in every spelling Windows produces. `--coverage` adds which kinds of
question certo could not settle here -- counts only -- which is the first route
by which that data can reach anybody but the machine it was recorded on.

When certo's own certificate fails its own self-check, it knows the bug is its
own, and writes the report without being asked: into the data directory, never
the working one, and never sent.

**The inbox.** Issue forms with the triage as a field `certo report` fills, a
workflow that labels from it, and private vulnerability reporting switched on
for what must not be public.

## [0.16.0] — 2026-09-23

**A real SDP solver behind `sos`, and a textbook idea measured and left out.**
A minor rather than a patch: `clarabel` joins the `numerics` extra, which is
new capability and a new dependency. No payload changes shape; the `sos`
certificate gains an optional `backend` field that older readers ignore.

### `sos` finds four times as many certificates

The numeric half of `sos` was alternating projections -- its own docstring
called it "slow and dumb next to an interior-point method", needing no SDP
solver "because there is not one here". There is one now: Clarabel, in the
`numerics` extra, maximising the smallest eigenvalue of the Gram matrix.

The certificate did not change and could not: rounding, exact projection,
exact LDL^T and the expansion that decides are the same code. A mistake in the
new search can cost certificates and cannot manufacture one.

**Measured before it was built.** Thirty random sums of squares, two to four
variables, degree four to six: projections certified 6, Clarabel 26, mostly
with denominator 1, and faster on every one. Motzkin -- non-negative, not a sum
of squares -- certified by neither. The margin says why: projections stop on
the BOUNDARY of the PSD cone, where rounding breaks semidefiniteness, and every
full-rank case came back from Clarabel with a margin of 1.

The four it still misses are sums of squares only through SINGULAR Gram
matrices, whose margin is zero: there is no interior to find. That sounded like
every inequality with an equality case, and was measured before it was
believed: the seven tight ones tried -- AM-GM in two, three and four variables,
Lagrange, a sextic -- all certify, because their Gram matrices are rational with
small entries and rounding lands exactly on the face. What fails is a sum of
FEW squares with GENERIC coefficients.

**Facial reduction was built for those and measured, and it is not shipped.**
It rescued none of the five. The minimal face containing every Gram matrix is
spanned by the polynomial's algebraic common zeros, so it is not rational; and
where rounding DID produce a rational face, the margin on it came back
negative -- the acceptance test checked that it was an exact projector of the
right rank, which proves it is a face and not that it is THE face. The rational
certificate exists, on a lower-rank sub-face the interior point never exposes.
No wrong face produced a wrong certificate, because the exact expansion that
decides is the one it always was.

Both searches are tried, best first, so installing Clarabel can only add
certificates; without it `sos` runs exactly as before, and `doctor` says what
that costs.

## [0.15.2] — 2026-09-23

**A guard that passed while measuring nothing, and the release that could
outrun its own tests.** A patch: nothing in the package changed behaviour.
Both defects are in how this project checks itself, which is the part it is
least entitled to get wrong.

### The hermeticity guard was blind on 3.11

0.15.0 added a guard that reports which `doctor` tests read the machine they
run on. It failed CI on ubuntu and windows Python 3.11, and passed on 3.12
and 3.13 everywhere — including here, which is why it shipped twice.

The instrument subclassed `pathlib.Path`. Before 3.12 `Path` is abstract: it
has no `_flavour`, so `class SpyPath(Path)` builds a type that raises the
moment anybody constructs it. 3.12 rewrote `pathlib` and it happens to work.
It now subclasses `type(Path())`, the concrete class on every version.

**The worse half was the exception handling.** `_fixture_reads` wrapped the
test in `except Exception: pass`, which on 3.11 swallowed the instrument's
OWN failure: every doctor test raised on its first `Path(...)`, counted
nothing, and was reported hermetic. A guard that passes while measuring
nothing is worse than no guard, because it is also a claim.

So the instrument now proves itself before it reports — one read inside the
fixture that must not count, one outside that must — and raises, naming the
interpreter, when it does not intercept. A residual failure is now loud and
specific instead of silently green.

And one assertion was removed rather than fixed. "This name is on the
allowlist and reads nothing" requires the instrument to be COMPLETE, and
completeness is exactly what varies between interpreters: a read reaching the
machine by a route this does not wrap looks like no read at all. The opposite
direction is safe under the same uncertainty — an instrument that under-counts
can MISS a surprise but never invent one — so only that one is asserted. The
other is printed.

### Publishing could outrun the matrix

`publish.yml` ran its tests on ubuntu 3.12 alone while `ci.yml` ran nine
combinations. So 0.15.0 and 0.15.1 both reached the index green while `tests`
was red on 3.11, and nothing in the release path looked.

That is the argument the `guard` job is built on — two numbers nobody compares
drift — one level up, about two suites. `publish.yml` now runs the same matrix
`ci.yml` does, and a release waits for all of it. A few minutes slower, and it
can no longer ship ahead of its own tests.

## [0.15.1] — 2026-09-23

**The MCP server was holding the file pip needed to replace.** A patch: no
payload changes, no new kind, one line of configuration that had been wrong
since the server was registered at all.

### Why upgrading broke the install three times on one machine

`doctor --register-mcp` wrote `"command": "certo-mcp"` — the launcher pip
generates. On Windows a running process holds its own `.exe` open for its
whole lifetime, so `pip install --upgrade` failed with

    WinError 32: the process cannot access the file because it is being
    used by another process

and by then pip had already removed the old package. The install was left
with no `certo` to import and a `~certo` directory behind it. `doctor
--repair` cleaned that up afterwards, every time, and nothing stopped it
happening again.

**The way out had been there all along.** `certo.mcp_server` has a
`__main__`, and the console script only ever called its `main`. Registering
the server as `python -m certo.mcp_server` moves the lock onto the
interpreter, which pip never replaces, and leaves the shim free. Demonstrated
rather than argued: with the server running the new way, `certo-mcp.exe` can
be renamed — which is precisely the operation pip performs on an upgrade.

**Portable on purpose.** The first version of this wrote `sys.executable`,
which pins the environment and is the more accurate thing to say — until you
notice that `.mcp.json` is a file people commit. An absolute path carries one
machine's user name into a shared config and starts nothing on anyone else's.
The default names `python`; pinning is available by passing an interpreter,
for a config that is yours alone.

Running `certo doctor --register-mcp` again is how an existing config is
fixed: an entry naming the shim does not count as already registered, so it
is rewritten, and every other server in the file is left untouched.

## [0.15.0] — 2026-09-23

**A transformation that changed the problem, a search that finds what the
last release could only check, and the release step nobody had written.** No
payload changes shape; the two new optional fields on `capacity_profile` say
where a proposal came from and older readers ignore them.

### `restricted()` was dropping every load — and two more like it

A user built a packing carrying `t0 <= 0`, restricted it to t0's own kind,
and got back a model that admitted `t0 = 1`. `PackingSpec.restricted()`
constructed the new spec without passing `loads`. Their sentence is the one
worth keeping:

    a correct solver cannot repair that omission

Every optimum it reported was a true optimum of the model it was handed, and
nothing downstream can notice, because nothing downstream sees the model that
was meant.

The fix is not "pass the loads". Keeping some kinds is exactly forcing the
other items to zero, so what leaves a load is a TERM, not the constraint. A
load whose items all disappear becomes `0 <= bound` — vacuous when the bound
is non-negative and INFEASIBLE when it is negative, so dropping it would turn
an infeasible restriction into a feasible one, silently, one level down.

Auditing for the same shape found `LPSpec.relaxed()` losing `target` and
`load_names`, and then a reflection over the tree found a transformation
nobody had looked at, `LPSpec.frozen()`, losing the same two. **Three of the
six transformations in the repository**, and not one said anywhere what it
was supposed to preserve.

`frozen` is also where copying the field across would have been the WRONG
fix: its residual objective is missing the constant the frozen variables
contribute, so a residual optimum `z` meets the original target `T` exactly
when `z + const >= T`. The target is SHIFTED, not carried. Finding the
omissions is mechanical; deciding what each should have been is not.

### Transformation contracts

Every transformation now declares a RELATION — equivalent, restriction or
relaxation — and what may legitimately differ, field by field with a reason.
The relation is not decoration: it says which direction a comparison between
the two optima is allowed to go, which is what a reader holding two numbers
actually wants.

The expectation is DERIVED rather than remembered. `transformations()` finds
them by looking for methods that construct a spec — catching `relaxed`, whose
return annotation says nothing, which is exactly the one that had the defect —
and a test requires each to have a contract and to change nothing it does not
declare. A transformation added next year without one fails there, instead of
losing a constraint in somebody's model two releases later.

### `certo profile` now FINDS the profile, not only checks one

0.14.0 could admit a piecewise-affine capacity profile. It could not produce
one. Now a `ProfileSpec` with no segments means "find them", and the search
is **exact, with no sampling anywhere**.

`f(t)` is the minimum, over dual-feasible `y`, of `alpha_y + beta_y t`, so it
is the lower envelope of a finite family of lines and every line comes from
one linear program. That turns discovery into a question with a termination
argument rather than a grid: solve at both ends; if the lines agree the piece
is settled; otherwise they cross at `t*`, and solving there either confirms
`t*` as a breakpoint or exhibits a third piece strictly between. Breakpoints
are computed from two lines meeting, never guessed.

**Nothing it finds is trusted.** The search produces a PROPOSAL, and
`certify` admits or refuses it on exactly the same terms as one written by
hand. A search with a bug cannot produce a wrong certificate, only a refused
one — which is why this half could be built after the checking half instead
of before it, and it earned that immediately: the first version rebuilt its
sources with `exact.primal_from_dual`, which pins a candidate by
complementary slackness without requiring `x >= 0`, and returned negative
masses. The checker refused them. Sources are now SOLVED for, because
feasibility is the whole job of a source.

On the instance a user wrote by hand it recovers their answer exactly — the
breakpoint at 1/2 and both duals, entry for entry — from five linear
programs.

### An empty program is vacuous, and says so

`certo opt` on a program with no variables and no rows raised
`ValueError: min() iterable argument is empty`. The line that caused it
carried the right comment already — *"`None`, not 0.0, when there is no dual:
the smallest entry of a vector nobody produced is not zero, it is nothing"* —
and only the exact branch disagreed with it.

It now returns the empty sum, zero, marked `vacuous` and **with no
certificate**. A certificate of the optimum of a program with no columns
establishes nothing, and reporting "EXACT optimum certified: 0" would be a
vacuous result wearing a good one's clothes.

### `verify` accepts the dict it serialises to

A revalidation adapter read certificates back from JSON and passed the dict
to `verify`, which answered `AttributeError: 'dict' object has no attribute
'kind'` — in the one function an adapter is certain to call, naming neither
the problem nor the fix. The group filed it as their own error; it was
certo's. A dict that round-tripped through JSON is unambiguously a serialised
certificate, so it is deserialised rather than refused, and anything else is
refused by name saying what would have worked.

### `certo verify --tamper`, and one implementation of it

certo's own suite takes a valid certificate, changes one payload field and
requires the change to be noticed. A user rebuilding that around THEIR
certificates asked for it as a command. It is now `certo.tamper`, and certo's
adversarial suite imports it — one implementation rather than two that drift.

It REPORTS rather than asserts: an uncaught field either carries no claim, and
does not belong in a payload that says it is checkable, or carries one nobody
checks, and only a reader can tell those apart.

### The release step nobody had written

`publish.yml` ran guard -> tests -> build -> publish and stopped, so **ten
tags reached PyPI with no GitHub Release** — every version from 0.11.1 to
0.13.0, while the repository's front door still advertised 0.11.0. Nothing
was broken; a step that did not exist simply never ran. It exists now, after
`publish` deliberately: a release note announcing a version that failed to
reach the index would be a document saying something the world does not
confirm.

Its first draft extracted the CHANGELOG section with a regex whose
backslashes did not survive YAML and the shell — awk read the bracket escape
as a character class and matched nothing, so every note would have shipped
empty. Checked against three real sections before being written, and replaced
with a prefix test that has nothing to escape.

**And the project page now states its version.** It named none, so the only
thing a test could check was its counts — which is how it went a whole cycle
with every count passing while `All forty-three` sat beside a chip saying 48,
and while it mentioned no command added since 0.10. A page that states its
version can be tied to `__version__`; shipping without updating it now fails
the suite instead of somebody's expectations.

### A measurement that cancelled a refactor

The backlog carried "derived expectations for the seams `doctor` reads", at
M, on the strength of three tests that had agreed with a bug. Instrumenting
first — which is cheap — said something else.

The first instrument counted syscalls and reported eleven of twenty-three
tests reading the real machine. It was the wrong instrument: `Path.resolve`
on a directory the test just created is a real call that reads nothing of
anybody's machine. Counting only reads that LEAVE the fixture said
**eighteen of twenty-three are hermetic**, and all five that are not read the
real machine deliberately, asserting properties that hold whatever it looks
like.

The item was aimed at a defect 0.11.7 had already fixed one test at a time.
What was missing was something that notices a NEW test quietly joining the
non-hermetic group, and that is what shipped: a guard with a five-name
allowlist, each with a reason, failing in both directions — a test that leaves
its fixture without saying so, and a name whose reason no longer describes
anything. An M-sized refactor of the file with the subtlest bugs in the
repository, avoided by an afternoon of measurement.

## [0.14.0] — 2026-09-23

> **Never published on its own.** There is no `v0.14.0` tag and no 0.14.0 on
> PyPI: this work reached the index inside **0.15.0**, which is the version to
> install for it. The section is kept because it says what changed and why.

**Three asks from a research group using 0.13.0 against a chordal-graph
problem.** A minor rather than a patch: `capacity_profile` is a NEW kind --
the fiftieth -- so no existing payload changes shape.

### `certo profile` — a certificate whose subject is a FUNCTION

Every other kind here settles a number or a yes. This settles

    f(t) = max { gain : load on ONE named row <= t, every other load <= 1 }

on a whole interval: concave, piecewise affine, with breakpoints. The group
had written one by hand -- `f_e(t) = min{6 + 3t, 7 + t}` on `[0,1]`, with a
dual per branch and sources at `t = 0, 1/2, 1` -- and asked for the machinery.

**It is not `parametric`, and the difference is the point.** That certifies a
BOUND for a family whose parameter sits in the data, `A(p)`, `b(p)`, `c(p)`.
Here the parameter is one capacity and the answer is a FUNCTION.

**Why finite data settles a continuum**, which is the whole argument:

  * a dual's feasibility is `A^T y >= c` and never mentions a capacity, so ONE
    dual bounds every `t` in its segment at once;
  * two sources at a segment's ends attain the whole segment, because
    interpolating them is feasible at the interpolated capacity and its value
    is the interpolation;
  * sorted segments sharing endpoints tile the domain.

Bound plus attainment plus coverage is an EQUALITY, not a bound.

**What it is for.** `f(1)` is the ordinary optimum; the shape near zero is
what a single optimum throws away. Two chordal pieces can be the same graph
with the same gap, and gluing copies along one interface leaves the gap
bounded while gluing along another makes it grow linearly. The difference is
in the profile.

You supply breakpoints, duals and sources -- finding them is parametric
programming and any solver may do it. `alpha`, `beta` and every value are
recomputed from the columns. A profile whose segments leave a gap, whose dual
misses a column, whose source overloads a row, or whose bound never meets its
source is refused **with no certificate**: a profile that does not hold is not
a smaller profile.

Two defects found while building it, neither by review. The concavity test
compared the slopes the wrong way round and flagged the correct instance --
slopes 3 then 1 -- as a failure, caught by running it against a real profile.
And the adversarial suite found six payload fields that no check recomputed:
`at_lo` and `at_hi` were deleted rather than excused, since they only
duplicated values already in `sources`, and the rest are now re-derived.

### `certo verify --tamper` — the forgery battery, as a tool

certo's own suite takes a valid certificate, changes one payload field and
requires the change to be noticed. A user rebuilding that around THEIR
certificates asked for it as a command, which it should have been.

It is now `certo.tamper`, and **certo's own adversarial suite imports it** --
one implementation rather than two that drift. It REPORTS rather than asserts:
an uncaught field either carries no claim, and does not belong in a payload
that says it is checkable, or carries one nobody checks, and only a reader can
tell those apart. `--tamper-all` also probes the fields certo records as
descriptive for its own kinds, which is what you want for a certificate that
is not one of certo's.

### `verify` accepts the dict it serialises to

A revalidation adapter read certificates back from JSON and passed the dict
straight to `verify`. What came back was

    AttributeError: 'dict' object has no attribute 'kind'

in the one function an adapter is certain to call, naming neither the problem
nor the fix. The group filed it as their own error. It was certo's. A dict
that round-tripped through JSON is unambiguously a serialised certificate, so
it is now deserialised rather than refused -- the mistake stops being possible
instead of getting a better message -- and anything else is refused by name,
saying what would have worked.

## [0.13.0] — 2026-09-21

**Three things, and the thread joining them is who certo is for.** The
ranking in `BACKLOG.md` had always been made as though the reader were a
referee checking one finished argument. The likelier caller is a model
testing and discarding routes quickly, and `status.py` has said so since it
was written -- *"an LLM that reads `unknown` writes `no solution exists`;
you have to distinguish why"*. These three are what that consumer needs and
did not have: more of the map, a way to find out where the map is blank, and
the ability to stop.

A minor rather than a patch: `affine_semigroup` is a NEW kind -- the
forty-ninth -- so no existing payload changes shape, and certificates
written before this are untouched. Two new optional fields on `Limits`,
which older readers ignore.

### `certo semigroup` — affine semigroups, as a checker

`cone` answers questions about the RATIONAL cone over a set of generators. A
semigroup is what you can actually reach by ADDING them, and the difference
between the two is exactly where normality lives. That gap was unreachable:
for `S = N(1,0) + N(1,1) + N(1,3)` the point `(1,2)` is in the cone, is in
the group -- which is all of `Z^2` -- and is **not** in the semigroup, and
certo could not say any of it.

Now it says all three, and each is arithmetic: non-negative rational
coefficients for the cone, integer coefficients via Hermite normal form for
the group, non-negative integer coefficients for the semigroup. Together
they **refute normality**.

**Why every search here terminates.** A pointed semigroup carries a grading:
a functional `u` with `<u, a_i> >= 1` on every generator. Then any
representation `v = sum c_i a_i` with `c_i >= 0` satisfies
`sum c_i <= <u, v>`, so the search is over a finite set whose size is
computed rather than guessed. **The bound travels in the certificate and
`verify` redoes the search rather than believing it** -- which is what a
negative answer costs, and why it means something. The grading is also
*chosen* rather than taken: every valid functional proves pointedness
equally, but a small one is a cheaper search, and on the first real instance
that was a bound of 1 against 11.

**A point outside the cone carries a separating functional**, not a promise:
`y` with `<y, a_i> <= 0` and `<y, v> > 0` is one vector checked by `k+1` dot
products, instead of a claim that some search was exhaustive.

**Not pointed is an answer about the object, not a failure.** With no
grading no search here is finite, so the command returns `out_of_theory` --
together with the certificate it can still establish, since the generators,
the rank and the cone answers remain exact.

**It never claims a semigroup IS normal.** A witness refutes normality;
establishing it means deciding membership for every lattice point of the
cone, which is what Normaliz is for. `normal` is null in the payload on
purpose, so a reader of the certificate alone cannot mistake an absent
witness for a proof.

The adversarial suite found nine payload fields stating conclusions that
nothing recomputed -- `pointed`, `minimal`, `rank`, the normality summary,
the degrees, the redundancy claims. All are now redone from the parts they
summarise. The two that survive mutation are excused by name with the
reason: any *valid* grading defines a search space containing every
representation, so swapping one for another changes no answer.

And the base case had a real defect, found by a test rather than by review:
the search only compared a point to the target AFTER taking a step, so the
ORIGIN came back "not in the semigroup" -- and then, being in the cone and
in the group, certified **every** semigroup non-normal from its own zero.
Zero is in every semigroup by the empty combination. A wrong `unsat` is the
one failure this project cannot have, and it was sitting in the base case.

### A proposed minimal generating set, decided

`hilbert` on the spec proposes a set and certo settles whether it is the
minimal generating system of `S`. This is the one POSITIVE assertion in the
command, and it is worth the contrast with normality, where the opposite
holds: for a pointed semigroup the minimal generating set is unique and is
exactly the set of irreducible non-zero elements, so the two inclusions are
both finite questions and their conjunction is the equality.

Three bounded checks, all on the grading that already shipped: every element
is in `S`, every element is IRREDUCIBLE, and every generator is reachable
from the proposed set. Irreducibility has a characterisation that costs one
rung: `h` is reducible exactly when some generator `a` has `h - a` in S and
`h - a` non-zero, so it is `k` membership questions of strictly smaller
degree. A reducible element comes back with the decomposition that reduces
it, because "not irreducible" is a claim and a claim carries something.

**Unreachable and undecided are not the same answer**, and the first version
of this counted them together: a zero in the proposed set breaks the grading,
every search below it gives up, and "could not tell" was being reported as
"does not generate". That is the substitution this module exists to refuse,
one level down.

### certo now records the questions it could not settle

Every `out_of_theory`, `timeout`, `unknown_solver` and `resource_exhausted`
is an instance of a question somebody brought and this tool could not
answer. Nothing recorded them. The ledger looked like the place and is not:
it is opt-in, and it ties a CLAIM to a re-verifiable artefact, which an
unanswered question does not have. Read for coverage after a year of
releases, the ledger held **two lines**, both conclusive.

So there is now a separate log, and it is **on by default** -- a switch
nobody remembers to flip measures nothing. What it holds is numbers about
SIZE and nothing else: the command, the status, the engine, which surface
asked, the version, and whichever allowlisted scalars the result already
reported. Not the detail string, which interpolates the caller's own names;
not a title, not a path, not a spec, not an answer.

Because a tool whose whole argument is that it does not claim more than it
knows does not get to start writing files quietly either: it writes one file
in the user's data directory and never the working directory, says so once
the first time, is reported by `certo doctor`, stops rather than rotating
when it fills -- discarding the oldest evidence is the failure it exists to
fix -- and never fails a command when it cannot be written.
`CERTO_NO_COVERAGE=1` turns it off everywhere; `CERTO_COVERAGE_FILE` moves
it.

### An example answering "certo is not a sweep engine"

A user went outside certo to compute an invariant over thousands of chordal
graphs before deciding what to certify, on the grounds that "its spec is a
`.py` with `spec()` per instance". The conclusion -- fast search, exact proof
-- is right; the premise stopped being true in 0.11.4, when `api.run` began
taking a spec OBJECT, and `chordal` has been a built-in filter throughout.

`examples/sweep_with_scipy.py` runs `scipy.optimize.milp` INSIDE a sweep
predicate, so the search and the artefact come out of one run: the family
already up to isomorphism and filtered, `collect` giving min, max, the mean as
an exact rational and the extremal graphs in graph6, the level reported
honestly as `reproducible` with the uncertified evaluations counted, and
`cert_mode="failures"` certifying only the counterexamples.

**And a measurement worth having before taking that advice.** scipy is the
SLOWER of the two paths at these sizes, by a factor of ten, for the same
numbers: 3.99 s against 0.42 s over the 1614 connected chordal graphs on eight
vertices. A `milp` call spends about 2.5 ms on setup before HiGHS sees
anything, and an independence number on eight vertices is a quarter of a
millisecond of Python. Over thousands of small instances the obvious loop
wins. The example says so, and keeps both paths -- scipy is optional and is
not a certo dependency, so without it the fallback runs and produces the same
calibration.

### The enumeration that had no bound at all

`graphs.enumerate_graphs` ran `geng` under
`subprocess.run(capture_output=True)`: no clock, no memory cap, all of stdout
in a buffer, on an `n` the caller chose. At n=12 that is more graphs than the
machine has memory for, and the only thing that ended the run was the
operating system.

It is now read as it goes and stopped by two bounds, both on `Limits` and
both deliberately SEPARATE from `timeout_ms` -- enumerating every graph on n
vertices and deciding a formula are different jobs, and giving them one
number because both are "time" is the quiet substitution this project
refuses elsewhere.

**A truncated enumeration is never returned as a shorter list.** Partial
output is discarded and the bound propagates, because a prefix of the graphs
looks exactly like all of them and `sweep` would go on to report that every
graph on n vertices satisfies the predicate. The engines turn it into
`timeout` or `resource_exhausted` -- inconclusive, and inconclusive for
different reasons, which is the point of having six states.


## [0.12.1] — 2026-09-21

**Six things a user reported, and three of them were not what they
looked like.** A patch rather than a minor: nothing here changes an
existing payload. `branch_frontier` is a NEW kind -- the forty-eighth --
so certificates written before this are untouched by it.

### A search that ran out of budget now leaves something

Asked for by a user as "a certified weighted packing primitive with frontier
state". The weighted packing was already there -- `PackingSpec` carries gains,
`bb` runs on the LPSpec, and `branch_bound` certificates already hold a
weighted tree. What was missing was the frontier, and the code said so:

```python
def _partial(nodes, seen, incumbent, best_bound, minimising):
    """What a stopped search knows. Not a certificate -- a status report."""
```

A stopped run returned `resource_exhausted`, `None` for the certificate, and
threw away the stack of nodes it had not opened. Hours of search leaving
nothing to verify, archive or combine.

`branch_frontier` claims an interval -- `[incumbent, bound]` -- a design that
attains its lower end, and **a frontier that accounts for everything still
open**. That last clause is checked the way a closed tree's completeness is:
every branching node has all its children, and every child is closed,
branching or declared open. It does NOT claim the incumbent is optimal, and
`verify` warns so on every one.

An open node carries its PARENT's dual and the parent's fixings with it: a
child's feasible set is a subset of its parent's, so the parent's dual bounds
it too, and both halves are checked. The first version stored that dual
against the child's own fixings -- a vector against a matrix it never came
from -- and every open node failed.

Five forgeries were tried and each fails on its own check: a dropped open
node, an open bound lowered to the incumbent, the interval narrowed by hand,
a parent reassigned to the root, and one node's dual moved to another.

**What this does not do, deliberately:** resume. Emitting a frontier is not
the same as retaking one, and what is guaranteed when two partial runs are
recombined is a decision nobody has been able to state yet. Nothing here
forecloses it.

### One missing field, two symptoms, reported as two items

A user auditing a nested sweep wrote their own checker, because the top-level
report did not say what the inner certificates established -- and separately
saw a warning that the predicate had not been re-run on artefacts carrying
their own proofs. Building `examples/sweep_range_nested.py` to reproduce it
showed the two were one thing.

**Only the top-level result was stamped.** `emit` does that once, on its way
out, so every child of a `sweep_range` went in with a version, a timestamp and
no `spec_path`. Not a cosmetic loss: `_replay` needs the path to re-run the
predicate, finds none, and `sweep_strength` falls to `RECORDED`. So a size
whose predicate DID certify was summarised as *"recorded only, predicate NOT
certified"*, and the range faithfully repeated it.

Children are stamped before they are embedded now, and the same sizes report
`reproducible`. Where the report still says a predicate is not fully
certified, that is the tool being right: a predicate that returns no
certificate for some inputs has not certified them, and saying so is the
distinction the whole command is built around.

`examples/sweep_range_nested.py` runs the three-level shape in the suite --
`sweep_range` over `sweep` over `lp_dual` -- because what a nested artefact
carries, and what it loses, is invisible on a flat one.

### `--brief`

`--cert-all --json` puts the whole proof on stdout: a range over three sizes
and thirty-four graphs is already 94 KB, and a reader piping that into `jq` to
see a verdict has paid for a proof they did not ask to read.

`--brief` replaces the certificate with what identifies it -- kind, digest,
solver-freedom, and the size of the thing it stands for -- and changes nothing
else. 94 KB becomes 0.5 KB. The certificate still goes to `--cert` if it was
asked for: a summary is for reading and the artefact is for keeping.

### `doctor` warned about a source tree while `pip show` was right

Reported against 0.12.0, and it was the check added in 0.11.7 crying wolf in
the common case. Digging found a third thing neither of us expected: **a
`~`-prefixed directory pip abandoned mid-install is read by
`importlib.metadata` as a real distribution.** So this machine had three
copies of the metadata answering at once -- the checkout's `egg-info`, the
real install, and a leftover from the 0.12.0 upgrade still claiming 0.11.7 --
and the check reported the first one it found.

There are four answers and the first three were being given as one:

* an install that agrees with the code -- quiet, **even beside a source tree**
* an install that disagrees -- stale, and it names both
* only a source tree -- no install at all, which is the 0.11.7 case
* only a leftover -- the worst one: anything reading the packaging metadata
  gets the version pip failed to replace

A leftover is now named wherever it appears, with `--repair` beside it.

### `exists` called a question contentless that `cover` certified

Same spec, two commands: `cover` on an empty universe returns PROVED with an
`exact_cover` certificate -- "0 parts, every one of the 0 elements in exactly
one" -- while `exists` returned `out_of_theory` and "the question has no
content".

The refusal was the vacuity reflex misapplied. Vacuity matters when a
hypothesis set is contradictory, because the proof is then about nothing. Here
the question has an answer and a witness: the empty family IS a cover of the
empty universe. So it is answered, with the warning saying what it does not
establish, and the two commands agree.

Widening the declaration for it surfaced that `KIND_OF["exists"]` had said
`drat` and nothing else, while the SAT path has always emitted the cover it
found. Only the refuting example exercised it, so the
declaration-against-emission check never saw the other branch.


## [0.12.0] — 2026-09-20

**A minor bump, because the spelling of two certificate kinds moves.**
Nothing about the schema changes and certificates written before this
still verify -- `_key` was always order-insensitive -- but an
`exact_cover` or a clique packing produced after it differs from one
produced before, and that is what a minor is for here.

### Integer labels were sorted as text

`10` before `2`. `cover.edges_of` sorted a vertex set with `key=str`
unconditionally, so a clique on `{2, 10}` came out as the edge `(10, 2)` --
the larger vertex first -- and a caller who canonicalised numerically, as
anybody would, was comparing against `(2, 10)` and finding a foreign edge.

`_key` is order-insensitive, so certo's own comparisons survived it. What did
not survive is the ORDER THAT TRAVELS: the certificate carried `(10, 2)` while
the same certificate carried the vertices in the caller's order, so one
artefact held two orderings of one object. The user's workaround was relabelling
everything `v0002`, `v0010`.

`key=str` was there for a reason -- labels of mixed types have no order between
them and `sorted` raises -- so the natural order is tried first and the text
order is the fallback. That is the case that needs a rule rather than the case
that has one.

### And the clique item name was not injective

Found while fixing the above, in the same family: `cliques_in_graph` built its
item name by CONCATENATING the labels, and concatenation is not injective on
integers. `(1, 112)` and `(11, 12)` are both ascending and both spell `1112`.
It survives to n = 111 and then fails as "duplicate item names in the
packing", which sends the reader hunting through their own code for a repeat
they did not write. The labels are separated now.

Both change the names and the ordering inside `exact_cover` and clique
packings, so certificates produced before this differ from ones produced after
-- in their spelling, not in what they establish.


## [0.11.7] — 2026-09-20

**Three defects in the diagnostics, all found by installing 0.11.6 on
the machine that built it** -- and two of them had a test that agreed
with the bug.

### `doctor` reported an install that was not there

All three found while installing 0.11.6 on the machine that built it.

**The metadata check hid the state it was written to detect.**
`importlib.metadata` searches `sys.path`, and a source tree carries
`src/<name>.egg-info` the moment anybody runs `python -m build`. With
`PYTHONPATH=src` that egg-info answered like a package, so `doctor` reported
`metadata [ok] 0.11.6, matching the code` on a machine where `pip show
certo-math` returned nothing and `import certo` failed.

There are three answers, not two, and the third was being given as the first:
installed and agreeing, installed and stale, and **not installed at all** --
which is now told apart by asking the distribution WHERE its metadata was
read from, and comparing that against the site-packages roots.

**The `.deleteme` marker was never found on a real install.** It derived the
launcher directory from site-packages by going up one: from
`<prefix>/Lib/site-packages` that lands on `<prefix>/Lib/Scripts`, which does
not exist. They live at `<prefix>/Scripts`, and on POSIX the layout differs
again. `sysconfig` is asked now.

The test did not catch it because the test built its fixture the same wrong
way -- a test that confirms the bug rather than finding it. And four `--repair`
tests patched only `_site_roots`, so they read the real machine; one of them
calls `apply=True` and would have deleted `.deleteme` files out of whoever ran
the suite. A test that reaches outside its fixture to remove things is worse
than the bug it guards.

**And the same defect was in a second place.** `cli.installed_version`, which
drives the drift banner on `certo --version`, asked `importlib.metadata`
itself -- so it read the source tree's `egg-info` as an install exactly as
`doctor` did. There is one implementation now: two answers to one question is
how they came to disagree, which is the failure this guard exists for.

**Third time for the same Windows short-name mismatch.** A resolved child
compared against an unresolved parent is false whenever `JTRAVE~1` and
`jtraverso` are the same directory under two spellings. Neither side trusts
its caller now.


## [0.11.6] — 2026-09-20

**The header contradicted the certificate, a pointer checked nothing,
and an install could not be repaired by the tool that diagnosed it.**
Every item came from somebody running certo on their own problem.

### The header contradicted the certificate

A user put it exactly right: *in a tool whose thesis is "do not trust the
header, trust the certificate", the header being the thing that misleads is
the most expensive failure available.* Three instances, all on the surface,
none in the engine.

**`--gap` reported ZERO when the gap was 3/2.** The integral half of a gap was
built explicitly; the fractional half was inherited from the spec. So a
`PackingSpec(integer=True)` compared the integer optimum against itself:

```
integer=True   ->  mu=1     nu=1  gap=0      | payload.objective=5/2
integer=False  ->  mu=5/2   nu=1  gap=3/2    | payload.objective=5/2
```

A gap of zero is the strongest possible conclusion in this domain, and it came
out of a flag combination; it contaminated a user's first full sweep, seven
orders, all "gap 0". Both halves are constructed here now, which is what a gap
IS, and `relaxed_for_gap` says the spec's own flag was overridden rather than
doing it quietly.

**`--gap --target` accepted the flag and never compared the number.** The
verdict came back `SATISFIABLE` either way. It compares against `nu` now and
reports `reached` and `deficit` -- and the verdict distinguishes the two cases
that matter: not reaching a target REFUTES only when the integer optimum is
global. Below that, `nu` is a point somebody found, and "we did not get there"
is not "it cannot be got to". `mixed` gained the same `reached`, so a script
stops inferring a boolean from a verdict or parsing it out of prose.

**The optimum was only reachable at
`certificate.payload.fractional.payload.objective`.** Not a path anybody
deduces without reading the source. The gap path reports `objective` under the
same name `opt` uses for the same number.

### `certo what <command>`

It read like the obvious thing to type and was `unrecognized arguments: opt`.
Naming one now asks the same question about one command.

### An interrupted launcher is a leftover too

pip leaves two markers, and `--repair` knew one. `~`-something is a rename it
did not finish; `something.deleteme` is a launcher it could not replace, left
beside an orphaned `.exe` whose package is gone -- which is the state a user
was in when `certo doctor` was precisely the thing they could not run. The
second marker is detected for the runs where certo does still start. The
orphan `.exe` itself is not removed: it is not pip's marker, and guessing
there would be worse than the problem.

### A binding named a certificate and checked nothing about it

`lean_binding` says *this is what THAT certificate assumed, and this Lean
declaration provides it*. The entailment was re-asked from the formulas in the
payload, correctly. What tied the binding to the certificate it is about was
the string `"certificate": "out/counting_bound.json"` -- a PATH, and nothing
recomputed it:

```
honest  : VALID | certificate = out/counting_bound.json
forged  : VALID | certificate = out/a_file_that_does_not_exist.json
```

Same verdict, a file that is not there, and a `certificate_kind` it never was.

The certificate travels now. `verify` re-checks the link without a disk: the
embedded source has to verify on its own terms, its kind has to be the one
claimed, and its provenance has to be the spec whose hash the binding
recorded. Optional, so a binding written before this carries one check fewer
rather than failing, and the schema stays at 4.

The guarantee is exactly as strong as the inner verifier and no stronger --
tampering with the core's `core_smt2` is caught, tampering with a field that
`unsat_core` does not check is not. That is worth saying rather than implying
a seal.

`status` learned the edge too, so the certificate a binding is about stops
reading as an unconsumed result sitting beside it.

### The manifest derives the relation nobody declared

A user with 72 cone certificates and 72 Smith certificates asked for
dependencies between certificates: `status` reported the matrix ones as having
no consumers, though they justify the cones' regularity.

The obvious answer is a stored reference -- a digest in the parent. It is the
wrong one, and worth writing down why: `verify` takes one certificate and no
filesystem, so a stored digest is a field nothing can ever check. It would
have been the same defect as the binding above, added deliberately.

So the relation is COMPUTED FROM CONTENT. A cone declares a lattice; a Smith
certificate is about a matrix; the edge is a fingerprint match, on the same
Horner recipe used to cross a language boundary. Neither certificate mentions
the other, there is nothing to forge, and two people who produced the set
independently get the same edges.

What an edge is NOT, and the manifest says so: a dependency. A cone's
regularity is established by its own `multiplicity == 1`, computed and checked
by its own verifier. A Smith certificate over the same lattice corroborates it
and does not carry it. Reading the arrow as a premise would turn a
corroboration into one, which is the substitution this project exists to
refuse.

### `certo doctor --repair`

`doctor` has diagnosed the interrupted install correctly for releases -- pip
renames what it is replacing to `~`-something, and a held-open `certo-mcp.exe`
stops it between the rename and the cleanup, leaving the package present twice
under two names. It said so and stopped there. It hit again during the 0.11.5
release, which is about the eighth time.

`--repair` lists what was left behind. `--repair --apply` removes it. Preview
is the default and applying is a second decision, because the target is inside
site-packages: a wrong guess there breaks an environment rather than a file.

It touches only entries whose name begins with `~`, directly inside a
site-packages root, that resolve back inside it -- pip's own marker for a
rename it did not finish, and nothing else. It does NOT reinstall: running pip
from inside the tool would hide which of the two failed, and the reason the
install broke is usually still running, so `--repair` names what is holding
certo's scripts before listing anything.

Two bugs fell out of writing it. The old probe counted the same leftover twice,
because `site.getsitepackages()` returns overlapping roots -- it reported ten
where there were five. And the first version of the new one compared a
resolved path against an unresolved root, so on Windows, where `JTRAVE~1` and
`jtraverso` are the same directory under two spellings, every entry looked
like it pointed out of the tree and the repair found nothing at all.

### A structural check on the Lean certo emits

*Could we certify that the Lean is syntactically valid, without building it?*
Not as asked, and the reason is worth writing down: Lean 4's grammar is
EXTENSIBLE, so what parses depends on what is imported. `!![1, 2; 3, 4]`
without `Mathlib.LinearAlgebra.Matrix.Notation` fails with `unexpected token
';'` -- a parse error caused by a missing import. There is no
import-independent notion of "syntactically valid Lean", and `lean` has no
parse-only mode.

What is decidable without a toolchain is narrower and useful: the invariants
certo's own emission must satisfy. `check_emission` checks them in
milliseconds -- balanced namespaces, every declaration reaching its `:=`, a
`/--` attached to a declaration, `sorry` present exactly when the header says
so, imports matching what the exporter declares.

Measured against the only exporter that ever had bugs: adding the Smith one
took four rounds against a real Mathlib and produced five emission faults.
These rules catch three -- the missing `:=`, the orphaned `/--`, the unclosed
namespace. The other two were a module path that had moved and an absent
import, and nothing without Mathlib on disk can know either.

That is the point of it. `tests/run_lean.py` cannot be a release gate -- its
own docstring says so, and it is run by hand by whoever touches an exporter --
so nothing checked an emission between one of those runs and a release. This
does, for every registered exporter, on every suite run.

The first version searched text it had already blanked, so the docstring rule
never fired: a rule that consumes its own input, which is how a linter comes
to be trusted for something it is not doing.


## [0.11.5] — 2026-09-19

**Four asks from someone formalising toric charts, and three defects the work
uncovered.** They certified 72 cells with the in-process API, took the
certificates into Lean, and reported what stopped them.

### `toric_cone` kept the multiplicity and threw away the matrix

The generators in the lattice's own coordinates -- the matrix whose determinant
the multiplicity IS -- were computed three times for one cone: in
`multiplicity`, again per generator for primitivity, and a third time by the
verifier. All three discarded it, so a user needing it for a change of basis
rebuilt it from the rays and the basis by hand, in a separate script, and tied
the two certificates together with a manifest of their own.

It travels now, with its orientation stated (`M = R * L`, one row per
generator in the order of `order`, one column per basis vector). Optional, so
an older certificate verifies exactly as before with one check fewer, and the
schema stays at 4. `verify` RECOMPUTES it rather than reading it -- it already
had the coordinates in hand for the primitivity check.

### The fingerprint's recipe was missing the one constant that bites

`describe()` carried the algorithm, the prime, the base and the order, and not
how to reduce. "entry mod p" is unambiguous as a residue class and ambiguous as
a NUMBER, which is what two sides have to agree on: Python's `%` gives the
non-negative residue, and a language whose `%` truncates toward zero gives -1
where this wants p - 1. Lean's `Int.emod` matches; `Int.mod` does not. A user
crossing with negative entries pinned the convention themselves.

### Lean export for `integer_matrix`

*"It is not enough to emit a declaration accompanied by `True`."* It was not:
`integer_matrix` had no exporter, so it went out hollow. Now the matrices go
out as `!![...]` literals and Lean re-does the arithmetic -- `U * A * V = S`,
both inverses, the determinants, the invariant diagonal, ten theorems, all
closed by `decide`, nothing hollow. Uniqueness of the normal form is not
claimed: that is a theorem, and this is data.

It was registered only after it ELABORATED against a real Mathlib, which took
four rounds and found six things no reading would have: two module paths that
had moved, six `:=` lost to a format string, a missing determinant import that
surfaced as an unknown *constant*, a `/--` documenting nothing whose error
landed four lines away, a namespace left unclosed, and a header sentence
explaining the file in terms of `linarith` -- inherited from the farkas
exporter, which is the only one that had ever existed.

### `certo status --manifest`

A count is not a guarantee: two runs over 71 cells with one duplicate also
count 72. The manifest gives the set in a canonical order -- **by digest, not
by filename**, so two people who produced it in a different order get the same
number -- with both kinds of duplicate reported rather than collapsed, and one
aggregate fingerprint on the same Horner recipe as `matrix`, so the other side
recomputes it with no library.

Omission needs a declared set to be detectable at all, which is the honest
limit: `--expect` takes the headlines that were meant to be produced and names
what is missing. Without it the manifest says only what is present, and says
nothing it cannot know.

### `doctor` was wrong about a machine, and could not say why

A user said Lean was installed. certo said otherwise. They were right: `lake
--version` fails OUTSIDE a Lean project, because the toolchain is chosen by the
project's `lean-toolchain`, so a working installation with Mathlib built
reported an error from certo's own directory.

Worse, the reason never printed. The table showed the probe's detail only on
PASSING rows, so a probe that ran and came back "no default toolchain" looked
exactly like a binary that is not installed. Details now print on gaps, which
also surfaced the two that were already being written and never shown --
including the leftover `~erto-math` directories from an interrupted install,
which certo had diagnosed correctly and kept to itself.


## [0.11.4] — 2026-09-19

**Everything here came from running the tool on someone's real
problem.** Two capabilities nobody could find, two numbers reported
with the wrong sign, and a startup cost that was pushing people to
floating point. Nothing was discovered by looking for it.

### The optimiser inside `cases` that nobody could find

A team needed the fewest vertices to delete to make a graph `q`-colourable,
reported "certo has no command for this", and wrote an integer program. They
were literally right and practically wrong: `cases` with a counting constraint
answers it, and answers it better — SAT gives the deletion set and the
colouring, UNSAT gives a **DRAT proof** that no deletion of that size exists.
Their own summary afterwards was *"I wasn't missing a tool; I was missing the
encoding."*

Nothing was built for this release, because nothing needed building. What was
missing was any way to find it:

* **`at_most_k` appeared in no documentation at all.** Not the README, not
  `docs/`, not the Spanish mirror. It is the piece that turns `cases` from a
  decision procedure into an optimiser, and it was invisible.
* **`bisect` over a `CNFSpec` was equally invisible.** `build(t)` may return a
  `CNFSpec`, where "holds" means UNSAT — which is exactly the guarded sweep
  over `k`. Its entry in `docs/COMMANDS.md` did not mention CNF or UNSAT.

Both are now written, in both languages, with
[**the smallest set that fixes this**](docs/CASES.md) carrying the encoding,
both bounds, and the measurement that decides how to certify: `D_q <= k` needs
`n + n·q` variables where `alpha >= t` needs `n`, and on a 35-vertex instance
that was the difference between running out of budget and a 136-step DRAT proof
in 462 ms.

`examples/smallest_deletion.py` runs the recipe in the suite, because a recipe
nobody runs is a recipe that rots.

**And `lint` now names it.** A `CNFSpec` carrying an `at_most_k` counter gets a
note pointing at `bisect` — detected from the counter's own auxiliary names, so
it cannot drift from the encoder. A note rather than a warning: writing
`at_most_k` and running `cases` once is a perfectly good thing to do. This is
the same shape as the magnitude note, which exists because `order` shipped in
0.5.0 and the person who needed it did not find it.

### Do not write the loop

Two people wrote `for k in range(...)`, stopped at the first `SAT`, and both
got a wrong number — within a day of each other, one of them this tool's own
author. Both read "not SAT" as UNSAT, and `unknown_solver` is not `unsat`,
which is the one distinction the whole project exists to keep.

`bisect` already carried three states and already stopped on an inconclusive
probe. It is said out loud now, in `docs/CASES.md`, in the `bisect` reference
and in the example.

### `doctor` says how to get a SAT solver, not just that you lack one

`cadical [--]` named the fallback — "the built-in CDCL: correct, and slow" —
and stopped there. It now names where the binary comes from and the flag that
takes it.

### `opt` had the sign backwards on every minimisation

The internal system MAXIMISES: a spec written `sense="min"` is solved as
`max -c.x`, because that is the only frame where `c.x == b.y` closes. One line
undoes that on the way out, and the discrete branch replaced both numbers
afterwards without it.

```
min x  s.t.  2x >= 3,  x integer          the minimum is 2, the bound 3/2

   objective : -2
   bound     : -3/2
   solution  : {'x': '2'}        <- the solution itself was right
```

The pure-LP minimisation was worse, because the two surfaces disagreed with
each other: the CLI printed `3/2` and the archived certificate re-verified as
`-3/2`. And it **verified** — the artefact was consistent with itself in a
frame it never named, which is the same failure as a certificate that passes
and is wrong about its own claim.

Fixed in the three places a number is read: `meta["objective"]`,
`meta["bound"]`, and the detail `verify` prints. `bb`, `mixed`, `packing` and
`family` are unaffected: every one of them either solves a continuous LP or
refuses a minimisation before solving it.

Found by building a minimum-deletion ILP — the shape of every "smallest set
that fixes this" question — to look at a user's problem, not by looking for it.

### An `lp_dual` now says which way is up

The payload never named its frame. `"sense": "min", "objective": "-3/2"` for a
minimum of `3/2` is correct and unreadable, and a reader of the JSON has no
way to know. So the artefact carries both:

```json
"objective": "-3/2",              // the internal system, where c.x == b.y
"declared": {"objective": "3/2"}  // the sense that was asked for
```

`declared` is **optional**, the way `loads` is: a certificate written before it
existed verifies exactly as before, with one check fewer, and the schema stays
at 4. It is derived when the certificate is built, never passed in by an
engine, and `verify` recomputes it from the stored system — edit it and the
certificate is rejected, like every other number in there.

### An in-process API, because the startup was the tax

A user sweeping 853 graphs, 1992 clique-sums and 180 random chordals left certo
for PuLP/CBC in-process, and was right to: a CLI costs one Python startup per
question, and on Windows that is **1.2 s before certo is imported** —
`python -c pass` alone — against ~70 ms of certo's own. Two minutes of work
behind twenty minutes of starting Python.

The cost was not the time. Their fallback worked in floating point, so a ratio
came out `4499996/999999` and a retraction had to be re-signed with `Fraction`.
The exactness certo exists for was lost to a startup that has nothing to do
with exactness.

Everything was already exported except the thing that runs: the package gives
you every spec type, `Limits`, `Result`, `Certificate` and `verify`, so you
could build a question in-process and check an answer in-process, and had to
shell out to get between them.

```python
from certo import LPSpec, api

res = api.run("opt", spec)
res.meta["objective"]     # '32/3' -- exact, as a string
```

`api.run` / `api.runnable` / `api.options` are the public surface; the engine
modules stay private. `run` verifies what it produced and raises
`SelfCheckFailed` rather than return a certificate that fails its own verifier
— under 1% of an `opt`, and it is what caught the defects in 0.11.3.

`routing.RUNNERS` is untouched: it is `ask`'s table by definition, holding only
what runs with no decision. The four that need one — `range` needs to know
which variable — live in `api.DECIDED` with the decision as a keyword, and a
test holds the pair complete against the catalogue.

### `lint` warns at the degree where `prove` falls off

The same user spent 71 minutes on a degree-63 univariate schedule polynomial
and got `INCONCLUSIVE [timeout]` with no certificate. Reducing the degree by
hand — `t = s^3` plus a domination argument — let certo close it in 4.3 ms.

The threshold is measured, not chosen. On `t^k <= t` over `[0, 1]`, a statement
that is trivially true and squarely decidable:

```
t^9  <= t        29 ms   proved
t^10 <= t        12 ms   proved
t^11 <= t     20198 ms   TIMEOUT
```

A cliff between 10 and 11, five times below where the user hit it. `lint` now
warns on a univariate polynomial goal of degree ≥ 11 and names the remedy. It
warns rather than routes: one family measured, nlsat depends on more than the
degree, and a linter that is wrong about something expensive gets switched off.


## [0.11.3] — 2026-09-18

**Certificates that could not be cited, and a tree that pruned what it
could not read.** The first came from running the tool on a real paper; the
second from fixing the first. certo's own self-check is what caught the bad
certificate — loudly, on stderr, with exit 1. What it could not do was stop the
tool from producing it, and that is what changed here.

### `opt` reproduced the numbers and could not certify them

Reported from a paper: section 8.1 came out with the right constants, the dual
came back identically zero, and `certo verify` rejected its own certificate.
Three defects, one after the other.

**The exact simplex was gated behind the thing it was written to replace.**
`exact.certify` runs three passes: reconstruct CBC's rational pair; derive the
dual from the primal by complementary slackness; solve the dual outright with an
exact simplex. The third sat inside `for dx, x in primals` — the list of
ROUNDED primals that survived a feasibility check — so when no rounding of the
float solution was feasible, `primals` was empty and the exact simplex never
ran at all. That is precisely the case it exists for: a vertex whose denominator
is past the top rung of `10**6`, which is what a real instance produces and a
small example never does. The comment above the call already read "the dual does
not depend on which primal"; it is now lifted out and always runs.

**Nothing paired with the exact dual.** An exact dual bounds the optimum, but
`check_lp` wants a primal too. `exact.primal_from_dual` recovers it — the mirror
of `dual_candidates`: rows carrying weight are tight, variables priced above
their cost are zero, solve exactly. So the certificate no longer depends on a
float solution landing on a vertex.

**An absent dual was written down as zero.** `pi is None` is CBC reporting no
dual for a row; the engine turned it into `0.0`, which is indistinguishable from
an answer. The zero vector went into the certificate and `verify` rejected it —
correctly, since `b.0 = 0` bounds nothing. The absence is now kept, and the
relaxation's solve status, which was discarded, is read.

**And `opt` no longer writes a certificate its own verifier rejects.** A
floating-point certificate is allowed to be loose; that is what the tolerance
is for. It is not allowed to be one certo refuses. When the only certificate
available fails `verify`, the number comes back labelled uncertified and no file
is written. The verdict stays `SATISFIABLE` — CBC did exhibit a feasible point,
and it is the optimality claim that lives in the certificate.

### `branch_bound` read "no certificate" as "empty subtree"

Found while making the change above, and the more serious of the two. It
became reachable the moment `opt` stopped emitting certificates it could not
stand behind — which is how a fix finds the bug that was waiting for it. `bb`
closed a node as **infeasible** whenever the node's LP came back without a
certificate — which covered a node whose LP was not solved at all, not only one
that was proved empty. Those are different facts: infeasible means nothing is
in there and the Farkas ray says why; no certificate means we know nothing about
what is in there. Closing the second as the first prunes a subtree that may hold
the optimum, and the tree comes out looking complete. Only `UNSAT` now closes a
node as empty; anything else that did not certify stops the run.

Five regression tests, including the vertex with denominator `1000036000093`
that today's ladder cannot reach.


## [0.11.2] — 2026-09-18

**A certificate that verified and was wrong.** A user editing payloads found
it, and it is the failure this project exists to refuse.

### `variable_range` accepted an unbounded end with nothing behind it

Take `0 <= x <= 1`, whose range is `[0, 1]`. Change the upper end of the
certificate to `unbounded`. Until this release:

```
$ certo verify forged.json
VALID  variable_range certificate
  [ok] the upper end follows from the hypotheses  (no bound in this direction)
  x in [0, +inf)
```

The check validated multipliers **where a bound existed** and returned `ok` for
an end that had none:

```python
if end["bound"] is None:
    out[side] = {"ok": True, "why": end.get("why")}
```

So the one end carrying no evidence was the one end nothing looked at. It
shipped in 0.10.0 and it was in every release since.

`max x` over a polyhedron is unbounded exactly when the polyhedron is
**non-empty** and some direction `d` has `A d <= 0` with `d[x] > 0`: from any
feasible point you may walk along `d` forever and the objective grows without
limit. That `d` is now computed by the same exact simplex, travels in the
payload, and `verify` walks it against every row and asks inhabitation again.
Three products and a comparison — still no solver.

```
no ray          -> INVALID: claimed unbounded, and not established: no ray to check
invented ray    -> INVALID: claimed unbounded, and not established: the ray leaves the regime
genuine         -> VALID, and `(-inf, 1/3]` still comes back, with ray [-1]
```

A ray over an EMPTY regime establishes nothing, so both halves are checked: a
payload with `empty` flipped off and a ray attached does not pass either.

`unbounded` and `not established` also print differently now. Both rendered as
`+inf)`, which is part of why the forged interval looked ordinary.

**This rejects certificates.** A `variable_range` certificate issued by 0.10.x
or 0.11.0/0.11.1 with an unbounded end does not verify against 0.11.2, because
it asserts something it never carried the evidence for. That is the correct
direction — the alternative is a verifier that keeps saying VALID to a claim
nobody can check — and it is a real break for artefacts already on disk.
Re-run `certo range` to get one that carries its ray.

### Six commands understated what they deliver

A user comparing tools wrote that `opt`/`ratio`/`farkas` re-check without a
solver and `prove`/`sos` need one. They were right about the first three and
half wrong about the second pair -- `sos` re-checks by expanding a product,
with no solver anywhere -- and the reason the mistake was available is that
**the table said so too**.

`certo commands --table` read its solver-free column off a hand-written set,
and that set was wrong for six commands: `check`, `mixed`, `opt`, `prove`,
`shrink` and `sweep`. Every error ran the same way -- it UNDERSTATED what is
solver-free -- which sends a reader to archive a weaker artefact than the one
they already hold. `opt` was among them, and `lp_dual` is the most re-checked
certificate in this project.

The column now comes from `routing.TIER`, which has three values because a
boolean could never say the true thing:

| | |
|---|---|
| `yes` | arithmetic, evaluation, counting: `opt`, `farkas`, `ratio`, `sos`, `cone`, … |
| `depends` | `prove` (a `model` always, an `unsat_core` only when linear), `core`, `sweep` (on the predicate), `bisect` (on its children), **`opt --gap`** |
| `no` | `audit`, `compose`, `induct`, `synth`, `family`, `bind` |

**And it is checked against what the commands emit.** `tests/run_examples` is
the one place that runs every command for real, so the declaration meets the
emission there. On its first run it found two more: `opt --gap` produces a
`gap` certificate that is **not** solver-free -- it carries an integer optimum
proved by branch and bound -- which is why `opt` is `depends` rather than
`yes`, and `docs/CERTIFICATES.md` had `gap` listed as solver-free when it is
not.

It also found that six commands emit more than one kind, which `KIND_OF` was
declaring as one: `core` on a `MultiSpec` gives a table of cores, `cases` gives
a model when the CNF is satisfiable, `reduce --parametric` and
`synth --prove-candidate` give their own. All declared now, and all checked.

The suggestion the report made -- that each command say up front which tier it
delivers -- is the right one, and the answer to it had been shipped wrong.

### What could not be reproduced

The same report listed three other payloads as still accepted: incomplete
`branch_bound` trees, and a `mixed_design` global optimality not tied to the
right bound. Every reconstruction attempted here was caught:

| attempted | result |
|---|---|
| `branch_bound` with the root system removed | INVALID, and it warns that nothing ties a node's certificate to its subproblem |
| `branch_bound` pruned to one branch node | INVALID: `2 missing` children |
| `mixed_design` claiming `global_optimum` with a forged bound | INVALID: the achieved value does not meet it |

That does not mean the report is wrong; it means the reconstructions are not
the originals. The payloads are needed to say anything useful about them, and
a fix invented against a guessed failure is how a working check gets "fixed"
into a broken one.

`integral_point` is not a certificate kind here — the forty-seven are listed in
`docs/CERTIFICATES.md` — so whatever that fourth payload is, it did not come
from this tool under that name.

## [0.11.1] — 2026-09-18

Two documents and a CI correction. No code changed.

### A place to send a certificate that verifies and should not

`SECURITY.md`, in both languages. The absence was flagged in review and it
mattered differently the moment `pip install certo-math` made this installable
by strangers: the tool **executes spec files**, and the highest-severity bug it
can have is not a crash.

It names that bug first, because it does not fit anyone's definition of a
vulnerability and is the one worth hearing about: a payload that passes
`certo verify` while asserting something false breaks the entire claim, and it
is worse than a crash in the way that matters — a crash stops you, and this
does not. Both instances this project has had are cited, because a policy that
says "report security issues" and a policy that says "we have accepted two
exchanged branch-and-bound duals before" ask for different reports.

It also states the execution model plainly, with the three ways not to run a
stranger's spec as Python, and says what `--safe` does **not** guarantee.
Out of scope is listed too: `unknown` is an answer, and a refusal this tool
documents is the feature.

### CI: 3.13 runs the full suite, and the bare install gets a job that fits it

The 3.13 leg added in 0.11.0 installed without the `numerics` extra on the
premise that its wheels were thin. They are not — python-flint and numpy both
ship cp313 — so the leg failed dozens of tests that were right to assume what
the extras provide, and 3.13 got a red X instead of coverage.

What that leg was reaching for is a different claim: that the CLI works on an
install carrying only z3 and pulp. A `minimal` job now makes it, and claims
only what it can — the CLI starts, `doctor` names each gap and what it costs,
the solver-free commands work, and `bounds` reports the missing backend by name
rather than crashing.

The capability checks added to three MCP tests stay. They were written for the
wrong reason and are still right: a test that assumes an optional dependency
cannot run on a supported configuration.

### The backlog is at the release it is in

It went stale one release after the entry explaining that going stale cost
somebody a review. Unlike the command tables, no test can enforce this one:
what belongs on a backlog is a judgement, and a judgement cannot be recomputed.
It is the one surface here still held together by remembering, and the file now
says so.

## [0.11.0] — 2026-09-18

A reviewer worked through the repository at 0.10.0 and was right about almost
everything they could check. This is what came of it, including the two places
they were wrong — one of which was the project's fault.

### `certo-math` on PyPI, and `import certo` unchanged

The distribution is now **`certo-math`**:

```bash
pip install "certo-math[mcp,numerics]"
```

The import package and the commands stay `certo`. Renaming those would break
every spec ever written (`from certo import Spec`), every `.mcp.json`, and the
provenance recorded in every certificate already issued — for no gain a reader
can see. You type the distribution once and the import every day, which is the
split scikit-learn and Pillow make.

The name is longer because `certo` alone is crowded in search. It was **not**
taken on PyPI: the review said it was, and checking the index returned 404.

The repository moved to `github.com/jtraverso/certo-math`, and the project page
with it. GitHub redirects the old paths.

### One table, and every surface checked against it

Four surfaces describe the same commands — two READMEs, two command
references, the project page, the routing table the terminal prints — and each
has drifted at least once. The README table said twenty-eight while listing
twenty-nine with thirty-nine in the CLI. The Spanish README ran two releases
behind. **The project page still said forty-three the day after the
forty-sixth command shipped**, because the parity test covered the markdown and
not the page.

```bash
certo commands --table              # command, spec, engine, certificate
certo commands --table --markdown
certo commands --table --json
```

Derived from the parser, the routing map and the verifier registry. Four tests
compare every document against it, including `docs/index.html`, and they found
six stale counts in three files on the first run.

It is a flag rather than a command. The diagnosis that prompted it is that the
surface grows faster than it can be learned; answering that with a
forty-seventh command would have been the wrong reply.

**It also found a real gap.** `range`, `cycle` and `bind` were absent from
`RUNNERS`, so `certo ask` could not route them. `cycle` and `bind` now route;
`range` stays out because it needs `--var`, which is a decision `ask` cannot
make.

### A spec that executes nothing

`load_spec` compiles and runs the `.py` it is handed. For a person editing
their own file that is the trust an editor already has; for an agent it is the
thinnest part of the surface, because a model that writes a spec writes a
program.

```bash
certo opt spec.json          # a .json spec never executes anything
certo opt spec.py --safe     # refuses: this file would be executed
CERTO_NO_EXEC=1 certo-mcp    # the whole server, one line in .mcp.json
```

Ten spec types build from data: `LPSpec`, `PackingSpec`, `MatrixSpec`,
`LinearSystemSpec`, `ConeSpec`, `CycleSpec`, `CoverSpec`, `CNFSpec`,
`NumberSpec`, `EquitableQuotientSpec`. Anything carrying a z3 formula or a
callable is absent on purpose: there is no way to write one in JSON, and
inventing an expression language is what this project decided not to do.

**It guarantees exactly one thing: no code from the file runs.** Not that the
spec means what you think — `lint`, the scope warnings and `verify`'s
re-derivation are what work on that, and a mode that made people stop reading
their own spec would trade a small risk for a larger one. The documentation
says so where the mode is described, rather than leaving "safe" to be read as
"correct".

Numbers are exact or refused: `"7/12"` is a `Fraction`, `0.583` raises, because
a float here is a float in the certificate. An unknown key is refused rather
than ignored — a field name silently dropped is how a constraint goes missing,
and 0.10.0 shipped the fix for exactly that. A key starting with `_` is a
comment, since JSON has none.

### The verifier registry has a name

`verify()` rebuilt a forty-seven entry dispatch table on every call — per
certificate, inside the loop `status` runs over a whole directory — and nothing
outside could read it. It is now `certificate.VERIFIERS`: a new kind is
additive in one place, and the catalogue has a source for the kinds instead of
a number somebody typed.

### CI checks the rule it was not checking

`determinism` is rule three — the budget is work, not wall clock — and it was
the one cross-cutting rule CI did not run. Added, along with macOS and Python
3.13. The 3.13 leg installs **without** the numerics extra on purpose: the CLI
has to work on an install that has only z3 and pulp, and that is the
configuration nobody tests by accident.

### The backlog was two releases stale, and it cost a review

The reviewer's third priority was local toric data as a checker, measured
against the T1 cells. **That shipped in 0.9.2**, along with the Lean↔matrix
transcription point they listed as P2. They recommended building what exists,
because the document that ranks the work still said "at 0.9.1".

That is the same failure as a README table nobody recomputes, on the one
surface where being wrong redirects effort rather than confusing a reader. The
file now separates what shipped from what is open, and the rule is written into
it: an item leaves the list in the same commit that ships it.

The top item is now splitting `cli.py` and `spec.py`, and it is the first entry
ranked from a measurement of this repository rather than of a problem: adding
three commands in 0.10.0 touched six files and two locale catalogues, for each
of the three.

### Not done, and why

A REPL and a notebook were declined. The diagnosis they came with is that the
surface grows faster than it can be learned or audited; two more surfaces, one
of them an artefact that has to be kept in step, is not an answer to that — and
keeping things in step is the failure mode this release is mostly about.

A content-addressed certificate cache is on the list rather than in this
release: it is real value, and it introduces a staleness surface, which is what
`status --verify` exists to catch. Nobody has measured `compose` as slow.

### Compatibility

The schema is unchanged and frozen. No command was renamed or removed, the
import package is still `certo`, and `--safe` defaults off. Installing from a
checkout works exactly as before; `pip install certo` becomes
`pip install certo-math`.

## [0.10.0] — 2026-09-18

Six gaps a user reported after two sessions of real work, and one defect found
while checking the fifth of them. Nothing they reported was a bug: every item
was something certo did exactly as asked and could not be asked to do more.

### A typo turned a certified 1/3 into a certified 10

Found while probing the range request, and the worst kind of defect this
project can have. `LPSpec.as_leq_system` builds each row as
`coeffs.get(v, 0) for v in var_names`, so a coefficient on a name that was
never declared with `variable()` is indistinguishable from a zero once the row
exists — and the constraint meant to hold the variable back was not in the
program at all.

```
constraint on `b`  (correct):  EXACT optimum certified: 1/3
constraint on `bb` (one typo): EXACT optimum certified: 10
```

`lint` said "nothing that will bite" — its `no_variables` check only fires when
NONE were declared — and `verify` passed, because 10 really is the optimum of
the program that was built. A confidently wrong number with a certificate
attached.

Now refused at the single normalisation point every consumer goes through — the
two LP engines, the branch-and-bound node rebuild, `family` — and reported by
`lint` before the compute is spent, in both languages. The check is at
normalisation rather than at `constraint()`, so declaring after use stays
legal; a test pins that.

### `certo range`: the interval, not one point of it

`check --hypotheses-only` exhibits a MODEL. That answers whether the regime is
inhabited and nothing else, and a user who needed `a <= 1/3` got `a = 0` and
derived the rest by hand.

Both ends are exact rational LP duals, so the multipliers ARE the proof: `1/3`
times the row `3a - 1 <= 0` gives `a <= 1/3`, and duality says nothing tighter
follows. Checking one is adding fractions.

The variables are FREE — a regime is not a packing and `a` may be negative — so
the dual constraint is an equality rather than an inequality. A dual derived
under `x >= 0` would certify a bound that does not hold.

An EMPTY regime is its own answer, not an infinite interval. Over an empty
regime every direction is unbounded, and the first version read that as
`(-inf, +inf)`: the variable ranges over everything. There is no variable.
Inhabitation is asked first. A strict binding row leaves the endpoint OPEN and
says so, and a non-linear hypothesis is refused by name rather than dropped —
dropping it would widen the range, wrong in the direction that looks safe.

### `certo cycle`: a parameter that depends on itself

The most expensive shape in the report, found three times in one session and
only because the user already suspected it. Three innocent lines, none of which
mentions a cycle:

```
k     >= tower(1/delta)        the regularity lemma's bound
rho   <= K / (3 k**2)          what the crude count leaves
delta <= rho                   Chebyshev
```

Declare each dependency as a growth CLASS — `poly` with a degree, `exp`,
`tower`, optionally of the reciprocal — and certo composes them once and
compares the two ends. `delta -> k -> rho -> delta` gives
`delta <= K/(3 tower(1/delta)**2)`, whose right-hand side vanishes faster than
any power of delta, so no positive delta survives.

This subsumes the second request as well, and that is the point of doing them
together. Finding it by hand means inventing a stand-in a solver can see —
`k >= 1/delta` was the one used — which proves something strictly weaker and
leaves the tower carried in prose. Here the tower is what is declared, what is
composed, and what the certificate says.

MONOTONICITY IS TRACKED. `rho <= K/(3k**2)` bounds rho from above only because
the map decreases in `k`, and what is available is a lower bound on `k`. An
edge whose available side does not support the direction needed is REFUSED by
name: composing it anyway could declare a live regime empty, which is the one
error this must not make. `empty` is only ever set on a STRICT comparison, and
anything else comes back "not established by this route", never "there is no
cycle".

`exp` of a VANISHING argument is a constant, not growth. Claiming a tier there
would close a loop that does not close.

### `order(relations=...)`: exponents derived, not assigned

`OrderSpec` asked for the exponent of every symbol. On the reported term that
was six numbers worked out mentally from `|E| <= Lmass`, `C >= n`,
`d' >= C(n,2)` — and one wrong entry gives a clean false answer, which is
exactly where automating pays.

Every relation is LINEAR in the exponents, so the system is a linear program
solved exactly. `["E ~ n**2", "tC ~ 1", "Lmass ~ E * tC", "C ~ n",
"dp ~ C**2"]` yields `{C: 1, E: 2, Lmass: 2, dp: 2, tC: 0}` — the same six
numbers, and nobody had to be right about them.

The growth variable is pinned at one. Leaving it free made every interval
unbounded and every verdict `undecided`: true of the system as written, and not
what was meant.

It refuses rather than guesses. The Laurent core needs a number per symbol and
an interval is not one, so a symbol left one-sided is refused WITH its
interval: `Lmass in [1, +inf)` says which bound is missing, and "cannot infer"
does not.

### `certo bind`: what the certificate assumed vs what the lemma gives

A bound certified ASSUMING the fine counting estimate, and a packaged
`patCount_K4_le` that uses density `<= 1` and gives something useless. Nothing
warned; it was found three modules later, by going to read the statement.

certo reads the certificate's provenance, loads the spec it came from, finds
the hypothesis named in `discharges`, and asks whether what you say the
declaration PROVIDES entails it. The gap is reported at BIND time, which is
when you are looking at the statement.

It remains a BRIDGE and is labelled one: nothing here reads Mathlib, so that
your rendering is faithful is your claim, exactly as a `compose` bridge is.
What changes is when it bites. A spec that has moved since the certificate was
issued is reported STALE rather than read as if it had not.

### Overdetermination was already `eliminate`, and now says so

Two equations defining the same quantity — `A m = P6 t^4` and
`A^2 m = P11 t^6` — are compatible exactly where the resultant in `A` vanishes:
`m t^6 (P6^2 t^2 - m P11)`, so away from the degenerate cases the condition is
`P6^2 / P11 = m / t^2`. That is the identity the doubling argument produces,
recovered rather than assumed. No new machinery; the gap was that nothing said
this was the command for it. Documented, with `examples/overdetermined.py`.

### A message called with the wrong placeholders

`verify.range.detail` belonged to `sweep_range` and reads
`{sizes} sizes; first failure: {first}`. A new command reused the
`verify.range.*` namespace, called that key with `var=` and `interval=`, and
every certificate it produced failed its own verifier with `KeyError: 'sizes'`.
The self-check caught it at run time. Now a test catches it at test time, by
AST: every literal `t("key", ...)` call is checked against the placeholders its
message declares.

It found six more, all the other way — a message that declares no placeholder
being handed data it then drops. Two scope warnings were saying "at or above
the floor" while the floor was passed in and discarded, which is precisely the
vagueness that lets someone misread a scope later. All six now print what they
were given.

The test also has a false-positive guard, learned the hard way: a call using
`**kwargs` hides its names, and two working commands were nearly "fixed" on the
strength of one such report.

### Compatibility

The schema is unchanged and frozen. Three new certificate kinds —
`variable_range`, `dependency_cycle`, `lean_binding` — and new kinds have
always been additive. `OrderSpec.relations` is optional and defaults to None,
so every existing spec behaves exactly as before.

## [0.9.2] — 2026-09-18

Three things a user's report asked for, in the order they asked.

### The transcription point, closed

`matrix` certifies the matrix it is given. What it could not do was notice
that the matrix is not the one your proof is about — and the way that happens
is not exotic: somebody types coordinates into Python from a Lean file, and
one entry is wrong. A user put it in one line: **you can perfectly certify the
wrong matrix.**

What closes it is not a stronger certificate. It is a number both sides
compute separately from their own copy:

    h = 0;  h = (h*B + rows) mod p;  h = (h*B + cols) mod p
    for each row, in order, for each entry, in order:
        h = (h*B + (entry mod p)) mod p        p = 2^61 - 1,  B = 1000003

Horner and nothing else — **no library on either side**, which is the point: a
digest somebody has to install something to reproduce is a digest nobody
reproduces. Lean closes the comparison with `decide`; a referee closes it with
patience.

`matrix` now accepts a canonical JSON data file instead of an inline matrix,
so the spec names a *file* and never sees the coordinates. The fingerprint
travels in the certificate and `verify` recomputes it. Measured, each of these
gives a different number: one entry changed, a sign flipped, the matrix
transposed, two rows swapped, a row missing, a column of zeros added. A file
edited by hand after it was written is **refused on load** — the case that
actually happens.

It is not cryptographic and says so: it catches the keyboard, not an
adversary.

### `lint` knows about a matrix before Smith runs

Thresholds set by measuring rather than by feel:

| | Smith | Hermite |
|---|---|---|
| 32×32 | 0.04 s | 0.10 s |
| 64×64 | **2.2 s** | 2.12 s |
| 80×80 | 5.63 s | 7.37 s |

A user's real matrix is 64×64, so the threshold sits well above it: **warning
somebody about the size they work at every day is noise, and noise is how a
linter gets ignored about the rest.** Verified against three real specs —
zero findings.

It does catch: a determinant asked of a rectangle, a question that is not one
of the four, a selection out of range or with a repeated index, all-zero rows
and columns, duplicated rows ("a line pasted twice"), and a data file whose
fingerprint disagrees — all before anything is computed.

### `certo cone`: local toric data, computed instead of assumed

An audit of the crepant criterion, written against 0.9, took two formulas as
**hypotheses**:

    assume("discrepancy_formula",  discrepancy == height - 1)
    assume("multiplicity_formula", multiplicity == height)

Those are the step where a cone becomes a number, and nothing was computing
them from a cone. Now the generators go in and the numbers come out:
primitivity, the multiplicity, the height functional found by an exact solve,
and a discrepancy per ray.

Three decisions the real instance forced:

**The lattice is declared and it changes the answer, not the error message.**
One cell is multiplicity 16 read in `Z^4` and 1 read in the lattice its
generators are primitive in. Neither is wrong. The first implementation took
the determinant in ambient coordinates always and would have reported 16 with
total confidence.

**Crepant is a question about what a subdivision adds.** A generator's
discrepancy is zero *by construction* wherever a height functional exists. The
first version reported the A₁ singularity as crepant on that basis — it said
nothing and sounded like something. With no subdivision named the answer is
`None`.

**A missing quantity is recorded, not refused.** Three rays in the plane span
no full-dimensional simplicial cone, so there is no multiplicity in this
sense — but there is still a height question, and refusing the certificate
lost it.

It proves no geometry, and a test pins that: the payload contains none of the
words *smooth*, *SNC*, *variety* or *resolution*, and `verify` says every time
that multiplicity one ⇒ smooth chart and discrepancy zero ⇒ crepant
modification are theorems about varieties that nothing here establishes.

### Also

The MCP reachability test caught `cone` shipping without its tool — the same
test that caught `enum` in 0.8. `run_examples.py` now passes `PYTHONPATH` so
the suite tests the tree it lives in rather than whatever is installed.

Schema stays at 4.


## [0.9.1] — 2026-09-18

Four problems a user reported against 0.9.0, and one of them contradicted a
claim in 0.9.0's own release notes.

### `status` never opened a Lean file

0.9.0 said, of removing the Lean exporters: *"detection of hollow statements
survives — `certo status` and `hollow_count` still find a `theorem X : True`
in a file certo did not write"*. **That was false.** `status` read
certificates and never opened a `.lean`; `hollow_count` existed and nothing
called it on a user's files. A `theorem from_core : True` sat in a project
untouched while the report said everything was fine — and it compiles, carries
no `sorry`, and passes an axiom audit, so nothing else was going to catch it
either.

```
$ certo status .
no certificates under . (0 files were not certificates)
1 Lean statement(s) here state True and nothing else. Each one compiles,
carries no `sorry`, and passes an axiom audit, so every gate a formalisation
runs calls it green:
  Old.lean:3  from_core
```

It exits **1**: a directory with no certificates and a hollow theorem is the
worst case, not the empty one. `.lake` build trees are skipped, because
walking Mathlib turns a status call into a minute.

### `pip show certo` reported a version three releases old

Two causes, and the second is the one that matters.

The version was declared twice — in `pyproject.toml` and in `__init__.py` —
so a release had to edit both and they drifted. It is now declared once, in
`__init__.py`, with `pyproject.toml` reading it.

But the *mechanism* is worse: on Windows pip cannot replace a file another
process holds open, and `certo-mcp.exe` is held for as long as the MCP server
runs. `pip install -e .` from an editor with the server attached aborts
part-way, renames the old distribution to `~`-something, and leaves nothing
installed under the real name. Reproduced accidentally while fixing this —
the same reinstall failed the same way and left the package unimportable.

`certo doctor` now reports both: a leftover `~` directory with what to do
about it, and a disagreement between the installed metadata and the running
code. `certo --version` says so too, since that is where somebody looks.
`__version__` is deliberately *not* read from the metadata: a stale install
would then make the CLI report the old number confidently, which is worse than
reporting a disagreement.

### `certo --help` stayed alive indefinitely

Not certo. Measured here:

| | |
|---|---|
| bare interpreter | **1.30 s** |
| `python -S` | **0.24 s** |
| importing `certo.cli` | 0.08 s |

The rest is `site` running every `.pth` in site-packages before a single line
of certo executes, and one of them loads a certificate-store shim that reaches
for the system trust store — which on a corporate network can block.

certo cannot fix it, so `doctor` names it instead, and the check is the
symptom bounded: if a bare interpreter does not return inside the timeout,
*that* is the report. Only `.pth` files that begin with `import` are counted;
one that merely adds a path costs nothing.

### Still open

The manual transcription point between Lean data and the Python matrix. Not
touched.


## [0.9.0] — 2026-09-18

Four new commands, three defects fixed, and one deliberate removal that is
listed first because it is what a user notices first.

### REMOVED: `export --lean` now emits one thing

certo emits Lean for a **linear Farkas certificate** and for nothing else.
The exporters for unsat cores, compose proofs, classifications, symbolic
quotients and equitable quotients are gone.

**Why.** Compiling generated files against a real Mathlib for the first time
showed that the risk was never in the mathematics. The equitable-quotient
exporter — a structure with fields, three theorems and typeclass binders —
produced a wall of errors in four minutes, and *every one of them was in the
scaffolding while none was in the data*. Rewriting it as pure data got it
compiling in 12.8 seconds, and it was still removed: certo's job is the step
*before* the proof assistant, and what a formalisation needs from a session of
exploration is the numbers and the statement, which the certificate already
carries. Somebody formalising a result writes the structure their own project
wants and cannot use certo's namespace layout anyway.

**The rule, now written into `leanexport` itself:**

> emit Lean only when the output is a **small self-contained artefact whose
> content IS the certificate's data**, closed by a tactic that **decides** the
> fragment its goal lives in

A linear Farkas certificate is exactly that: the multipliers are already
verified exactly, `linarith` is complete for linear arithmetic over an ordered
field, and the file is twenty-seven lines with no `sorry`. The sizes made the
point on their own — the exporters that worked emitted 27, 39, 110 and 232
lines; the one that did not had 595.

**`NotExportable`** makes it a mechanism rather than an intention. A
*nonlinear* Farkas certificate would close with `nlinarith`, which is a
heuristic, so it is refused with the reason and a pointer at the multipliers
instead of written hopefully. The CLI declines cleanly rather than crashing.

**What this costs, stated plainly.** Two things shipped in 0.8 in response to
a user's reported defects go with it: the integer export closing with `omega`,
and the `HOLLOW` marking of statements certo could not render. The *detection*
of hollow statements survives — `certo status` and `hollow_count` still find a
`theorem X : True` in a file certo did not write, which is the case that
matters, since such a theorem compiles, carries no `sorry`, and passes an
axiom audit. Eighteen tests went with the removed code.

**`--check` is not a release gate**, and `tests/run_lean.py` is explicitly
outside the suite. Building against Mathlib costs minutes, depends on a
toolchain version, and fails in ways that say nothing about whether certo's
mathematics is right.

### `quotient`: the reduction as an equivalence

Asked for after `reduce --parametric`: *"demostrar algo más preciso que los
óptimos coinciden: una equivalencia constructiva entre los valores factibles
del LP físico y los de su cociente"*. The criticism was right. Comparing two
computed optima does not show a reduction is correct — it shows two numbers
agreed, which is also what a wrong reduction with a compensating error does.

So the claim is now the equivalence itself: the physical program and the
quotient have the **same set of attainable values**, by an explicit projection
`z_j = Σ_{C∈j} x_C` and lifting `x_C = z_j / M_j`, both preserving the
objective, with `Proj(Lift(z)) = z`. Equality of optima is a corollary and no
duality is needed to get it.

**The partition is an input, and the group is gone.** A group action produces
a partition; so does a colour refinement; so does somebody who knows what the
classes are. Separating the finite-sum core from the group theory is what a
proof assistant wants anyway, and it means a partition nobody can name a group
for is still certifiable. `reduce` becomes one route to the input rather than
the thing certified.

**Two regularities, and they are different quantities.** `H_ij` is how much of
object class `j` uses one resource of class `i`; `B_ij` is how many resources
of class `i` one object of class `j` uses. Lifting needs `H`, the quotient's
own matrix needs `B`, and the double count `N_i H_ij = M_j B_ij` ties them —
so it is a consequence of the two rather than a third hypothesis, and it is
checked anyway. Getting this wrong is not hypothetical: the first
implementation used one where the other belonged and reported 6 on a K₄ whose
value is 4. Nothing inside the reduced world catches that; the physical
program did.

**Per-row regularity, not block totals.** A block can have the right total
while individual rows inside a class see different amounts, and then projection
still works while lifting does not. That is checked row by row.

The acceptance control passes: K₄ with triangles only gives 4 physically and 4
in the quotient; drop one edge to capacity zero and the physical value is 2,
while aggregating over a class that now mixes capacities would report 10/3 —
so the partition is **refused**, naming `e01` and `e02`.

It says **nothing about integrality**. The equivalence is between the
fractional programs: on that same K₄ both give 4 while the integer packing
gives 2.

### The Lean export that was written and then removed

**This was built and then removed in the same release** — see *REMOVED*
above. It is recorded because what it cost to find out is the point: the
file below compiled in 12.8 seconds and was still the wrong thing for certo
to be writing.


`certo export --lean` on one of these certificates writes three things and
keeps them apart.

**The contract** is a structure whose fields *are* the checks — the
partitions, the non-empty fibres, the constancy of capacities and weights, and
regularity in both directions. There is deliberately no field reading "the
quotient is correct": a structure with a field asserting its own conclusion is
a definition that proves itself.

**The lemma** is `attainable_values_eq`, stated in full and left to Lean, over
a general `LinearOrderedField` rather than pinned to ℚ or ℝ — certo's data are
rationals and the equivalence holds over whatever they are read into. Three
`sorry`s, and each is a theorem about *all* equitable quotients rather than
about the instance: the lemma itself, the double count, and `proj_lift`.

**The instance** is what certo did do: class sizes, both tables, capacities
and weights, with the double-count identities among them as examples `decide`
closes — and two more confirming the classes account for the physical program,
226 rows and 3147 columns at `t = 2`. That section carries no `sorry` at all.

### Checked against a reconstructed family

The reference family was rebuilt from its description alone — six vertex
classes, three forming a clique and three hosts each complete to the core
classes it serves — with the orbit structure derived from an adjacency table
rather than transcribed. It reproduces every number it was given: 13 edge
orbits and 55 clique orbits (22 triangle types, 33 K₄ types); the boundary
strata 12/31, 13/49, 13/54, 13/55 at t = 1, 2, 3, ≥4; the optimum
`133/4·t² − 6t` for t ≥ 2 and **27** rather than `109/4` at t = 1; and 71,474
physical cliques across t = 1..4.

### `solve`: `A x = b` exactly, with a witness either way

Asked for after a user pointed out that a neighbouring tool was doing this and
certo was not. It half was: `solve_exact` had been sitting in `exact.py` since
early on, reachable from exactly one internal caller and from no command.

The certificate is the solution and the system it solves, so re-checking is one
matrix-vector product — and because `A` and `b` travel with `x`, the check is
against the system that was stated rather than the one somebody remembers
stating.

**Unsolvable is certified too**: `y` with `y·A = 0` and `y·b ≠ 0`, a row
operation the elimination already performed and which turns a negative result
into two more products. **Underdetermined returns the solution set** — a
particular solution plus a basis of the kernel — because reporting one point of
an affine subspace as the answer is how a free parameter disappears.

**Over ℤ the Smith normal form decides it**, which finishes something `matrix`
had listed in its own documentation and never exposed. The kernel there is a
basis of the *lattice*, not merely of the space it spans, which is the reason
to go through Smith rather than reduce over ℚ and clear denominators.

It establishes **neither non-negativity nor, over ℚ, integrality**, and
`verify` says so every time. The example makes that concrete rather than
sloganeering: on `K₄`, the edge vector `(2,2,2,0,0,0)` is non-negative
everywhere, its representation by triangles is unique, and it uses a weight of
−1 — with full column rank, so there is no other answer to choose instead.

One defect found while writing the tests: verification picked which argument
to require from **which evidence was in the payload** rather than from the
declared domain, so deleting the rational obstruction from a certificate let it
verify by an integer argument instead. Those are different claims and the
integer one is strictly weaker. It now branches on the domain.

### `reduce --parametric`: the same question about a family

The same question about a family rather than an instance. Asked for by the
user who put `reduce` through a real argument, and built around a case they
pointed at.

### The gap it closes

`reduce` checks the averaging argument on one program. A write-up does not
symmetrise one program — it symmetrises `S(p,q)` and writes the answer as a
formula. Everything between "I checked the instances I ran" and "the symbolic
identity the proof uses" was a step nobody was checking.

A family is now declared as orbits whose multiplicities are **polynomials** in
the parameters, and rows that exist only under stated conditions. The
**objective is not declared**: substituting one variable per orbit into `Σ z_e`
sums each orbit, so the objective *is* the multiplicities, and deriving it is
what stops the two from disagreeing.

### What measuring the real family changed

The design question going in was whether the orbit *count* varies with the
parameter. Across three write-ups it does not — it is fixed at 2, 3 and 4.
What varies is the **row set**: a triangle type that does not exist contributes
no constraint, and the program's shape changes at the boundary.

So the feature is built around row existence conditions rather than around
varying orbit structure, and the **regimes** — the distinct row sets the
conditions cut parameter space into — are derived rather than listed. A
piecewise closed form has one branch per regime, which makes the two directly
comparable: three branches over four regimes is a formula missing a case.

One thing measuring *did* change: an orbit is present exactly where its
multiplicity is **positive**, not wherever it is declared. The split family has
two edge orbits for `q ≥ 1` and one for `q = 0`, because there are no cross
edges to be an orbit of.

### Two levels, kept apart

**Symbolic**, wherever the declaration holds: which orbits, which rows, what
coefficients, which regimes, and that the multiplicities account for every
object. **Per instance**, on a finite window: that the declared group really
*has* these orbits at these sizes, and that the quotient averaging produces is
the symbolic one evaluated there.

The second does not become the first by adding points, and `verify` says so
every time. What the window buys is falsifiability — and it delivers:

| A declaration that is wrong | Window points where it fails |
|---|---|
| `3x ≥ 1` carried into `p = 2` | 7 of 35 |
| a coefficient of 3 where the row wants 2 | 30 |
| multiplicity `pq/2` instead of `pq` | 30 |
| multiplicity `p²/2` instead of `C(p,2)` | 35 |
| an orbit declared that does not exist | 35 |

The object count is checked against the instance's own variable count rather
than against the polynomial sum — comparing that sum with itself would have
been a check with no content.

### The Lean file that was written and then removed

**This was built and then removed in the same release** — see *REMOVED*
above. The `ring` proof really did close; the export went anyway.


`certo export --lean` on one of these certificates writes the multiplicity
identity as a theorem `ring` closes outright, the window points as examples
`norm_num` closes, and exactly **one** `sorry` — on the claim that the orbit
structure is uniform in the parameters. That is the step from the window to the
region, and marking it rather than stating it is the whole design.

### Also

`certo ask` routed a parametric spec to the single-instance engine, which would
have answered a weaker question than the one asked. The routing now picks the
engine from the spec type, the same way it already did for `sweep` over a
finite domain.

### Compatibility

One new spec type, `ParametricSymmetrySpec`, and one new certificate kind,
`parametric_symmetry`. `reduce` without the flag is unchanged and existing
`symmetry_reduction` certificates verify untouched. Schema stays at 4.



### `audit`: a denominator is not a free variable

One defect, reported against 0.8 within a day of it shipping, and it was two
defects in the same place.

Division is **total** in SMT. `n/0` is not an error in Z3; it is some fixed
value supplied by an internal function the solver may interpret however it
likes. So dropping a hypothesis that guards a denominator produced an instant
"counterexample" — `d = 0`, with the invented value chosen to break the goal —
and the hypothesis came back `needed` for a reason that was about the solver
rather than about the theorem.

The second half was worse than reported: those witnesses also carried Z3's
internal `div0` and `mod0`, which are not variables of the problem and which
re-checking could not parse. So on **any** spec containing a division, `audit`
emitted a certificate that did not verify at all — every row failed, including
the ones whose witnesses were mathematically fine.

Now every divisor that could vanish is collected up front, every search is
guarded by it, and the witnesses carry only arity-zero declarations of a sort
that can be written back down.

### A fourth verdict: `domain`

A hypothesis whose drop leaves a counterexample only outside the domain is not
`needed` — the claim does not become false without it — and emphatically not
`redundant`, because removing it does not give a more general theorem, it
gives a statement about a value nobody defined. It gets its own answer, naming
the obligation it was carrying:

```
[DOMAIN]     d_nonzero   holds up: d != 0
[needed]     n_zero      without it: d=-1, n=1
every search was guarded by 1 domain obligation(s): d != 0
```

**The distinction is asked, not read off the shape of the formula.** Put
`d >= 1` beside `d != 0` and the same `d != 0` comes back `redundant`, because
what remains still forces the obligation. The question is whether the dropped
hypothesis was carrying a well-definedness condition *nothing else carries*.

Verification derives the obligation list from the formulas that travelled
rather than reading it from the payload, for the same reason a branch-and-bound
node rebuilds its own linear program: a certificate declaring fewer divisors
than its formulas contain is one whose searches ran unguarded.

### Compatibility

`counts` gains a `domain` key and the payload gains an optional `obligations`
list. Certificates written by 0.8 declare three counts and no obligations, and
they keep verifying — the tally is compared on the keys the payload declares,
and a separate check refuses any row whose verdict the tally does not declare,
so deleting a key to hide a row does not work. Schema stays at 4.

## [0.8.0] — 2026-09-17

Three commands, and all three close a step that was being taken on trust. Two
of them were named by every report this project has received; the third is the
arithmetic both of the remaining requests are built on.

### `certo reduce`: "by symmetry", as a check rather than a sentence

Five shipped examples begin with a symmetrised program, and the step that gets
them there is always some version of *"averaging over the automorphism group,
an optimal solution may be assumed constant on each orbit"*. Everything
downstream of that sentence was certified — the reduced program's optimum, its
dual, its branches. The sentence itself was not, and if the group is wrong the
reduced program is a **different program** and every number after it is about
something else.

The argument has exactly three hypotheses and, given a generating set, all
three are finite checks: the action permutes the variables, the constraint set
is invariant, the objective is invariant. A generator that fails one is
**refused by name** — a wrong group does not give a weaker reduction, it gives
a wrong one. Where the group comes from is not this command's problem; nauty
computes it, a paper states it, certo checks it.

K7 triangle cover under S7: 35 variables to one orbit, 21 rows to one, optimum
7 both ways. A smaller group is still sound and just less useful — the cyclic
shift alone gives 5 orbits and 3 rows, same optimum.

The quotient is **rebuilt** during verification rather than believed, for the
same reason a branch-and-bound node derives its own linear program.

### `certo audit`: does each hypothesis earn its place?

`core` says which hypotheses an unsat core needed, which catches a theorem
stated with slack. It cannot catch the opposite mistake, and the opposite
mistake is the expensive one: a theorem stated **too strongly**, formalised,
and only then found to be about a smaller class than the paper claims. A month
goes into that.

One satisfiability query per hypothesis: drop it, and go looking for a
counterexample to what remains. Three verdicts — `needed`, `redundant`,
`unknown` — and the third is **never folded into the other two**, because a
report that quietly counted an exhausted budget as `needed` would say the
theorem is tight when nobody checked.

Every `needed` carries the assignment that breaks it, so re-checking is
evaluation and not search. On `examples/amgm.py` two hypotheses came back
redundant and only one of them was the planted red herring.

It does **not** claim the hypothesis set is minimal, and `verify` says so every
time. Hypotheses are dropped one at a time, and a pair can be jointly redundant
with neither redundant alone. Claiming otherwise would be the exact
overstatement this command exists to catch.

### `certo matrix`: exact integer linear algebra, checked by multiplying

rank, determinant, Hermite and Smith normal form over ℤ. A determinant from
floating point is a number to be trusted and a determinant from exact
elimination is a number to be **rerun**; neither is a certificate. So the
elimination's own transforms travel, together with their inverses:

    U · A = H          U · U_inv = I          U · A · V = S

and every claim becomes integer matrix multiplication. `U · U_inv = I` proves U
unimodular, so A and H span the same row lattice; H's pivots give the rank,
its diagonal gives the determinant, and Smith's checked divisibility chain
gives the invariant factors — so the torsion of ℤⁿ / A ℤᵐ is a finite checkable
fact rather than a line nobody verifies.

**The sign is the one interesting part.** `U · U_inv = I` pins |det(U)| and
says nothing about which sign, and that sign *is* the sign of det(A).
Recomputing it over ℤ would cost what the elimination costs — but det(U) was
already known to be +1 or −1, and those two are distinct modulo any odd prime.
One determinant mod a word-sized prime settles it. Not probably: exactly,
because there were only ever two candidates.

`rows` and `cols` select a submatrix first, so a **minor** is the same question
with no separate machinery. Entries must be integers: `2.5` is refused rather
than rounded, because a matrix quietly rounded is a different matrix.

### Three defects the work found

**`verify.matrix.detail` never existed.** `t()` returns the key when a message
is missing, so `core_matrix` certificates have been printing the literal string
`verify.matrix.detail` as their detail line since the command shipped. It only
became visible when `certo matrix` wanted the same name. Three tests now pin
the general case: every key the code asks for exists, the languages carry the
same keys with the same placeholders, and no message is called with arguments
it does not declare.

**`enum` was missing from `certo commands`.** The catalogue is how somebody who
does not know the names finds one; a command absent from it ships invisible.

**The README command table said twenty-eight, listed twenty-nine, and the CLI
had thirty-nine.** A reader looking for `audit` would have concluded it did not
exist. Both are now checked by tests, because a number nobody recomputes is a
number that is wrong.

### Compatibility

Three new certificate kinds — `symmetry_reduction`, `hypothesis_audit`,
`integer_matrix` — and one new spec type, `MatrixSpec`. Schema stays at 4 and
no existing payload changed shape; certificates written by 0.7 verify
unchanged. The `verify.matrix.*` message keys that belong to `certo matrix`
are named `verify.lattice.*`; `core_matrix` keeps the ones it already used.


## [0.7.0] — 2026-09-17

Read against three separate write-ups of one argument rather than against a
tool. Each symmetrises a fractional cover over edge orbits, states the value as
a minimum of named closed forms, and closes with *"duality completes the
proof"*. What duality completes it **with** is a finite object none of them
writes down, and certo could not express any of them.

Four things came out of chasing that, and three of them are holes that were
already shipped.

### `parametric`: the cover shape, and a dual that may be a polynomial

The command was built from the instance that arrived first — a packing, `max`,
`<=` rows — and refused a `min` problem or a `>=` row by design. **Every cover
in the corpus is the other shape.** So `sense="min"` with `>=` rows is the
second shape, certifying a bound from **below** out of a feasible packing, one
sign apart from the first.

A cover's dual is itself a packing, and a packing of a growing object grows
with it — `C(d,2)` triangles, not `1/3`. So a dual entry may be a polynomial,
and `y >= 0` becomes the same shift test as every other row. `dual_poly` carries
it exactly; `dual` keeps the readable form and is **checked against it**,
because a field nobody checks can say anything. Both are optional and written
only when they say something, so a packing certificate is byte-for-byte what it
was.

The branch conditions of a piecewise closed form turn out to **be** the dual's
feasibility conditions. Not a coincidence worth documenting — it is what a
piecewise-linear value function looks like from underneath, and it is why each
branch is its own certificate rather than a wider ray.

### `parametric`: a branch that is not a coordinate box

The shift test proves non-negativity on a ray, so what a certificate covers is
a **box**. A branch cut out by `q d + d r = d(d-1) + r(r-1)` is not one, and the
limitation was invisible: a spec that cannot be written as a box does not fail,
it never gets written.

Side conditions are **declared** now. `region=[("name", g)]` means `g(p) >= 0`
on the instances meant — exactly the standing the parameter floors already have
— and nothing here proves it. `verify` carries a warning of its own for them,
separate from the scope line, because a polynomial side condition reads like
something proved.

What certo finds is the **multipliers**, because that search is a linear
program. They are polynomials rather than numbers, and pairwise products of the
declared conditions are derived rather than assumed.

A four-orbit trichotomy that two boxes covered 68% of now takes five
certificates — three boxes, two scoped by a curve — and covers **1170 of 1170**
measured parameter points, every bound exact against an exact rational simplex.

### `certo peak`: the best integer choice, for a whole family at once

A value function optimised over something that has to be a whole number. A
write-up completes the square, observes the objective is an integer at integer
argument, concludes the maximum is the **floor** of the continuous peak, and
attains it at the nearest integer. Every step right, none of them a finite
object: the floor of a parametric expression is not a polynomial.

Moving the origin to the claimed maximiser makes it polynomial. An integer step
`t` changes the objective by `A t^2 + q'(x*) t`, which for `A < 0` is
non-positive for every non-zero integer `t` **exactly when**

    A <= q'(x*) <= -A

Two polynomial inequalities, checked by the same shift. No floor and no residue
appears in the certificate. The bound is **attained** because `x*` is an integer
— which is why a maximiser with non-integer coefficients is refused rather than
assumed integral, that being the step the written version takes on trust.
Residue classes are separate specs, the way branches are.

### Branch and bound: each node tied to its own subproblem

**The hole that mattered most.** A node closed by storing a whole nested
certificate, which `verify` checked *on its own terms*. But a dual for a node's
relaxation is a valid dual for **some** linear program, and nothing in it says
which node. So a tree with two node certificates **exchanged** verified — an
expensive subtree closed by a cheap one's certificate, reading exactly like a
complete proof. That breaks the strongest thing certo says.

Each node's problem is **derived** now, from a root system carried once and the
node's own fixings, by the same function the search calls — so producer and
verifier cannot hold two readings of what the node's LP is.

The two halves the backlog asked for came out of it for free: node data fell
from ~33,654 bytes to 880 on a 98-row instance and runs ~150-176 bytes per node
on branching trees, and `solver_free` is **computed** rather than hardcoded
false and comes back true.

Certificates written before the root system existed still verify, by the nested
path, with a warning naming exactly what they do not establish.

### A dedup you can check: `labelling=`

`canonicalize` hands over a **form** and asks to be believed, so *"these forty
are the same object"* was the spec's claim. `labelling` hands over the
**permutation**: certo applies it, the result is the canonical form, and the
permutation travels so anyone can re-apply it.

No cap, because nothing is searched. The instance that motivated it — a
vertex-transitive object certo's own canonical form refuses outright, where
`15!` is 1,307,674,368,000 and quotienting by the whole automorphism group still
leaves 10,897,286,400 cosets — deduplicates 40 labelled copies to 1 orbit with
40 witnesses, all re-applied on verification.

What it still does **not** show, that two different representatives are
different objects, is a warning rather than an implication. Declaring both
`canonicalize` and `labelling` is refused.

### Two more holes, found by the work above

* **A `SetFamily` id was ambiguous past ten points.** `key` juxtaposed point
  numbers, which is unambiguous only while a point is one digit: on fifteen
  points `{1,2,13}` and `{12,13}` both read as `1213`, so two **different**
  families shared an id and `from_key` returned a third. The id is the dedup key
  and what lands in a certificate. Ids separate their points above ten now and
  are byte-identical at or below it.
* **The exact simplex could return a `y` violating its own constraints.** Rows
  one-per-monomial are dependent by construction, so phase 1 ends with an
  artificial basic at level zero; the transition renamed it to variable index 0,
  which is a real variable, stating a false tableau. The result was a wrong
  answer or a spurious "unbounded", silently. No soundness hole where it was
  used — every caller re-checks what comes back — but it was losing answers.

### Adversarial coverage

`branch_bound` was **missing from the suite entirely**, which is how its hole
survived; it is in it now, with `integer_peak` and both new `parametric` shapes.
The suite also mutated a nested certificate's schema number rather than its
payload, so a field holding a whole sub-certificate looked unchecked when it was
checked thoroughly.

Three payload fields were written during this work and then **removed** rather
than excused, because the suite said mutating them flipped no check:
`dual_rows`, and `integer_peak`'s leading coefficient, slope and two step
inequalities. All are one expansion from what remains.

### Discharged against real obligations

Five examples, every output copied from a real run: `parametric_cover.py`,
`parametric_orbits.py`, `farkas_named_square.py`, `peak_residues.py`,
`orbits_witnessed.py`. The third needed **no new code** — `farkas --nonlinear`
searches a fixed square set and a margin estimate completing the square as
`(2s-q)^2` is outside it; a square is a tautology, so handing one over adds a
row and not an assumption.

Schema still **frozen at 4**. Every new field is optional.


### Adversarial verification, and the three holes it found

Two certificates shipped in 0.6.0 that `verify` rejects, and 339 tests could
not have caught either: every test feeds verification something the producer
built, so a contract misread in BOTH places passes.

`tests/test_adversarial.py` does the opposite. It takes a valid certificate of
every kind, mutates one payload field at a time, and asserts the mutation is
caught. The interesting failure is not a crash — it is a mutation that flips
**no check**, because a field nothing looks at is a field the certificate does
not really carry.

It found three:

* **A Pratt primality tree was never tied to the number it claimed.** A valid
  certificate for 2³¹ − 1, relabelled as 2³¹, verified — and 2³¹ is even. The
  tree was never wrong; nothing checked it was about the stated `n`.
* **`lp_dual` accepted a primal one entry short.** `zip` truncates in silence,
  so every check ran over the prefix and none noticed the missing variable.
  Shapes are checked first now.
* **An `unsat_core` with Farkas multipliers never read its own `core_smt2`.**
  From 0.6.1's own work: with multipliers present the SMT-LIB2 core was
  carried and unchecked, so a certificate could pair a bogus core with a valid
  multiplier set — and `compose` reads that core for its entailment check.
  The rows are now re-parsed from the SMT2 and matched.

Fields that legitimately carry no claim are excused **by name with a reason**,
not by a rule, so excusing one is a decision somebody made. Two categories:
descriptive (titles, counts, data the checked content is derived from) and
weakening — an exact cover really is an at-least cover, and a mutation that
makes a *smaller* true claim is not a forgery.

Two of those exclusions are worth reading on their own: `sos` records a
denominator its verifier never looks at, and a sweep whose predicate cannot be
re-run says so loudly and then checks none of its outcomes. The first is inert
and should probably not be in a checkable payload; the second is the honesty
layer working.

### `certo repro`: the bundle

Spec, certificates, versions, hashes and the ledger in one directory a referee
can check with nothing installed but certo. Two rules make it worth having:

**Nothing invalid goes in.** Every certificate is verified on the way and one
that fails is left out and named. A bundle containing a certificate that does
not check is worse than no bundle — it looks like evidence.

**Nothing untied goes in quietly.** A certificate names its spec by hash; when
the file still matches it is copied in, and when it has moved on the manifest
says so rather than shipping a different file in silence.

On a real directory: 132 certificates, 101 of them re-checking without a
solver, 57 specs copied, 6 named as untied and 5 left out with their reasons.
The bundle re-verified end to end.

### `verify --spec` and `certo --version`

    certo verify cert.json --spec spec.py

refuses unless that file is the one the certificate was made from, by hash —
the failure being verifying an old certificate correctly while believing it
describes the file on your screen. And `certo --version` reported a missing
subcommand; it now prints version, commit where available, and the newest
certificate schema this build writes.


### `cover --optimize`: a cover, and how far it is from the minimum

A cover certificate is an upper bound, and a user read one as an optimum —
reporting a construction of 780 parts where the obvious one uses about 41, and
calling the difference a property of the graph rather than a fact about their
construction. Nothing in the certificate was wrong; the missing half lived in
an LP they had to rebuild by hand.

```
  and how close that is to the minimum:
    your cover      21 parts   (an UPPER bound, certified above)
    relaxation      7   (a LOWER bound, exact rational dual -- fractional)
    integer optimum 7   (PROVED by branch and bound)
  your cover uses 21; the minimum is 7.
```

`CoverSpec.to_lp(integral=...)` is the canonical conversion, with **equality**
rows for an exact cover — the thing a hand-written relaxation gets wrong.
`candidates` is required and refused rather than guessed: minimal relative to
what is a modelling fact, and the set of all cliques is almost never what
anyone meant.

### An exact simplex, for when rounding a float dual cannot work

Building the above surfaced the limit of the 0.6.0 fix. On a degenerate
optimum, deriving the dual from complementary slackness means choosing which
tight rows carry weight — and on a realistic exact cover that is 49 tight rows
against 7 active variables, about **10⁸ candidate bases**. Right for a handful,
hopeless past it.

Past that, certo now solves the dual outright with a two-phase simplex in
exact rationals: no floats, Bland's rule throughout, which cannot cycle.
Termination matters more than speed in a fallback that only runs when the
cheap route has already failed.

The instance that motivated this came back `exact: False` before and is
certified now, with all six exact checks passing and no tolerances. Nothing
the simplex produces is trusted for being produced there — it goes through the
same `check_lp` as a rounded guess.


### `certo commands`, and aliases for the words people actually type

`certo order` shipped in 0.5.0 with its own README section, its own example,
and two table rows. A user spent a session writing it by hand in Python three
times, then asked for it as *the one function I would want in 0.7*. They had
searched for "asymptotic" and "decays"; the command is called `order`.

That is a discovery failure, and a worse problem than a missing feature: the
work was done and did not reach anyone. Four things, none of them another
table:

* **`certo asymptotics` and `certo decays`** run `order`. An alias costs one
  tuple entry and removes the whole failure mode.
* **The help line leads with the question**: "does this term DECAY in n, or is
  it Theta(1)?" rather than "the exponent of n in a term".
* **`certo commands`** (also `certo what`) prints the question-to-command
  table in the terminal, in your language. It existed only in the README, and
  the README is not where somebody is when they are stuck.
* **`lint` names the command** when a claim divides by a PRODUCT of symbols —
  the shape of a magnitude question, which `prove` cannot answer because a
  Theta(1) term is satisfiable forever and never improves.

The lint trigger is deliberately narrow: two or more distinct symbols at
negative exponent, because one is far too common to mean anything. It fires on
the exact expression that cost that user the session, and zero times across
the 39 shipped examples.


## [0.6.1] — 2026-09-17

**Schema unchanged: `SCHEMA_VERSION` stays 4.** Two optional payload fields on
`branch_bound`, and fixes.

Everything here comes from one field report, written after using 0.6.0 on a
real formalisation. Two defects it found, the fix for the class they belong
to, and three things it asked for.


### Fixed: two defects, found by running `verify` on our own output

**A `mixed_design` certificate was rejected by its own verifier whenever the
model had a `>=` or `==` constraint.** Reported as "all variables discrete, so
the residual LP is empty", and the empty residual turned out to be incidental:
the trigger is the constraint SENSE, and it bit mixed models with continuous
variables just as hard.

`LPSpec.as_leq_system` renames a `>=` row to `name_geq` and negates it, and
splits an `==` into `name_le` and `name_ge`. The equivalence check looked up
the ORIGINAL name in a table keyed by the normalised ones, missed, and called
a perfectly good certificate invalid. That mapping now lives in one place,
`certificate.normalised_rows`, and both consumers use it by name.

**A `>=` load reported a shadow price of zero.** Same root cause, different
consumer: the load reporter looked up `quota_A` while the row was
`quota_A_geq`. It now sums the normalised rows with their signs, so the number
is `d(optimum)/d(bound)` — for a binding `>=` quota that is negative, because
raising the floor costs you, and the message says which direction it means.
The rows it came from travel in the payload.

### Added: `--self-check`, which would have caught both

After producing a certificate, run the real verifier on it. **Solver-free
certificates are checked by default** — the check is arithmetic and costs
nothing — and anything needing a solver is opt-in via `--self-check`.

A failure is not a warning: the exit code says invalid, and the message says
plainly that this is a bug in certo rather than in the user's spec. Both
defects above reproduce as an immediate, loud failure under it.

This is the class of bug a test suite does not catch on its own, and it is
worth naming: every test fed verification a certificate the producer had
built, so producer and verifier agreed because both were wrong in the same
place.

### Also: a solver's stop reason, said in words

z3 says `canceled` when a timeout or an rlimit fires, and the report is right
that this reads as if the user had cancelled something. Known reasons are now
named as what they are, with the lever to raise:

```
inconclusive (timeout): the work or time limit was reached -- raise --rlimit
or --timeout-ms, or simplify the statement. A common one: divide out a power
that appears on both sides.
```

That last hint is from the same report: a `prove` on an inequality with a
symbolic `n^6` timed out at 10 s, and dividing out the common power settled it
in 12 ms.

### Also: the `ParametricSpec` docstring showed terms it does not accept

It wrote `objective={"x": one, "y": p - 5}`, which reads as z3 — and a
`z3.RealVal(3)` raises a `TypeError` naming no argument. Coefficients are
`Poly` over the parameter ring, or z3 terms in the parameter symbols, and the
docstring now builds them that way and says why a bare rational cannot work:
it has no ring to live in, and guessing one would be guessing which parameters
the problem has.

### Added: branch and bound accepts a minimisation

It refused with "negate the objective yourself". The transformation is exact
and mechanical, and making the user do it leaves their certificate describing
a formulation nobody posed — which is the one thing a certificate must not do.

The tree still searches `max -c.x`, because that is what was actually done,
and the payload records **both**: `sense` is what was searched,
`original_sense` and `original_optimum` are what was asked. The screen shows
the minimum in the user's own sign.

### Added: `--wall-timeout-ms`, and a stopped search that says what it knows

`--timeout-ms` bounds each solver call, not the search, and a nine-minute run
under a four-minute flag is a fair thing to be annoyed about. `--wall-timeout-ms`
is a budget for the whole branch and bound.

On expiry — by clock or by nodes — the result now carries the **best design,
the best bound, the gap and the node count**, and no certificate of
optimality. A search that runs out always knew all four; returning
INCONCLUSIVE with none of them made an instance a hole rather than a partial
result.


## [0.6.0] — 2026-09-17

**Schema unchanged: `SCHEMA_VERSION` stays 4.** Three new certificate kinds
and one optional payload field, which are the two shapes the freeze permits.
A 0.5 certificate verifies here and one from here verifies there, minus the
kinds and the field it will not know to look at.

Three new commands, all of them built against a real instance rather than in
the abstract, and one negative result kept because it corrects the backlog.

### `certo parametric`: the finite-to-infinite jump

The thing this project kept saying it could not do, and the sentence that
carries the most unearned weight in mathematical writing: *"and similarly for
larger n"*.

For a linear program whose data are POLYNOMIALS in a parameter, weak duality
is available symbolically: any `y >= 0` with `A(p)ᵀy >= c(p)` gives
`opt(p) <= b(p)·y` for every `p` at once. So the certificate is `y`, the
polynomial data, and per column the residual `A^T y - c` after substituting
`p = p0 + u` — whose coefficients are all non-negative, which is the whole
proof, because `u` and its powers are.

```
$ certo parametric examples/parametric_bound.py
PROVED  [unsat]
  for all p >= 10, the optimum is at most 1/6*p^2 + 1/6*p - 2/3
  and that is every value with p >= 10 -- not a sample of them
```

Not a loose bound either: solving that LP outright gives 53/3, 64/3, 118/3 and
463/3 at p = 10, 11, 15 and 30, and the polynomial gives exactly those. **One
dual, read off one solved instance, gives the exact optimum for every p above
the floor.**

certo does not search for `y`. `opt` on a single instance hands you one and so
would any other solver; what this checks is that it works for the whole
family, and that check is arithmetic. Same split as `farkas`, one level up.

The shift test is **sufficient and not necessary** — `p^2 - 3p + 3` is
positive everywhere and fails it at `p0 = 0`. A failure therefore means "not
established by this route", never "false", and **no certificate is emitted**,
because a route that did not work is not a bound.

Built against a real instance rather than in the abstract. A symmetrised LP
solved exactly for `p = 5..12` with a hand-written rational simplex turned out
to have duals that are piecewise constant with thresholds — one vertex at
p = 6, another across 7..9, a third from 10 — which is exactly the shape this
certifies. Reproducing that slice symbolically and certifying it was how the
command got its interface.

### `certo eliminate`: remove a variable, keep the condition

`ideal` says what follows from a system. This is the other question people ask
while setting one up — *get rid of `t` and tell me what has to be true of `s`*
— and the answer is the **resultant**, a polynomial in the remaining variables
that vanishes exactly when the two share a root in the eliminated one.

```
$ certo eliminate examples/eliminate_parameter.py
SATISFIABLE  [sat]
  eliminated t. A common root exists only where this vanishes: -4*s^3 + 1
```

What travels is not the number but the **Bezout identity** `Res = A*f + B*g`.
Computing a resultant is a determinant over a polynomial ring; checking one is
expanding two products and subtracting. That gap is the whole reason it is a
certificate rather than "the algebra system agreed", and `verify` does the
expansion in exact rationals with no solver.

The determinant is Bareiss — fraction-free, where every division is a
polynomial division whose **remainder is asserted to be zero** rather than
assumed. No rational functions ever appear, so nothing has to be cleared at
the end.

Three things it is careful about:

* A resultant that is a **non-zero constant** refutes a common root outright,
  for any values of anything, over any field. Conclusive, for one determinant.
* `Res = 0` is **necessary** always and **sufficient** only over an
  algebraically closed field with a non-vanishing leading coefficient.
  `verify` repeats that every time, and says so specifically when both leading
  coefficients can vanish — that locus is exactly where sufficiency is lost.
* **Exactly two polynomials.** Iterating pairwise over a larger system
  introduces extraneous factors nothing here could certify away; that is what
  `ideal` is for.

`certo lint` knows the spec: the wrong number of equations, a variable that is
not there, and a degree of zero in the eliminated variable are all caught by
comparing integers, before any determinant is computed.

### `certo cover`: is this really a clique partition, and how large?

Somebody hands you a clique partition and says it has 47 parts. Two things
have to be true and neither is visible by looking: every part really is a
clique, and every edge is covered EXACTLY once — not zero times, which makes
it not a cover, and not twice, which makes the count a lie. Checking both is
counting: no solver, no search, no trust in whatever produced it.

```
$ certo verify out/clique_partition.json
VALID  exact_cover certificate (checked by counting, no solver)
  [ok] every element of the universe is covered  (0 missed: -)
  [ok] and covered exactly once  (0 covered more than once: -)
  [ok] every part really is a clique of the graph  (0 parts are not)
```

The general object is an exact cover — a universe and parts, each element in
exactly one — and a clique partition is that with the edge set as the universe.
So the machinery is written once and the graph case adds the check a cover
cannot make: that a part's edges really are ALL the edges among its vertices.

Three failures, reported as three different things. A part that is not a
clique is a statement about the graph, so the run stops **inconclusive** with
the offending pairs named and writes no certificate. An edge covered twice or
zero times is **REFUTED**, named, and in the first case told that `exact=False`
would make the same data valid — an at-least cover is a weaker and reasonable
claim, recorded as a different one rather than left for a reader to assume.

**It is an upper bound.** That the size is minimum is a different statement,
and the exact rational dual from `opt` on the same universe is a lower bound
for it; where the two meet the number is proved, which is the pairing
`opt --gap` already makes for packings. Finding a minimum cover is NP-hard and
deliberately not what this does.

Built from a real audit that sends a graph plus a partition, and a graph plus
dual weights, to an external service for checking. The difference in model is
the point: a certificate carries its own check, so the same audit does not
need the service to still be running in six months.

### One thing that was tried and does not work

The backlog said the fix for `SetFamily.canonical()` refusing on symmetric
families was "individualisation-refinement, the way nauty does it". It was
implemented and verified correct — 400 random families agreed exactly with the
exhaustive reference, 120 families relabelled twelve ways each gave one form —
and then measured:

| | individualisation-refinement | exhaustive |
|---|---|---|
| K7 as a family | 157 ms | 89 ms |
| K8 as a family | 1809 ms | 2041 ms |
| 1-factorisation of K6 | still refuses | still refuses |

Refinement splits a cell only when its points differ by an isomorphism
invariant, and a vertex-transitive object has none — so on exactly the
families that hit the cap, it degenerates to the brute force it was meant to
replace. The real content of nauty is automorphism pruning; refinement is the
cheap part around it.

Reverted rather than shipped. The backlog now says that instead, along with
the measurement that the cap bites far earlier than it claimed: a
1-factorisation of K6 is fifteen points and five blocks and hits it.

### Local loads: named regions a packing has to respect

A packing certificate proved an optimum and could not say the thing an
argument usually needs next: *and the design holds the bounds I put on each
region, by this much, and that one cost me this.*

`PackingSpec(loads=[("within_A", {...}, "<=", 2)])` declares them, and they
become rows like any other — so the dual prices them for free:

```
2 declared loads, and what the design does to them:
  within_A         2 <= 2   BINDING
                   costs 1 per unit of bound -- relaxing it buys that much
  within_B         3 <= 5   slack 2
```

That second column is the point: a binding region with a shadow price is doing
work, one with slack is along for the ride, and knowing which is which is what
tells you where to spend effort tightening an argument.

A capacity is part of the ENCODING; a load is part of the ARGUMENT. They are
declared separately for that reason, and reported apart.

The certificate carries each load's coefficients, bound, achieved value and
slack, as an **optional payload field** — which the frozen schema allows.
`verify` recomputes the achieved value from the primal rather than believing
the declared one, so a certificate that understates what a region used fails.

Senses `<=`, `>=` and `==`; the last is exact preservation. A weight on an
item that is not in the packing, or a load name colliding with a resource, is
refused rather than accepted quietly — the first makes a row silently weaker
than intended and the second makes two prices indistinguishable in the dual.

Taken from a real model whose constraints read `within-A load <= N_A`
alongside a parity condition and a divisibility one.

## [0.5.2] — 2026-09-17

**Schema unchanged: `SCHEMA_VERSION` stays 4.** The two features here add
optional payload fields; nothing moves.

Both remaining P1 items from a user's report, and the thing writing the front
page exposed.

### An unsat core over linear arithmetic no longer needs a solver

A user's objection, quoted exactly: *`unsat_core` certificates depend on
trusting Z3 again; useful, but not solver-free like a rational Farkas
certificate.* Correct, and the machinery was already here.

After a core is found — in `prove`, in `check`, and in
`check --hypotheses-only` — the Farkas search runs on exactly those rows. When
it finds multipliers they travel in the payload as **optional fields**, which
the frozen schema allows, and `solver_free` becomes true: verification expands
`Σ λᵢ · rowᵢ` and reads off the contradiction in `Fraction`, with nothing to
trust.

Floating point in the search does not compromise that. The LP **finds** the
multipliers; `is_contradiction` accepts or rejects them in exact arithmetic,
independently. A bad guess is rejected rather than believed — the same
round-and-verify-exactly discipline as `opt` and `sos`. The core stays in the
payload, because `compose` reads it for the entailment check.

**And the Lean export stops saying `sorry`.** These were reported as two
separate gaps and they have one fix: a core exported with `sorry` precisely
because it says which hypotheses suffice and not why, and with the multipliers
it knows why. A vacuous regime now becomes a compiling Lean proof that it is
empty. CI compiles both paths against Mathlib v4.28.0 on every push.

Outside linear arithmetic nothing changes: no multipliers, `sorry`, and the
file says why.

### Exact LP certification stopped depending on CBC's dual

A user certified 56 LPs exactly and **3 needed the rational primal and dual
injected by hand**, all on symmetric solutions. On a degenerate vertex several
duals are optimal, CBC returns an arbitrary one, and rounding that particular
one need not be dual-feasible at all.

Given an exact primal, complementary slackness determines the dual: `yᵢ = 0`
on every slack row, `Σᵢ Aᵢⱼ yᵢ = cⱼ` for every active `xⱼ`. Solved in
`Fraction` by Gaussian elimination, with no floats anywhere. Where it
underdetermines the dual — more tight rows than active variables, which is
what symmetry produces — the leftover freedom IS the set of optimal duals, and
each choice is offered in turn.

A derived dual is not trusted for being derived: it is a candidate, like a
rounded one, and earns the certificate by passing the identical exact
`check_lp`. Reconstruction still runs first, so every LP that certified before
certifies the same way, with the same denominator and digest.

**One thing the backlog claimed and measurement refuted.** It said the coupled
denominator ladder was a second cause — that a primal wanting thirds and a
dual wanting halves had no rung that worked. `limit_denominator` is monotone
in accuracy, so a rung high enough for the harder of the two is high enough
for both, and pass 1 already climbs to it. Checked on three such pairs before
writing the fix; all were exact at one shared rung. The independent-ladder
pass was dropped rather than shipped, and a test pins the reason so nobody
adds it back.

### A refutation now shows what refuted it

The values were in the certificate and nowhere on screen, so refuting a claim
meant opening a JSON file to find out *what* refuted it. The counterexample is
the answer; the word "REFUTED" is not.

```
$ certo prove examples/refute_density.py
REFUTED  [sat]
  the counterexample:
    dens = 7/8
    kappa = 4
```

`check` and `check --hypotheses-only` do the same — the latter now literally
exhibits the parameter set that inhabits a regime, which is what it was for.

### The README leads with what happens, not with what it is

It opened on "a laboratory for supporting mathematical proofs". True, and it
tells you nothing about what running the thing does, which is what someone
deciding whether to try it needs and what a model being asked to use it needs
more.

It now opens on three real sessions, each runnable from `examples/`, and every
block of output is copied from an actual run. Two were wrong when checked
against one — including a claim that a `branch_bound` certificate verifies
*without* a solver. It does not, and the front page of a project about not
overclaiming is a bad place to overclaim.

Then **Start here**, a router by who the reader is, and **Which command
answers which question** — keyed on the question in the reader's own words
rather than on the command name.

## [0.5.1] — 2026-09-16

**Schema unchanged: `SCHEMA_VERSION` stays 4.** A new flag, a new Lean
exporter, and fixes. Nothing here moves a payload field.


### The last two items of a user report

**`check --hypotheses-only`.** The natural way to ask "are my hypotheses
satisfiable at all?" is `s.claim(z3.BoolVal(False))`, and it is the one
phrasing that cannot answer: `check` decides `hypotheses AND claim`, so a
claim of `False` reports UNSATISFIABLE whatever the hypotheses are. A user
asked exactly that, on a system with models, and was told "no model exists".
They found out only by going to `core`.

The flag asks it head on. Satisfiable returns a **model** — solver-free, the
whole parameter set exhibited rather than argued. Unsatisfiable returns the
**minimal clash** rather than the hypothesis set. And a constant claim is now
named wherever it appears, in `check` and in `lint`, because a flag only helps
someone who already knows it exists.

**`export --lean` for `unsat_core`.** It used to refuse the kind the most-used
command produces. For a core over linear arithmetic it now emits real Lean:
binders, hypotheses, the goal stated positively, and `sorry` — not a tactic
call, because a core says which hypotheses suffice and not why. A vacuous core
becomes `h₁ → … → False`, which is the emptiness of the regime stated in Lean.
Outside linear arithmetic it carries the SMT-LIB2 verbatim and says so.

The sort is read off the formulas rather than assumed: an integer regime
emitted over the reals elaborates fine and says something weaker.

### Fixed

- **`export --lean --check` had never compiled anything.** It passed the file
  path as given while running `lake` with its cwd inside the Lean project, so
  lake looked for `.github/lean/.github/lean/…` and reported "no such file or
  directory" — which surfaced as `compiled: FAILED`. Now absolute.
- **The lean CI job had never once passed**, for a different reason:
  `lean-action` refuses without a `lake-manifest.json` and there is no input
  that generates one. The manifest is now committed, pinning Mathlib and its
  eight transitive dependencies to exact revisions.
- **A confinement test asserted Windows path semantics on every platform.**
  `..\..\secret.json` escapes a directory on Windows and is a legal filename
  on POSIX; the tool was right on both and the test was not.
- **The "no Lean exporter for this kind" message listed a hand-kept set** that
  went stale the moment a new exporter landed. It is generated from the
  registry now.


## [0.5.0] — 2026-09-16

**The certificate schema is unchanged: `SCHEMA_VERSION` stays 4.** Everything
in this release is of the two shapes the freeze permits — an optional field a
reader may ignore, and commands that emit no certificate at all. A certificate
produced by 0.4.0 verifies here, and one produced here verifies there, minus
the optional field it will not know to look at.

### The one that matters: a fractional "integral point" verified as valid

A user reading output rather than code found it. `_verify_lp_dual` checked the
declared integral point for non-negativity, for `Ax <= b`, and for matching
its declared objective — and never that the values were **integers**. On
`max x + y` subject to `x + y <= 3`, a certificate claiming `x = 3/2,
y = 3/2` as the integral point passed all eight checks, because 3/2 is
feasible and does hit the declared value of 3.

`mixed_design` has checked this correctly since it shipped. `lp_dual` did not,
and `lp_dual` is what `opt` produces.

Now checked per **declared kind**, using the `kinds` the payload already
carried: every variable declared integer holds an integer, every binary holds
0 or 1, and a mixed problem's continuous weights stay fractional on purpose.
Both cases are pinned by a test.

No honest certificate is affected — the producer has always rounded, so the
points it wrote were integral. What changes is that the verification no longer
takes that on trust, which is the only thing that makes a certificate worth
anything.

Worth saying how it surfaced: 213 tests did not catch it, because every one of
them fed verification a certificate the producer had built correctly. **The
checker has to stand on its own**, and the only way to find out whether it
does is to hand it something wrong.


### Two commands that make no claim of their own

**`certo lint`** checks a spec before the compute is spent on it. Every other
command answers a question; this one asks whether the question is well posed.

The finding that pays for the whole thing is **contradictory hypotheses, found
first**. `prove` already reports vacuity — after reporting `PROVED`, which is
the moment somebody decides the run went well. Asking beforehand costs one
solver call on a strictly easier problem than the proof, and the clash it
names is minimal, so the next question is already answered.

Three more in the same spirit:

* an **inductive step that starts after the base cases end**. `induct` refuses
  this too, after discharging every base case, which is where the hours go.
  Here it is a comparison of two integers.
* a **predicate returning `bool`**, which means the sweep will be
  `reproducible` and not `certified` — a difference people who wrote the
  predicate themselves have read wrong.
* **`integer=True` makes every variable integer.** A user read it as "there
  are integers in here" and got a design worth nothing, every weight rounded
  to zero.

It counts a domain without building it (`items=lambda: iter(range(10**7))` is
peeked at, never materialised) and reads a graph family's size from a table,
so linting an 11-vertex sweep answers in the time it takes to read the file.
Loading a spec executes it; beyond that, lint calls the predicate at most once
and never runs the solver on the goal.

**`certo status`** reads a directory of certificates and says where the work
stands, in four sections ordered by how much they matter:

* **RESULTS** — the certificates nothing else there builds on. A lemma's
  certificate is not a result; the proof standing on it is.
* **STILL OWED** — every bridge and every unclaimed optimality, including ones
  reached three levels down. Bridges are legitimate and often unavoidable;
  losing count of them is not, and they are easy to lose precisely because
  everything around them verifies.
* **HOLLOW** — valid, and saying less than it looks like: a vacuous proof with
  its clash named, a sweep whose predicate nothing certified, a value reached
  rather than a maximum proved.
* **STALE** — the spec moved under the certificate. Not wrong; it verifies on
  its own. It just no longer describes the file next to it.

Neither emits a certificate, deliberately. They make no claims; they read the
claims other commands made. A report that certified itself would be the one
artefact here that nobody had checked.

### The question a solver cannot ask

A user found four bugs in one step they were doing by hand: take a symbolic
constraint, substitute asymptotic magnitudes (`d ≍ n²`, `C ≍ n`, `|W| ≍ n²`),
and ask whether a term decays in `n`. One of them,

```
5|κ| W C² / (u³ d² p¹⁰)
```

was **Θ(1)**, and it was invisible to Lean *and* to `certo prove`, for the same
reason: **it is not an infeasibility.** It is a feasibility that does not
improve with `n`, so a solver asked "is this satisfiable" says yes forever,
correctly, while the bound it sits in never gets better.

**`certo order`** asks that question. Substitute, collect into powers of the
parameter with exact rational coefficients, read off the leading exponent:
negative decays, positive grows, zero is the case that hurt.

What makes it worth a certificate rather than a calculation is that the
substitution is **written down** instead of done in someone's head, and that
the collection is exact — two terms landing on the same exponent whose
coefficients cancel really do cancel, and with `Fraction` that is decided
rather than estimated. Verification needs neither a solver nor the spec: the
Laurent polynomial travels.

Two limits it states rather than hides: it certifies the **exponent**, never
the constant in front of it (`≍` hides a factor, and `verify` repeats that
every time); and it refuses to divide by a **sum**, whose order depends on
which term dominates.

### Changed

- **Vacuity now names the minimal clash.** It used to say "run `check` on the
  hypotheses alone to find which pair clashes" — but the MUS machinery was
  already there, so it reports the clashing subset directly instead of making
  the user do the work twice. The set travels in the certificate as an
  optional field, which the frozen schema allows.
- **`verify` reads either shape.** `--cert FILE` writes the certificate;
  `--json` writes the RUN, which contains one. Both are right and a reader who
  guesses wrong loses an afternoon, so anything expecting a certificate now
  accepts either. They are told apart by the root key: `kind` versus
  `command`.
- **An INVALID report no longer ends on a line that reads like an
  endorsement.** The trailing detail describes what the certificate *claims*,
  and after a failure that has to be marked as such.
- **Vacuity detection is now a headline in the README**, third section in,
  rather than something to trip over. It is the check a proof assistant cannot
  do for you: `#print axioms` certifies "I did not cheat" and says nothing
  about "this is not hollow".

### Notes

- 285 tests, 32 examples. The example runner now exercises `status` over everything the other examples just produced, which is the only place it can be tried against a directory nobody built to suit it.

## [0.4.0] — 2026-09-16

**The certificate schema is frozen from here.** An existing payload's fields
do not move: no renames, no removals, no changes of meaning. Adding a new
certificate kind stays allowed and always will — that is additive and breaks
nothing — and so does adding an optional field a reader may ignore. Anything
else needs a schema bump and a migration note.

What that buys: a certificate produced for a paper today still verifies
against a later certo, which is the only way "re-verifiable" survives contact
with time. `SCHEMA_VERSION` is 4.

The release also closes the last of P1, which means the two sweep payloads are
finally symmetric — `--by-orbit` for graph sweeps needed three fields in
`sweep` that `domain_sweep` already had, and adding them after the freeze
would have cost a bump for a feature that was already designed.

### The headline: an optimum, proved

`mixed --prove-optimal` proves the MILP optimum by branch and bound, with
**every leaf carrying a certificate** and the tree checked to cover the
integer domain. A leaf closes for one of three reasons, each checkable by
arithmetic:

* its LP bound cannot beat the incumbent — an exact dual;
* it is infeasible — a **Farkas ray**, `y ≥ 0` with `A^T y ≥ 0` and `b·y < 0`,
  which checks in three dot products;
* every variable is fixed, so the residual LP *is* that design's answer.

And then the part that is easy to omit and fatal to: **the tree must cover the
integer domain**, checked node by node rather than assumed. A tree with a
missing child reads exactly like a complete one.

On the research instance this was built against, `ν = 7` went from "a design
that exists" to the proved integral optimum in 73 nodes — 19 closed by bound,
18 by Farkas rays — which pins the integrality gap at exactly `1/2` with both
sides certified.

### Added

- **`certo mixed --prove-optimal`** and the `branch_bound` certificate.
- **`farkas_ray`** — LP infeasibility with a certificate. `opt` used to report
  an infeasible LP and leave nothing behind; now there is a ray, and checking
  it needs no solver and no trust in the one that said "infeasible".
- **`PackingSpec.lists(family)`** — the `(list, pair)` packing, which is the
  shape 51 of 131 scripts in one research corpus share. Three lines instead of
  fifteen, and the constraint that goes missing by hand does not.
- **`opt --gap`** and the `gap` certificate — `μ* − ν` as **one exact
  rational**, with both sides certified and verification checking they are
  about the same packing. Two numbers from two runs are two numbers.
- **`sweep --by-orbit` for graph sweeps.** On a family quotiented by
  isomorphism it infers nothing, because the enumerator already did that — and
  it says so rather than silently doing the same work. It is for a symmetry
  *finer* than isomorphism.
- **`examples/WALKTHROUGH.md`** — one problem from not knowing the answer to
  holding an artefact a referee can check. Every other example shows one
  command; this shows one problem, and it is the only thing that explains what
  the tool is for.

### Changed

- A discrete packing item is bounded above by its tightest resource. With
  capacities of 1 that makes it binary, which it always was — and it is what
  gives branch and bound a finite tree to exhibit.
- `certo mixed` accepts a `PackingSpec` directly.
- `SCHEMA_VERSION` 3 → 4.

### Fixed

- `--by-orbit` that infers nothing is no longer reported as a failed check.
  Every orbit a singleton means the run *was* a full sweep and the invariance
  assumption was never used, which is a different thing from something being
  wrong.


### Added

- **`certo mixed`** — a discrete skeleton found by search, with the continuous
  part certified exactly. From a user's report on a MILP that chooses a
  structure and a compatible fractional packing at the same time, which
  `LPSpec(integer=True)` could not express: that flag makes **every** variable
  integer, a different problem rather than a restriction of this one.

  Variables now carry a kind — `lp.variable("y", kind="binary")` next to
  `lp.variable("q")` — and `mixed` runs the flow the user had been running by
  hand: search with CBC (heuristic, uncertified), freeze the discrete part,
  solve the residual LP with an exact rational dual, and compare against a
  `--target`.

  Three numbers come back and they are deliberately not merged: what the
  design **achieves** (exact, a genuine lower bound, because the construction
  exists), the **conditional** optimum given that skeleton, and the
  **relaxation bound** over all skeletons. That third one is not in the
  obvious design and costs one extra LP — and when the first meets it, global
  MILP optimality is certified for free.

  What is checked: the assignment is integral and in range, the full point
  satisfies every original constraint exactly, and **the residual LP really is
  the original problem with that assignment substituted** — the same gap
  `compose` closes between a lemma and the statement it is used for. CBC's
  answer is a guess until checked: it returns `0.9999997` for a binary as
  often as not, so the rounding is verified in exact arithmetic and a design
  that does not survive is refused rather than reported.

  What is not claimed, and says so: that the skeleton is the best one.

- `LPSpec.variable(kind=...)`, `spec.discrete`, `spec.continuous`,
  `spec.frozen(assignment)` and `spec.relaxed()`.

- **The three MILP levels, named.** A second round of the same user's feedback
  asked for exactly this taxonomy, in these words: `feasible` (a mixed point
  satisfies everything), `conditional_optimum` (and the residual LP is optimal
  given that skeleton), `global_optimum` (and it meets the relaxation bound).
  The information was already there; naming it is what a reader needs, and
  "declare exactly what was proved" is the whole discipline.
- **`mixed --freeze`** — take the discrete assignment from **your** solver
  rather than CBC. A real MILP may be solved by HiGHS, Gurobi, something
  bespoke or a person, and requiring certo's own solver to reproduce it would
  put certo's limits in front of a construction that already exists. The
  frozen assignment is rounded and checked exactly like any other, so where it
  came from changes nothing about what is certified — but the certificate
  records that certo never saw the search, and `verify` says so.
- **`opt --target`** — certify `objective >= T` rather than only reporting the
  optimum. For an existence proof the question is usually whether a bound is
  reached. Falling short is a warning on a valid certificate, not invalidity.
- **`PackingSpec(integer={"K3"})`** — integrality per item kind, so structural
  items can be whole while the rest stays fractional.
- Certificates record **each variable's kind** by name, so a reader of the
  certificate alone can tell a design from a relaxation.

### Fixed

- **`ideal` and `farkas` rejected `S**4`.** With a REAL base, z3 coerces the
  exponent to a rational literal, so `is_int_value` said no and an ordinary
  quartic was refused as a "non-constant exponent". The exponent's sort was
  never the question — whether it is a literal natural number is. Reported by
  a user who worked around it as `S*S*S*S`.
- **`opt` rounded every variable on a mixed problem**, turning fractional
  weights of 1/6 into zero and reporting a "design" worth nothing. On a mixed
  problem it now certifies the relaxation bound and points at `mixed`, which
  is where the achievable value comes from.
- **`opt` treated "has a discrete part" as "is entirely integer".** The
  relaxation was built from the spec's kinds, so for a mixed problem it
  rebuilt the integer problem and the dual meant nothing. A relaxation is
  continuous by definition and is now built that way.
- **`opt` on an ILP reported the relaxation as the objective.** `meta["objective"]`
  carried the LP relaxation's value, so an integer optimum of 7 came back as
  `15/2`. The detail text was half-honest about it; every programmatic reader —
  `--json`, the CLI display, the MCP response — was not. Found by rebuilding a
  real research instance as a `PackingSpec`.

  The fix goes further than the original intent: an ILP now certifies **both
  sides**. CBC's integer answer is rounded and **checked exactly** against the
  constraints, giving a feasible integral point as the achievable value, while
  the exact dual bounds the optimum. When they coincide the integer optimum is
  certified exactly; when they do not, the gap is reported rather than hidden,
  and `verify` warns that the number is a bound.

### Added

- **CI.** Tests on Linux and Windows across Python 3.11 and 3.12; every
  example run and its certificate verified; and the Lean exports compiled
  against Mathlib. Everything had only ever run on one Windows machine, and
  the three most useful bugs of the previous round were all specific to it.
- `tests/run_examples.py` — runs each example as the README shows it and
  verifies what comes out, including the two certificates `compose_proof.py`
  needs as input. An example listed nowhere is reported rather than silently
  skipped.

### Decided

- **PyPI:** not yet; revisit at a stable version.
- **Certificate schema:** frozen from 0.4, once that version closes.
- **Lean:** deeper Lean export is not the focus. certo establishes the
  mathematics; generating and compiling Lean is another tool's job.
- **`cadical`/`kissat`:** closed rather than blocked — no administrator rights
  on the target machine, and the built-in CDCL is the answer.

## [0.3.0] — 2026-09-16

The release where certo stopped being Z3 with a nicer interface.

Three engines that are not a solver, each answering a question an SMT solver
either grinds on or cannot phrase, and each producing a certificate that is
checked by arithmetic alone.

### `ideal` — polynomial systems, decided

Gröbner cofactors: `1 = Σ hᵢgᵢ` refutes a polynomial system outright,
`f = Σ hᵢgᵢ` certifies that `f` follows from it. Finding them is a Gröbner
basis computation with the transformation tracked through Buchberger; checking
them is expanding a product and comparing coefficients in exact rationals —
no solver, no algebra system. A library that says "yes, it's in the ideal"
leaves you with its word; this leaves you with the polynomials.

Two things worth knowing. **It decides**: membership is decidable, so a
negative answer is `REFUTED`, not `unknown_solver` — rare in this tool. And
**the field is ℂ**: `1 ∈ I` refutes over the complex numbers and hence over
everything smaller, while a proper ideal implies nothing about a real
solution. `verify` says so every time.

### `sos` — a numeric search, an exact certificate

This project's own notes argued twice that sums of squares were not worth
having, because an SDP is solved in floating point and an inexact certificate
is not citable. The objection was aimed at the wrong half: it would rule out
`opt` too, and `opt` answers it. Solve numerically, reconstruct rationals,
re-verify exactly.

`p = zᵀGz` is a linear condition on `G`; a numeric `G` is found by alternating
projections onto that affine subspace and the PSD cone (no SDP solver needed,
which matters, because there is not one here), then rounded, **projected back
onto the subspace exactly in `Fraction`**, and decomposed by an exact LDLᵀ.
Every pivot non-negative means the decomposition *is* the sum of squares. The
floats were the search and never reach the certificate.

Incomplete on purpose: from degree 4 in 3 variables there are non-negative
polynomials that are not sums of squares, so nothing found is
`unknown_solver`, never "it goes negative". Motzkin's polynomial is in the
tests for exactly that reason.

### `number` — primality you can cite

`n.is_prime()` is true, fast and uncitable. A Pratt certificate is the same
fact with the evidence: a witness generating `(ℤ/n)*`, plus a certificate for
each prime factor of `n−1`, recursively down to 2. Checking the tree is a
handful of `pow(a, e, n)` calls — 53 of them for 2³¹−1.

Three details that separate a certificate from a test: the factor list of
`n−1` must be complete (missing one would let a composite through, so that is
checked before the witness is looked at); Carmichael numbers like 561 pass the
Fermat condition and are caught by the order condition; and the witness is
found by trying small bases in order rather than randomly, so the same `n`
gives the same certificate and the same digest on every machine.

### Added

- **`certo induct`** — finite base cases plus an inductive step, with the join
  checked: the base cases are exactly `k0..base_upto` with no gap, and the
  step starts no later than the base ends. A base covering 3..8 with a step
  valid only from k ≥ 10 proves nothing about 9 and reads identically in
  prose. Z3 has no induction schema: the principle is applied by the tool, the
  certificate's structure is the application, and `verify` says so every time.
- **Native combinatorial types** (`SetFamily`) — hypergraphs, block designs,
  codes and mask systems are one shape. The type supplies `key()`,
  `canonical()` and `reductions()`, so a `DomainSpec` over one can leave
  `key`, `canonicalize` and `reduce` all at `"auto"`. The canonical form is
  exact under relabelling the ground set, and **raises** above a cap rather
  than falling back to a cheaper invariant that could merge two orbits.
- `SweepSpec(canonicalize=...)` — symmetries on graph sweeps, for a symmetry
  finer than isomorphism.
- `canonicalize="auto"` asks the item for its own canonical form, so any class
  with a `canonical()` method joins.

- **`sweep --by-orbit`** — evaluate one item per orbit instead of every item.
  Sound only if the predicate is invariant under the declared symmetry, which
  nothing can prove: the assumption is named in the certificate and
  **spot-checked** against real non-representatives, and a predicate that is
  not invariant stops the run naming the item and its representative.
  Inferred verdicts are marked in lower case in the verdict vector, and
  replay reproduces the inference rather than re-evaluating.
- **`sweep --witnesses`** — the structural story in one artefact: N labelled
  counterexamples → K orbits → a minimal witness for each. Verification
  checks the witnesses minimise the sweep's own representatives, which a
  directory of separate certificates cannot say.
- **Deep Lean export.** `certo export --lean` now reads the certificate's
  kind: a Farkas certificate becomes a runnable `linarith` example with the
  hypothesis list already narrowed and the `sq_nonneg` hints it actually
  used; a `compose` proof becomes a skeleton with `sorry` on exactly the
  bridges and nowhere else; a sweep becomes a `List` Lean can `decide` over,
  with completeness stated as the enumerator's claim rather than smuggled in.
  Plus `--manifest` (hashes tying the file to the run) and `--check`, which
  runs the toolchain and says so when there is not one.

### Fixed

- `subprocess` output was decoded with the Windows default codepage, so any
  Lean or tool output containing UTF-8 crashed the run.

### Notes

- 210 tests.
- New certificate kinds: `ideal`, `sos`, `number`, `induction`,
  `orbit_witnesses`. All five verify without a solver except `induction`.
- The three Lean exporters were checked by compiling them against Mathlib
  v4.28.0. `nlinarith` alone could not close the nonlinear example — the
  `sq_nonneg` hint from the certificate is what makes it compile, which is
  the clearest demonstration of what the certificate is worth.

## [0.2.0] — 2026-09-16

The release where a passing sweep stopped looking stronger than it was.

Almost everything here comes from one external user's report after using
`certo` on a real problem. It found a false lemma for them on first use, and
then it found something in `certo` worth more than the feature list: a result
that read as a certification and was not one.

### Never let a passing sweep look certified

A sweep over 11,480 elements that ended PASS printed `FINITE CASE VERIFIED`
and verified with no warning, while its certificate established **nothing** about
the boolean predicate. The refuted case did warn; the passing case did not —
and that is where it does most damage, because there is no counterexample to
go and look at. The counter meant to cover this, `predicate_uncertified`,
counted *stored counterexamples*, so it read `0` on every passing sweep.

A sweep now reports which of three levels it reached:

| Level | What holds |
|---|---|
| `certified` | every evaluation carries its own certificate |
| `reproducible` | a verdict vector is stored; re-running the predicate gives the same answers, which is **not** the same as establishing them |
| `recorded` | only the domain and its hash |

The banner, the counters and the warnings all say it, on PASS and REFUTED
alike. The level is **recomputed at verification time** rather than stored,
because `reproducible` depends on the spec still being there and a stored
label would quietly become a lie.

The two caveats are now separate, because they are different claims: *not the
theorem* is about generality, *not certified* is about trust.

### Replay verification

The certificate carries one character per evaluation plus a digest. `verify`
re-runs the predicate and compares, naming the first item that disagrees:

```
[XX] re-running the predicate gives the same verdicts
     (item a=1,b=1 (index 0) now answers differently)
```

This is the only check that catches a predicate edited under a stable name:
the domain hash cannot — the domain did not move — and there are no per-item
certificates to fall back on. Verification now costs a full re-run, which is
the honest price of the claim, and the header says **"by re-running the spec"**
rather than "without a solver", since replaying runs the spec's own Python.

### Symmetries

`DomainSpec(canonicalize=...)` declares when two items are the same object
relabelled. A refuted sweep then reports labelled count, orbit count and a
representative per orbit — of the **counterexamples**, which is the question:

```
REFUTED: 10 counterexamples out of 64 examined -- 10 labelled, 3 up to symmetry
  (1,2,3)   x6      (1,1,4)   x3      (2,2,2)   x1
```

That two items sharing a canonical form really are in one orbit is the spec's
claim. What `verify` checks is that the decomposition adds up: each
counterexample in exactly one orbit, no shared representatives, sizes
consistent.

### Added

- **`certo compose`** — assemble lemmas and their certificates into one proof,
  checking the **link**: what a lemma's certificate actually closes must
  entail the statement used downstream. If it does not, nothing is emitted.
  Lemmas supplied as a stored certificate are **bridges** — verified on their
  own, declared in prose, and reported by name on every verification.
- **`certo bounds`** — rigorous numerics via Arb (`python-flint`) or
  `mpmath.iv`. Enclosures come out as exact rationals, so the claim half of
  verification is fraction arithmetic. Precision is the work budget and runs
  out as `resource_exhausted`, never as a refutation. Python floats are
  refused: `0.1` is not one tenth.
- **`certo farkas`** — the `linarith` equivalent, with the certificate
  attached: non-negative rational multipliers that close the system, verified
  by adding fractions. `--nonlinear` is `nlinarith`. Emits the Lean tactic
  line with the hypothesis list already narrowed.
- **`certo doctor`** — what this install can and cannot do, each gap with
  **what happens without it**. `--register-mcp` merges into `.mcp.json`
  instead of replacing it, refuses invalid JSON, and checks the server
  actually starts.
- **Vacuity detection** in `prove`, `core`, `farkas` and `compose`. The
  verdict stays PROVED — it really is a proof — but it is said, and the flag
  travels in the certificate so `verify` repeats it months later.
- **Standard reducers** for `shrink`: `reduce="auto" | sets | sequences |
  decrement | graphs | masks`. `auto` refuses on a type it does not recognise
  rather than inventing a reduction.
- `BACKLOG.md`, one place for what is planned, blocked and refused.

### Fixed

- **`load_spec` read stale `__pycache__` bytecode** for a spec edited within
  the same second to the same byte length, so a replay could silently compare
  against the old code. It now compiles the bytes it hashed — which is also
  the right guarantee for a tool whose certificates carry a spec hash.
- **A spec could not import a file next to it.** `load_spec` now puts the
  spec's directory on `sys.path`, the way Python does for a script.
- **The MCP `verify` tool dropped `warnings` entirely** — the bridge, vacuity
  and predicate-level warnings never reached the model. An `ok: true` with
  those removed is the overclaim the tool exists to prevent.
- **Certificates produced over MCP carried no provenance**, so they could not
  be replayed or located by `ledger verify`.
- Verifying a `shrink` certificate with no recorded spec path died with
  `permission denied: '.'` — `Path("")` is the current directory.
- The whole `DSL_GUIDE` and the `synth` tool description were still in
  Spanish, though English is the default and the source of truth.

### Changed

- **Certificate payload:** the item id field is `id`, not `g6`. A `DomainSpec`
  used to label triples of sets "graph6". Readers still accept `g6`, so
  certificates issued by 0.1.0 still verify.
- `sweep` and `domain_sweep` payloads gain `evaluations`, `certified`,
  `outcomes`, `outcomes_sha256`, and (with a symmetry) `orbits` and
  `labelled`.
- `VerifyReport` gains `method`, because "not solver-free" and "a solver was
  used" are different statements.
- The redundant `verify.sweep.missing` warning is gone: the level warning that
  replaced it says strictly more, and two messages about one gap make readers
  skim both.

### Notes

- 149 tests, no test framework required.
- New optional extra: `pip install 'certo[numerics]'` for `bounds`.
- The default branch is now `main`.

## [0.1.0] — 2026-09-15

First public release. Twelve commands over CLI and MCP, every result carrying
a certificate that verifies without trusting the solver that produced it.
Engines: Z3, exact-rational LP over CBC, a self-contained CDCL with a
DRUP/DRAT checker, graph enumeration via nauty or a built-in engine, and
CEGIS. English by default with Spanish as an overlay.
