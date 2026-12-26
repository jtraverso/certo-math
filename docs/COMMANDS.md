# The sixty-three commands

Grouped by the question they answer, in the same order and the same words as
`certo commands` prints in your terminal. If the two ever disagree, the
terminal is right — it is generated from the routing table.

Every entry has the same five fields, always in this order:

| Field | Means |
|---|---|
| **Question** | what you are actually asking. Read this, not the name |
| **Spec** | the type your `spec()` function must return — see [SPECS.md](SPECS.md) |
| **Answers** | what comes back on the conclusive path |
| **Certificate** | the kind written to disk, and whether re-checking it needs a solver |
| **Not established** | what a reader must *not* conclude from it. The tool repeats these in `verify`; they are not disclaimers, they are the boundary of the claim |

Jump: [Is it true?](#is-it-true) · [Is my setup sane?](#is-my-setup-sane) ·
[How big, how small, how many?](#how-big-how-small-how-many) ·
[Every case?](#does-it-hold-for-every-case) ·
[Algebra and numbers](#algebra-numbers-and-structures) ·
[Build and assemble](#build-it-assemble-it-keep-it) ·
[Entry points](#entry-points-and-bookkeeping)

---

## Is it true?

### `certo prove`

**Question** — Is this claim true under these hypotheses?
**Spec** — `Spec`
**Answers** — a proof, or a **counterexample with concrete values**
**Certificate** — `unsat_core`, solver-free whenever the core is linear
arithmetic; or `model`, always solver-free
**Not established** — that the hypotheses are satisfiable. A proof from
contradictory hypotheses is valid and says nothing, so vacuity is checked on
every success and reported by name.

A refutation is the useful half more often than people expect, because it
comes with values. A user's density constraint was claimed to force `G`
almost complete; `prove` refuted it in 15 ms with `dens = 27/32` feasible —
nowhere near "almost complete", and that number says which way to fix the
statement.

```
$ certo prove examples/refute_density.py
REFUTED  [sat]
  the counterexample:
    dens = 7/8
    kappa = 4
  certificate: model (no solver needed, id 1a76b821f2cafa42)
```

**`--drat`: a Boolean core without a solver.** When the core is Boolean --
incidences, `And`/`Or`/`Implies`, `If`, `AtMost`/`AtLeast`, and counts
`Sum(If(b, 1, 0)) <= k` anywhere in a formula -- `prove --drat` encodes it
with certo's own deterministic encoding (a sequential counter per count),
refutes it with the internal CDCL, and returns a `propositional_refutation`:
the core, each name with its formula, and a DRUP proof. `verify` encodes the
core again and checks the proof by unit propagation -- no solver in the trusted
base (`examples/hall_drat.py`). A core that is not Boolean keeps its
`unsat_core` certificate and the run says why (`drat_refused`).

**The best constant.** When a refuted claim bounds one variable by a
constant and the hypotheses are linear, `prove` runs `range` itself and says
the constant the hypotheses DO give -- `l <= 7/2` where `l <= 3` was claimed --
with its `variable_range` certificate in `best_constant`.

**Why it did not settle.** A `timeout` or `unknown` now reads the question:
its theory (linear or not, integer, real, both), floors and remainders,
divisions by variables, the degree, and WHICH hypotheses bring each -- and
says the first thing to try instead of "raise the limits": nonlinear integer
arithmetic with floors has no decision procedure, so split the linear
consequences of the floors from the polynomial step. In `meta["hardness"]`.

### `certo core`

**Question** — Which of my hypotheses does it actually need?
**Spec** — `Spec`, or `MultiSpec` for several goals at once
**Answers** — the minimal unsatisfiable subset, and which hypotheses were
redundant
**Certificate** — `mus` / `unsat_core`, solver-free when the core is linear
**Not established** — that the hypothesis set is minimal *jointly*. A pair can
be redundant together with neither redundant alone.

```
$ certo core examples/amgm.py
PROVED -- symbolic and universal under the hypotheses  [unsat]
  hypotheses needed: a_pos, b_pos, c_pos | redundant: noise
```

On a `MultiSpec` the answer is a table, and the table is the point: a
hypothesis irrelevant to one goal and necessary for another is invisible when
the goals are looked at one at a time.

```
$ certo core examples/core_matrix.py
  hypothesis  identity  positivi  ordering
  r_ge_3            no       yes        no
  d_ge_1            no        no        no
  d_le_r            no        no       yes
  never used by any goal: d_ge_1
```

`verify` also checks that **the table says exactly what the cores say**.

### `certo farkas`

**Question** — Is this inequality true, with the multipliers shown? Or: are
these hypotheses -- this linear program -- contradictory?
**Spec** — `Spec`, or an `LPSpec` / `PackingSpec`
**Answers** — the non-negative rational multipliers that combine the
hypotheses with the negated goal until everything cancels, plus the
`linarith` / `nlinarith` call to paste
**Certificate** — `farkas`, **solver-free**: checking it is adding fractions
**Not established** — anything, when it finds nothing. `farkas` is incomplete
on purpose in both modes, so "no certificate" means *this search did not close
it*, never *false* -- unless it also finds a point, below.

```
$ certo farkas examples/farkas_linear.py
PROVED  [unsat]
  multipliers:
    x_ge_1                 1
    y_ge_1                 1
    __goal__               1
  Lean: linarith [x_ge_1, y_ge_1]
```

A hypothesis with multiplier 0 is absent from the list, so the certificate
says which hypotheses the proof actually uses — `core` for free, and exactly
what keeps a Lean interface small.

`--nonlinear` is `nlinarith`, faithfully: multiply pairs of hypotheses, throw
in some squares, treat each monomial as a fresh variable, run the linear
search on that. The rows it derived are flagged in the certificate, because a
reader should know which rows were not hypotheses.

> **`prove` to know. `farkas` to certify.** Z3's `nlsat` is complete for real
> arithmetic; this is not, and it hands you the reason instead.

**Infeasibility, asked directly.** A claim of `False` (or no claim), or an
`LPSpec` -- read as its bounds and constraints, each a hypothesis named after
itself -- asks whether the hypotheses contradict each other. PROVED carries
the multipliers, is not called vacuous (that is the question), and goes to
Lean as `example ... : False := by linarith only [...]`. When no combination
exists and a point satisfies the hypotheses (and the negated claim), the
answer is REFUTED with that point, a `model` certificate, where it used to be
`unknown_solver`. An integer program is read over the reals: a contradiction
there is one for its integer points too, and the point offered is integral.

**Strict rows over the integers** *(0.35.1)*. `b > 2 |- b >= 3` with `b`
an `Int` has no certificate in the real relaxation (2 < b < 3 is real). When
that search fails, a strict row linear over `Int` variables is scaled to
integer coefficients and read `t + 1 <= 0`; the certificate records each
original row and its scale (`integer_tightened`), and `verify` re-derives the
step from the claim's sorts. When no certificate exists even so, the message
says it is the REAL RELAXATION that has none, and `prove` decides over the
integers.

**Conjunctions and equalities** *(0.40)*. A premise `And(a >= 0, b >= 0)`
is split into one row per conjunct, named `name[1]`, `name[2]`, ...; it was
refused as "not a comparison". A goal that is an EQUALITY is two
half-spaces, which one Farkas combination cannot refute: it is said before
the engine runs, with the two inequalities to prove instead, or `prove`.

### `certo induct`

**Question** — Does this hold for every `n ≥ n₀`?
**Spec** — `InductSpec`
**Answers** — the base cases, the step, **and the check that the chain joins**
**Certificate** — `induction`; re-solves, so not solver-free
**Not established** — nothing by a solver: there is no induction schema in an
SMT solver. The principle is applied *here*, and `verify` says so every time.

The join is the reason this is a command. A base covering 3..8 with a step
valid only from `k ≥ 10` proves **nothing** about `n = 9`, and the sentence
"and from there by induction" reads exactly the same either way.

```
$ certo induct examples/induct_sum.py
PROVED  [unsat]
  6 base cases k=3..8, step from k=3, chained by induction
```

Set `step_from=10` and it refuses at build time — no certificate is written.
Forge one afterwards and verification catches it again:

```
[XX] the step starts no later than the base ends  (step from k=10, base reaches 8)
```

The step is proved with the index **free**, which is what makes it universally
valid: a proof with a free variable is a proof for every value of it.

What the step must prove is not whatever its spec happens to assume. certo
reads `P(k)` off the step's goal `P(k+1)` and requires exactly
`(k ≥ step_from ∧ P(k)) → P(k+1)`: a step proved under `k ≥ 10` does not
start at 0 because `step_from` says so. When the goal mentions more than one
integer, name the index with `InductSpec(k=...)`; otherwise certo says it
cannot tell which one it is, and writes nothing.

**A sequence given by a recurrence** *(0.39)*. `InductSpec(facts=lambda k:
[...], initial=[...])`: `facts(k)` holds at every k (`a(k+1) == a(k) + 1`),
`initial` at fixed indices (`a(0) == 0`). They are the theorem's HYPOTHESES:
the step is linked with `facts(k)` and `facts(k+1)` as premises, a base case
at kb with `initial` and `facts(j)` for j = k0..kb, the certificate keeps
both (`facts_smt2`, `initial_smt2`), and every verification checks they are
consistent and says the statement is conditional on them.

**Not inductive as stated: the strengthening, by CEGIS** *(0.39)*.
`StrengthenSpec(k, k0, prop, template, coefficients, bounds, facts, initial)`
under the same command. A true `P(k)` that does not carry over -- the step's
hypothesis admits states no run reaches -- is strengthened with
`Q_c(k) = template(c, k)`: CEGIS over the integer coefficients `c`, each
failed candidate leaving a point (the index and the sequence's values there,
grounded from the model) that the next must satisfy. Found: `P(k) and Q(k)`
goes through `induct`, and the certificate records the strengthening
(`strengthened`), with `verify` checking that what was proved implies `P(k)`.
None in the template: INCONCLUSIVE, `why: template_too_small` -- the
template, not P. `examples/induct_strengthen.py` finds `a(k) >= 0` for
`b(k) >= 0` in three rounds.

---

## Is my setup sane?

### `certo check`

**Question** — Is my regime non-empty — do these hypotheses have a model at
all?
**Spec** — `Spec`
**Answers** — with `--hypotheses-only`, a **model** if the regime is
inhabited, the **minimal clash** if it is not
**Certificate** — `model`, **solver-free**: non-emptiness re-checks by
evaluation alone
**Not established** — anything about the hypotheses, if you ask without
`--hypotheses-only` and your claim is the literal `False`.

That last line is the trap, and it is signposted. `check` decides
`hypotheses AND claim`, so a claim of `False` reports UNSATISFIABLE whatever
the hypotheses are. A user asked exactly that on a system that has models and
was told "no model exists".

```
$ certo check regime.py
UNSATISFIABLE  [unsat]
  no model exists -- but the claim is the literal False, so this says nothing
  about the hypotheses. Ask with `--hypotheses-only`.
```

```
$ certo check regime.py --hypotheses-only
SATISFIABLE  [sat]
  the regime is NON-EMPTY: all 3 hypotheses hold together, and here is a
  point where they do
```

**The regime that matters.** A theorem proved over the reals can be vacuous
exactly where it is meant -- `l >= 6`, `l` an integer -- and a model of the
hypotheses somewhere else says nothing about it. Declare the regime in the spec,
`s.regime("l_ge_6", l >= 6, integers=["l"])` (`integers=True` reads every real
variable as an integer); it is not a hypothesis of the theorem. `prove` then
reports, for each declared regime, whether the hypotheses are inhabited there,
with a witness, or EMPTY -- the theorem vacuous where it was meant.
`check --hypotheses-only --regime l_ge_6` joins one regime to the hypotheses (a
clash then names it), and `--integers` reads the bare hypotheses over the
integers.

### `certo lint`

**Question** — Is this spec well-posed, before I spend the compute?
**Spec** — any of them
**Answers** — contradictory hypotheses, an empty family, a 10⁹ domain, a
predicate that returns `bool`, an inductive step that starts after the base
ends
**Certificate** — none, and none claimed
**Not established** — that the spec is *right*. It checks the shape of the
question, not the mathematics.

The cheapest thing in the tool. Run it on every spec before running the spec.

```
$ certo lint examples/lint_vacuous_regime.py
Spec -- for `certo prove / check / core`
  [XX] the hypotheses contradict each other, so any proof will be VACUOUS --
       valid and about nothing. The clash is: kappa_large, density_high, sparse
  1 errors, 0 warnings, 0 notes
```

Four findings that pay for themselves:

| Finding | Why it matters |
|---|---|
| the claim is a univariate polynomial of degree ≥ 11 | `prove` closes degree 10 in 12 ms and does not close degree 11 in 20 s, measured on a statement that is trivially true. A user spent 71 minutes on a degree-63 schedule polynomial and got `INCONCLUSIVE [timeout]`; substituting `t = s³` by hand let certo close it in 4.3 ms |
| the inductive step starts after the base cases end | `induct` refuses this too — after discharging every base case, which is where the hours go. Here it is a comparison of two integers |
| the predicate returns `bool` | then the sweep will be `reproducible`, not `certified`. People who wrote the predicate themselves have read that difference wrong |
| `integer=True` makes **all** variables integer | a user read it as "there are integers in here" and got a design worth nothing, every weight rounded to zero |

*(0.38)* Three notes more. A goal that is an IMPLICATION with no named
hypothesis: `core` and `audit` then report "0 of 0 hypotheses used" and the
vacuity check has nothing to check -- name them with `assume`. A goal that is
a NEGATION: to find an object, `check` or `exists` says so directly, where
`prove` answers `refuted` with the object as its counterexample. And an
`IdealSpec` claim that expands to the zero polynomial -- certified, trivially,
and the mark of a variable that shadowed the expression meant (the `ideal`
result says it too).

It counts a domain without building it — `items=lambda: iter(range(10**7))` is
peeked at, never materialised — and reads the size of a graph family from a
table, so linting an 11-vertex sweep costs the time to read the file.

Loading a spec **executes** it; that is how specs work here. Beyond that, lint
calls the predicate at most once and never runs the solver on the goal.

Exit codes: `0` clean or notes only, `1` errors, `2` warnings.

### `certo audit`

**Question** — Does every hypothesis earn its place, or is my theorem
overstated?
**Spec** — any spec with named hypotheses
**Answers** — one of four verdicts per hypothesis — `needed`, `redundant`,
`domain`, `unknown` — and for `needed`, **the assignment that breaks the claim
without it**
**Certificate** — `hypothesis_audit`; re-checking substitutes each witness and
re-decides the result, so it needs a solver — but not the search that found it
**Not established** — that the hypothesis set is minimal. Hypotheses are
dropped one at a time.

`core` catches a theorem stated with slack. This catches the opposite and more
expensive mistake: a theorem stated **too strongly**, formalised, and only then
found to be about a smaller class than the paper claims.

```
$ certo audit examples/hypothesis_audit.py
SATISFIABLE  [sat]
  2 hypotheses are REDUNDANT (n_large, connected): the claim still follows
  without them, so the theorem is weaker than it looks. 1 are needed
  [REDUNDANT]  n_large
  [needed]     m_bounded   without it: connected=True, m=6, n=5
```

`connected` was planted as an obvious red herring. `n_large` was not — `n ≥ 5`
reads like it must matter, and it does not, because `m ≤ n − 2` already gives
`m ≤ n`. The hypothesis doing no work is rarely the one anybody suspected.

**The witness is the content, not the verdict.** Knowing `m_bounded` is needed
is worth little; knowing that `n = 5, m = 6` breaks it is what tells you
whether you wrote the hypothesis you meant.

**`domain` exists because division is total in SMT.** `n/0` is not an error in
Z3; it is some fixed value the solver invents. Dropping a hypothesis that
guards a denominator used to yield an instant "counterexample" at `d = 0`, and
the hypothesis then read `needed` for a reason about the solver rather than
about the theorem. Every divisor that could vanish is collected up front and
every search is guarded by it:

```
$ certo audit guarded.py
  1 hypotheses are DOMAIN obligations (d_nonzero): dropping one does not
  make the claim false, it makes it meaningless
  [DOMAIN]     d_nonzero   holds up: d != 0
```

Not `needed`, because the claim does not become false without it; and
emphatically not `redundant`, because removing it gives a statement about a
value nobody defined. A `domain` hypothesis must **not** be dropped —
discharge it as a side condition in the proof assistant. The distinction is
asked rather than read off the formula's shape: put `d >= 1` beside `d != 0`
and the same `d != 0` becomes genuinely `redundant`.

### `certo status`

**Question** — Where does my whole project stand?
**Spec** — none; it reads a directory of certificates
**Answers** — four sections: RESULTS, STILL OWED, HOLLOW, STALE
**Certificate** — **none, deliberately.** A report that certified itself would
be the one artefact here that nobody had checked
**Not established** — that the certificates verify. `status` reads the claims
other commands made; `certo status --verify` re-checks every one.

```
$ certo status out/
19 certificates under out
  sweep 6   unsat_core 4   proof 3   farkas 2   gap 1   induction 1   sos 1

  RESULTS -- 9 certificates nothing else here builds on
  STILL OWED -- 3 assumptions these results rest on
  HOLLOW -- 1 claims that are valid and say less than they look like
  STALE -- 2 certificates whose spec has moved
```

**RESULTS** are the certificates nothing else in the directory builds on. A
lemma's certificate is not a result; the proof standing on it is.

**STILL OWED** is every bridge and every unclaimed optimality, including ones
reached three levels down. Bridges are legitimate and often unavoidable;
losing count of them is not, and they are easy to lose precisely because
everything around them verifies.

**HOLLOW** is what is valid and says less than it looks like: a vacuous proof
with its clash named, a sweep whose predicate nothing certified, an optimum
that is a value reached rather than a maximum proved. It also scans `.lean`
files for statements of the shape `theorem foo : True := by`, skipping
`.lake` and `lake-packages`.

**STALE** is a certificate whose spec changed since it was issued. It is not
wrong — it verifies on its own — but it no longer describes the file next to
it, and six months later nobody remembers which.

`certo status <dir> --root CERT` answers the question a directory cannot:
*did this week's work reduce the target, or close another case?* It reports
UNDER one certificate -- the tree it is built from, each node with its degree
of checking -- and lists every obligation still open beneath it: bridges,
cited results, assumptions, optimality not claimed, cases settled only for a
finite window, hypotheses discharged in Lean (from `bind` certificates in the
directory). Then what in the directory hangs from nothing under the target:
work, perhaps, but not on this route. `--since FILE` compares with a previous
`--root --json` report and says what was discharged, added or changed under
the target.

`certo status <dir> --manifest` answers a different question: *did I certify
every one, exactly once?* A count is not that guarantee -- two runs over 71
cells with one duplicate also count 72.

The manifest gives the set in a canonical order -- **by digest, not by
filename**, so two people who produced it in a different order get the same
number -- with one aggregate fingerprint on the same Horner recipe as
`matrix`, and both kinds of duplicate reported rather than collapsed: the same
artefact at two paths, and two different certificates about the same subject.

Omission needs a declared set to be detectable at all, which is the honest
limit. `--expect FILE` takes the headlines that were meant to be produced and
names what is missing; without it the manifest says only what is present, and
says nothing it cannot know.

It also reports the relations it can **derive**, and derives rather than reads
them: a cone declares a lattice, a Smith certificate is about a matrix, and
the edge is a fingerprint match. Neither certificate mentions the other, so
there is nothing to forge. An edge says *these two are about the same matrix*
-- not that one depends on the other. A cone's regularity is established by
its own `multiplicity == 1`; a Smith certificate over the same lattice
corroborates it and does not carry it.

**The aggregate.** Under the counts by kind, `status` says how much is
checked -- the degrees, with `--verify` -- what the results are for -- the
declared roles -- and how many rest on something declared PENDING, in which
case a PASS here is conditional. Pending dependencies and cited hypotheses are
listed with what is still OWED.

### `certo report`

**Question** — Something went wrong: is it certo's bug, my spec's, or my
machine's — and how do I report it?
**Spec** — none; give it the certo command that misbehaved
**Answers** — a triage with the evidence for it, a local folder, and a link to a
pre-filled issue
**Certificate** — none; it makes no claim of its own
**Not established** — that a triage of `nothing-found` means the result is
right. It means nothing certo can check disagreed. If the result is
mathematically false, say so with `--wrong`.

    certo report opt spec.py --target 5
    certo report --wrong --certificate out/claim.json
    certo report --coverage cases spec.py
    certo report --stderr run.err parametric spec.py

**The triage is the point.** Almost every report this project received could
not say whose fault a failure was: an adapter's error that was certo's, a
dropped constraint no solver could have noticed, a download that failed on the
network. `report` re-runs the command keeping the traceback the CLI throws
away, and concludes, with the evidence for each:

| Triage | Means |
|---|---|
| `soundness` | a certificate **verifies** and is reported false — the worst bug certo can have, reported **privately** |
| `certo-bug` | certo produced a certificate its **own verifier rejects** — the one certain verdict |
| `certo-bug?` | an exception came from a call **certo** made |
| `environment` | `doctor` finds something required missing, or a module will not import |
| `spec` | the exception came from the **spec's** own code, or `lint` reports an error |
| `undetermined` | none of these — said as such, not guessed |

"Whose call was it" is decided by the innermost frame that belongs to certo or
to the spec, **skipping library frames**: if certo hands numpy something
malformed and numpy raises, that is certo's; if the spec calls a library that
raises, that is the spec's.

**A run that already died.** A native crash takes the process with it, and a
hang stopped by `--deadline` cannot be re-run in-process, so for those two the
evidence is the stderr they left. `--stderr FILE` reads the stack dump
(`faulthandler` prints one for both) and says what kind of stop it was: a
native crash, a `--deadline` stop, or the C-level watchdog behind it. It then
labels every frame as certo's, the spec's, a library's, or the interpreter's
**start-up**. A death in the start-up, in a `.pth` hook before any certo code
ran, is triaged `environment`, and the file goes into the folder.

**Nothing is sent.** The folder includes your spec, which may be unpublished
mathematics, so what gets shared is your decision after reading it. Home paths
are rewritten to `<user>` in everything except the spec copy. The printed link
opens a pre-filled issue carrying only the version, the platform and the triage;
for `soundness` it opens the private advisory form instead. `--coverage` also
includes which kinds of question certo could not settle on this machine — counts
and sizes only, never what was asked.

**When certo is certain, it does not wait to be asked.** If a certificate fails
its own self-check, a report is written to the data directory on the spot and
its path printed. Locally, and still never sent.

**Where (0.34).** Without `--out` the folder goes to the user's data
directory (`%LOCALAPPDATA%\certo\reports`, `~/.local/share/certo/reports`),
not the working directory -- which is often somebody else's workspace.

**The coverage map** *(0.39)*. `certo report --coverage` prints the map:
one line per command and REASON (the `why` code below), with how many and
the sizes seen (`vars 30..1635002`), largest first; `--json` gives the same,
plus `by_reason`, `by_why` (certo's own message keys) and `by_version`. Only
commands, reasons, counts and sizes -- no names, values, paths or specs --
which is what makes it safe to paste into an issue.

### `certo doctor`

**Question** — Can this install do what I need?
**Spec** — none
**Answers** — every capability, present or absent, and **what each gap costs**
**Certificate** — none
**Not established** — nothing; it makes no mathematical claim.

`certo doctor --launcher DIR` writes `certo-nosite` into DIR: certo started
with `python -S`, the site directories put back by the launcher itself, each
`.pth` read for the paths it adds and NOT for the code it runs -- the start-up
hook `doctor` warns about stays out of certo and keeps serving every other
program. One file, written only when asked; deleting it undoes it.

```
$ certo doctor
  capability   present   what for
  z3           [ok]      prove, check, core, synth, compose
  nauty        [--]      fast graph enumeration for enum and sweep

  optional pieces missing, each with a fallback:
    nauty        the built-in Python engine, comfortable to n=8
```

Every row says three things, and the third is the one that matters. A missing
optional tool is almost never fatal here, and a checklist of red crosses that
does not say so reads as a broken install.

It also reports interpreter **startup hooks** (a `.pth` file that runs on
every interpreter start costs real time on every invocation), a **partial
install** left behind when a file could not be replaced, and a mismatch
between `certo --version` and the version `pip` has recorded.

`certo doctor --register-mcp` registers the MCP server in `.mcp.json`, merging
rather than replacing, and checks that it starts. It writes the one in the
current directory unless `--mcp-path FILE` names another. With `--venv DIR`
the server starts with that virtual environment's interpreter. Before writing
anything, certo checks that the venv can import `certo` and `mcp`, and that it
runs no start-up hook known to kill interpreters (`pip_system_certs` among
them), whether its own or inherited through `--system-site-packages`. It
creates nothing: the venv is yours to make. The path it writes is absolute, so
that `.mcp.json` becomes this machine's.

The `cbc` row matters with PuLP 4, which no longer bundles CBC. Without
`pulp[cbc]`, integer solves fall to HiGHS if it is installed and are refused
otherwise, and `pulp` alone never said so.

**Which certo** *(0.39)*. The build writes `certo/_build.json` -- the commit,
whether the tree was clean, the build date -- so `certo --version` and
`doctor` say `commit 32f0068, clean tree, built 2026-11-02` for an installed
wheel, where they used to say "not a checkout". A checkout is read from git
at run time; `certo.build_info()` returns the record.

---

## How big, how small, how many?

`certo doctor --repair` lists what an interrupted install left behind, and
`--repair --apply` removes it. **Preview is the default** and applying is a
second decision, because the target is inside site-packages: a wrong guess
there breaks an environment rather than a file.

pip leaves two markers, and both are recognised. `~`-something is a rename it
did not finish -- on Windows a held-open `certo-mcp.exe` stops it between the
rename and the cleanup, and the package is then present twice under two names,
one of them unimportable. `something.deleteme` is a launcher it could not
replace, beside an orphaned `.exe`. Nothing without a `~` or a `.deleteme` is
touched, and the orphan `.exe` is left alone: it is not pip's marker.

It does **not** reinstall. Running pip from inside the tool would hide which of
the two failed, and the reason the install broke is usually still running --
`--repair` names what is holding certo's scripts before listing anything.

### `certo opt`

**Question** — What is the optimum, exactly?
**Spec** — `LPSpec`, or `PackingSpec`
**Answers** — the optimum in exact rationals, and the **dual**, which for a
packing reads as the load on each resource
**Certificate** — `lp_dual`, **solver-free**: rational arithmetic
**Not established** — integer optimality. For an ILP the dual certifies the
**relaxation bound**. With `integer={"K3"}` — whole in one kind, fractional in
another — `opt` reports only the relaxation bound and says so.

CBC works in floating point and returns `10.66666656003499` where the answer
is `32/3`. certo solves in floating point, **reconstructs rationals and
verifies in `Fraction`**, accepting only if the exact check passes, so a bad
reconstruction rejects itself.

An INFEASIBLE program comes back with its exact Farkas ray -- `y >= 0`,
`A^T y >= 0`, `b.y < 0`, kind `farkas_ray` -- and `mixed` keeps it when the
relaxation is already infeasible.

Above 500 variables `opt` says what it is doing, on stderr: the size, the
float solve, the exact reconstruction -- and, first, where to go if it
stalls (`columns`, `--explore`, `--no-exact`). `CERTO_QUIET=1` silences it.

`--round`, with an integer objective (integer coefficients on integer
variables), also certifies `integer optimum <= floor(LP)` (`>= ceil` for a
min) -- recomputed by `verify` from the dual bound, never read. When an
integral point reaches it, that IS the integer optimum, proved.
`--cuts clique` adds the clique cuts of the conflict graph -- pairs of 0/1
variables some row of the program forbids together -- each recorded with the
row that forces every pair it joins, and re-derived by `verify`. The bound is
then on the INTEGER optimum, which is what one such cut did for a symmetric
instance branch and bound could not close: `examples/opt_clique_cuts.py`.

```
$ certo verify out/lp.json
VALID  lp_dual certificate (verified without a solver)
  [ok] exact strong duality (c.x == b.y)  (c.x=25/2 | b.y=25/2)
  EXACT rational arithmetic, no tolerances
```

On an integer program the output labels its two numbers apart -- the
integral point found and the relaxation bound the dual certifies -- and
`--top 0` prints the whole integral point.

A minimisation is stored as the maximisation of `-c.x`: the payload's
`objective` is that internal maximum (`-51/4` for a cost of `51/4`), and the
result's `meta.objective` is the declared one. The time budget covers the
exact reconstruction too: past it, the answer is the floating-point one,
said so -- or, with `--exact-required`, a TIMEOUT.

`--exact-required` refuses the floating-point fallback: when the rational
reconstruction fails, the answer is INCONCLUSIVE with the exact check that
failed named, and no certificate is written. `--primal a=2/3,b=7/9` (or a JSON
file) certifies an optimum you already have exactly: its dual is found by
complementary slackness or the exact simplex and checked. Beside
`SATISFIABLE`, `optimality_certified` says whether the optimum is proved.

`--no-exact` skips the reconstruction; the certificate stays in floating point
and `verify` flags it as **not citable**.

**Which optimal dual.** A degenerate LP has many optimal duals and a solver
returns one of them. `--dual-direction both=1,cap=2` (or
`opt(spec, dual_direction={...})`) returns the optimal dual that maximises the
weighted sum of those constraints' multipliers, found by a second exact LP
over the optimal duals — and the certificate carries that second LP, which
`verify` rebuilds from the certificate itself, so the choice is proved
maximal, not only optimal.

**A free variable** — `variable("x", None, None)` — is split as
`x_pos − x_neg`, the split program is certified, and the certificate records
the split so `verify` can check the two columns are exact negatives. A
negative lower bound is refused: write it as a shift.

**Which solver.** With `certo[numerics]` every continuous solve — an LP, and
the relaxation of an integer program — runs on **HiGHS** in-process: 1.3 ms
where starting CBC took 258 on the same small LP. Integer programs stay on
CBC, which was 1.5 to 2 times faster than HiGHS on the MILPs measured. Neither
is trusted: whichever ran, the exact route reconstructs and checks. What can
differ is *which* optimum: on a degenerate program the two return different
optimal vertices, so two correct certificates of the same value can differ in
`primal` and `dual`. The certificate's `backend` says which ran, and
`CERTO_LP_SOLVER=cbc` puts every solve back on CBC.

`--target` answers the question an existence proof actually has — *is this
bound reached* — and the target travels in the certificate, so `verify`
repeats the comparison. Falling short is a **warning on a valid certificate**,
not invalidity: the certificate is correct and the bound is insufficient, and
those are different statements.

`loads=[...]` declares named regions the design must respect, and the dual
prices them: see [Local loads](CASES.md#local-loads).

**What the rows are.** A packing built from a graph can say so:
`graph=` (its edge list), `cliques={item: vertices}` and
`edges={resource: (u, v)}`. certo then refuses a translation error when the
spec is built: an item that is not a clique, a resource that is not an edge,
two capacities on one edge, the same clique twice, or an item whose resources
are not exactly its clique's edges. The map travels in the certificate, and
`verify` checks it against the certificate's own **matrix**, not against the
spec, so a row edited after the fact is caught. The three arguments come
together or not at all, because half a map only checks half a translation.
What it does **not** check is which cliques belong in the family, or the
capacities. That is the job of your own reconstruction of the problem, and
it is worth keeping independent of certo; `verify` repeats this limit in its
warnings.

Items that are not cliques, or resources that are not edges (a radial item, a
vertex capacity), are declared with `not_cliques=[...]` and `not_edges=[...]`.
Declared, they are left out of the map, the rest is checked exactly as
strictly, and every verification says how many were left out. Undeclared, they
are refused exactly as before.

`--gap` on a `PackingSpec` reports `mu*` (the relaxation), `nu` (the integer
value achieved), and the distance between them, as **one** artefact rather
than two runs to subtract -- two files in a folder cannot claim to be about
the same packing.

Both halves are constructed by `--gap` itself, whatever the spec's `integer`
flag says, because that is what a gap IS. A spec that declares itself integer
gets its fractional half built anyway, and `relaxed_for_gap` in the result
says so rather than doing it quietly. (Until 0.11.6 the fractional half was
inherited from the spec, so `integer=True` compared the integer optimum
against itself and reported **gap 0** -- the strongest conclusion available in
this domain, from a flag combination.)

With `--target`, the number is compared against `nu` and the result carries
`reached` and `deficit`. A target that is not reached **refutes** only when the
integer optimum is global; below that, `nu` is a point somebody found, and "we
did not get there" is not "it cannot be got to". The verdict distinguishes the
two.

`meta.objective` carries the optimum under the same name `opt` uses for the
same number, so one script reads both paths.

**Both values, with their signs.** For a minimisation the certificate's
`objective` field is CANONICAL -- the maximum of the negated objective, `-1/8`
for a minimum of `1/8` -- and the declared value is in `declared`. `opt` now
says both (`objective_declared`, `objective_canonical`, `sense`), and so does
the card. The card also says `exact`: a floating-point certificate verifies
(`ok`, `solver_free`) and is `partial` -- not a constant to quote.

**`--diffuse`: the least concentrated optimum.** Among the OPTIMAL solutions,
the one whose most loaded PAIR of resources carries the least, and that least
value `t*`, certified by the dual of a second program that holds the optimum
and bounds every pair's joint load by `t`. It answers whether a concentrated
optimal support is THIS solution's or every one's -- the hypothesis a
rounding theorem needs. Resources are the `<=` rows with non-negative
coefficients that are not declared loads.

**Hypergraphs and triangles.** A `HypergraphSpec(edges, problem="matching" |
"transversal", weights)` -- also as JSON -- runs under `opt` (the fractional
value with its dual), `mixed --prove-optimal` (the integer optimum) and, for a
transversal, `cover --minimum`. `certo.hypergraph.triangle_packing(n, edges)`
and `triangle_cover(n, edges)` give nu(G) and tau(G) of a graph
(`examples/triangle_numbers.py`, `examples/triangle_cover.json`).

**A program as data, and a certificate tied to it.** `LPSpec.to_data()` writes
the program as a JSON spec `load_spec` reads back -- bounds, kinds, sense,
objective, constraints, target and loads kept, numbers exact -- so a round trip
cannot drop a bound. `certo.certificate.same_program(cert, spec)` says whether
an LP certificate is about THIS program and names what differs: a right-hand
side, a coefficient, the objective, the sense.

**HiGHS directly (0.33).** With `highspy` installed, every continuous solve
asks HiGHS itself, not through PuLP: the optimal BASIS goes to the exact
route, which solves on it before rounding anything; the duals are oriented
by strong duality on each solve; an infeasible program's Farkas ray is
sought on an IIS's rows only, so it is zero elsewhere; and `mixed
--prove-optimal` starts from HiGHS's own MIP incumbent -- re-certified as a
design by `mixed` before it prunes anything -- and reports HiGHS's bound as
`solver_bound`, the solver's, not certo's. `CERTO_HIGHS_DIRECT=0` goes back to
PuLP for every solve. `certo.existence.estimate_cliques(n, edges, ...)` says
how large a clique LP would be -- columns, non-zeros, the memory of a dense
and a sparse expansion -- before anything is built.

**The scope, typed** *(0.35)*. `meta["scope"]` says what the run
established: `optimum` (exact, a non-zero objective closed by the dual),
`feasible` (exact, and the objective is ZERO -- a point satisfying every
constraint, a budget among them, with nothing optimised), `bound` (integer
variables and no integral point meeting the relaxation), `float_candidate`
(not citable) or `infeasible` (a Farkas ray). A zero objective used to print
"EXACT optimum certified", which a dozen sessions read as the minimum of a
cost; it now prints **EXACT FEASIBLE point**, and `verify` says the same.
`same_program` also binds a `farkas_ray` to its program, by the constraints.

**Numbers as objects** *(0.35.1)*. An exact result carries
`relaxation` (sense, value, why) and, for an integer program,
`integer_solution` (the integral point, and whether it is optimal) and
`integer_bound` (the dual bound, rounded when `--round` closes it). The old
`objective`, `objective_declared` and `bound` stay, and `objective_declared`
is the RELAXATION's. The certificate carries its `claim_scope`, recomputed by
`verify`, and a note chosen from what it holds (a feasible point is not
described as an optimum).

### `certo mixed`

**Question** — …and is it really optimal over the integers?
**Spec** — `LPSpec` with variables carrying `kind="binary"` or `kind="integer"`
**Answers** — a discrete skeleton from a search, a residual LP over the
continuous part certified exactly, and three numbers kept apart
**Certificate** — `mixed_design`, **solver-free**: exact arithmetic
**Not established** — that the discrete choice was optimal, unless `achieved`
meets `bound`. When it does not, the banner says **GLOBAL OPTIMALITY IS NOT
CLAIMED**.

| | What it is |
|---|---|
| **achieved** | what this construction attains. Exact, and a genuine **lower** bound on the true optimum, because the thing exists |
| **conditional** | the best the continuous part can do **with this skeleton**, from the residual LP's exact dual |
| **bound** | the relaxation over **all** skeletons: an **upper** bound |

When `achieved` meets `bound`, global MILP optimality is certified for free.

Three levels travel with the certificate, named: `feasible`,
`conditional_optimum`, `global_optimum`.

`--freeze my_solution.json` takes a skeleton from HiGHS, Gurobi, something
bespoke or a person. It is rounded and checked exactly like any other, so
where it came from changes nothing about what is certified — and that it came
from elsewhere is recorded. Requiring certo's own CBC to reproduce a
construction that already exists would put certo's limits in front of it.

Full treatment in [Worked cases](CASES.md#mixed-designs).

**Your incumbent, and progress (0.34).** `--prove-optimal --incumbent FILE`
starts from a design you already have -- `{var: value}`, `{"assignment":
{...}}` or a `mixed_design` certificate -- re-certified by `mixed` before it
prunes anything; `--progress` prints nodes, open nodes, incumbent and bound
at most once a second. Both are `prove_optimal`, `incumbent` and `progress`
in `certo.api.run("mixed", spec, ...)`. A node now costs half what it did on
the 1048-column packing (0.45 s): a residual LP rebuilt a set per
coefficient, and the exact check tried two needless dual variants.

### `certo bisect`

**Question** — Where is the threshold for this constant?
**Spec** — `BisectSpec`
**Answers** — the pair that brackets the threshold, each side certified
**Certificate** — `bisect`; solver-freedom depends on its children
**Not established** — monotonicity in the parameter. It is **assumed**; the
endpoints are checked and a warning is issued if they misbehave, but
monotonicity itself is not proved.

`build(t)` may return a **`CNFSpec`**, not only a `Spec`, and that is how
`bisect` answers *"what is the smallest set that fixes this?"* — the fewest
vertices to delete, clauses to drop, edges to remove. For a `CNFSpec` "holds"
means **UNSAT**: no object of that size exists. See
[**The smallest set that fixes this**](CASES.md#the-smallest-set-that-fixes-this).

Use it rather than a loop over `cases`. A `for k in ...` that stops at the
first SAT reads `unknown_solver` as `unsat` and reports a threshold that is not
one; two people wrote exactly that within a day of each other and both got a
wrong number. `bisect` carries three states and stops on the inconclusive
probe instead of picking a side.

A real threshold comes back with the closed form its digits suggest -- `2`,
`sqrt(2)`, `(1 + sqrt(5))/2` -- in `meta["closed_form"]`, labelled a
CONJECTURE: the certificate certifies the bracket and nothing else. Proving
the closed form is a `prove` at that value.

### `certo bounds`

**Question** — Is this numeric inequality true? (`e`, `log`, `π`, `ζ`)
**Spec** — `BoundSpec`
**Answers** — a rigorous enclosure in exact rationals, and whether it settles
the claim
**Certificate** — `ball`, **solver-free for the claim**; the interval itself
needs the spec and the same backend
**Not established** — non-zero-ness of a quantity that is in fact zero. No
enclosure will ever prove that, and running out of precision is reported as
`resource_exhausted`, not as a refutation.

`prove` and `farkas` are exact but algebraic. The moment a proof says "this
constant is below 0.4" and the constant involves `e` or `ζ`, neither can see
it, and "I computed it and it came out 0.397" is not a claim about anything.
An enclosure is.

```
$ certo bounds examples/bounds_constant.py
PROVED  [unsat]
  the value is < 0.866 -- established rigorously at 64 bits
  enclosure: [0.8652559794322651, 0.8652559794322651]  width 3.062e-19
```

**Precision is the work budget**, exactly as `rlimit` is for Z3: the search
starts at `prec` bits and doubles until the enclosure settles the claim. Ball
arithmetic loses accuracy at cancellations, so how much precision an
expression needs is a property of the expression, not of the answer.

**Floats are refused.** `0.1` is not one tenth, it is `3602879701896397/2^55`,
and an enclosure built from it would be perfectly rigorous about the wrong
number. So `value=lambda m: m.pi * 0.5` raises and `m.pi * m("1/2")` is fine.
It is the one way the guarantee could quietly be lost, so it is the one thing
that stops the run.

| Backend | Covers |
|---|---|
| `python-flint` (Arb) | everything below, plus `gamma`, `lgamma`, `digamma`, `zeta`, `erf`, `erfc`, the inverse and hyperbolic functions |
| `mpmath.iv` | `exp`, `log`, `sqrt`, `sin`, `cos`, `tan`, `gamma` |

The backend is recorded, because a bound is only as good as what produced it.
Asking `mpmath.iv` for `zeta` says so rather than falling back to a
non-rigorous evaluation.

Leave `claim` out to **measure** instead of decide.

### `certo order`

**Question** — Does this term DECAY in `n`, or is it Θ(1)?
**Spec** — `OrderSpec`
**Answers** — the leading exponent, and the terms collected by exponent
**Certificate** — `asymptotic`, **solver-free**: exact arithmetic
**Not established** — the constant. `≍` hides a factor, so a Θ(1) term with a
coefficient of 1e-9 may be perfectly fine in practice.

Some bugs are not infeasibilities. A user had `5|k| W C² / (u³ d² p¹⁰)` with
`d ≍ n²`, `C ≍ n`, `|W| ≍ n²`, and asked whether it decays. It does not — it
is **Θ(1)** — and that bug was invisible to Lean *and* to `certo prove`, for
the same reason: it is a feasibility that does not improve with `n`, so a
solver asked "is this satisfiable" says yes forever, correctly, while the
bound it sits in never gets better.

```
$ certo order examples/order_decay.py --expect decays
REFUTED  [sat]
  REFUTED: you claimed it decays, and it is Theta(1) -- the leading exponent
  in n is 0
```

What makes it a certificate rather than a calculation is that **the
substitution is written down** instead of done in someone's head, and that the
collection is exact: two terms sharing the top exponent whose coefficients
cancel really do cancel.

You cannot divide by a sum — `1/(x + y)` has an order that depends on which
dominates — and a symbol with no entry in `orders` is an **error**, not an
assumption.

**`relations=` derives the exponents instead of asking for them.** Six
numbers worked out mentally from `|E| <= Lmass`, `C >= n`, `d' >= C(n,2)` is
six chances to be wrong, and one wrong entry gives a clean false answer:

```python
OrderSpec(expression=..., orders={},
          relations=["E ~ n**2", "tC ~ 1", "Lmass ~ E * tC",
                     "C ~ n", "dp ~ C**2"])
```

Every relation is **linear in the exponents** — `E ~ n**2` is `exp(E) = 2`,
`Lmass ~ E * tC` is `exp(Lmass) = exp(E) + exp(tC)` — so the system is a linear
program, solved exactly. The growth variable is pinned at one: it is the scale,
not an unknown.

It **refuses rather than guesses**. The Laurent core needs a number per symbol
and an interval is not one, so relations that leave a symbol one-sided are
refused with the interval named — `Lmass in [1, +inf)` says which bound is
missing, and *cannot infer* does not.

Aliases: `certo asymptotics`, `certo decays`.

### `certo reduce`

**Question** — This is symmetric. Can I solve one variable per orbit instead?
**Spec** — `SymmetrySpec`
**Answers** — the three hypotheses of the averaging argument, checked, plus
the quotient program
**Certificate** — `symmetry_reduction`, **solver-free**
**Not established** — where the group came from. nauty computes it, a paper
states it, you write it down.

Five examples in this repository begin with a symmetrised program, and the step
that gets them there is always some version of *"averaging over the
automorphism group, an optimal solution may be assumed constant on each
orbit"*. Everything downstream is certified; that sentence was not, and it is
load-bearing — **if the group is wrong, the reduced program is a different
program** and every number after it is about something else.

The argument has exactly three hypotheses, and given a generating set all three
are finite checks:

| Hypothesis | The check | Why it is needed |
|---|---|---|
| the action permutes the variables | each generator is a bijection | otherwise there is no group |
| the constraint set is invariant | σ(row) is a row, same sense, same right-hand side, same bounds | so every image of a feasible point is feasible |
| the objective is invariant | `c[σ(v)] = c[v]` | so the average has the same value |

A generator that fails any of them is **refused by name**. A wrong group does
not give a weaker reduction, it gives a wrong one. A *smaller* group is always
sound and only less useful.

`--parametric` asks the same question about a **family**: orbits whose
multiplicities are polynomials, rows that exist only under stated conditions,
and regimes derived rather than listed. See
[Parametric symmetry](CASES.md#parametric-symmetry).

### `certo quotient`

**Question** — I have a partition of this program. Does the quotient have the
same attainable values?
**Spec** — `EquitableQuotientSpec`
**Answers** — the class data, both regularities, and the two maps
**Certificate** — `equitable_quotient`, **solver-free**: exact counting
**Not established** — that the partition is the one your argument uses. That
is the spec's claim.

Where `reduce` checks an averaging argument, this checks a *constructive
equivalence*: `Proj` maps a point of the physical program to the quotient and
`Lift` maps back, and the certificate carries both regularities —
`N_i · H_ij = M_j · B_ij` — rather than one, because they are different
numbers and confusing them gives a confidently wrong answer.

### `certo matrix`

**Question** — What is the rank, the determinant, or the Smith form of this
integer matrix — exactly? And the inertia of a symmetric one: is it PSD?
**Spec** — `MatrixSpec`
**Answers** — rank, determinant, Hermite or Smith normal form, with the
unimodular transforms **and their inverses**; or the inertia, by a congruence
**Certificate** — `integer_matrix`, **solver-free**: integer matrix
multiplication; `symmetric_inertia` for `inertia` and `psd`, two rational
products
**Not established** — that the matrix you wrote down is the matrix your paper
is about. The right incidence matrix, the right basis, the right orientation:
that is the spec's claim, and it is exactly where a computation stops being
about the mathematics.

```
U · A = H          U unimodular, H in Hermite normal form
U · A · V = S      U, V unimodular, S the Smith normal form
```

Every claim becomes a multiplication:

| From | Follows |
|---|---|
| `U · U_inv = I` | det(U) is +1 or −1, and nothing else |
| `U · A = H` | A and H span the same row lattice |
| H echelon with r pivots | rank(A) = r, since U is invertible over ℤ |
| the diagonal of H | \|det A\|, and with the sign of det(U), det A |
| S diagonal, sᵢ \| sᵢ₊₁ | the invariant factors, so the torsion of ℤⁿ / A ℤᵐ |

**The sign is the interesting part.** `U · U_inv = I` pins the magnitude of
det(U) and says nothing about which sign — and that sign *is* the sign of
det(A). Recomputing it over ℤ would cost what the elimination costs. It does
not have to: det(U) was already known to be ±1, and those two are distinct
modulo any odd prime, so one determinant of U mod a word-sized prime settles
it. Not probably — **exactly**, because there were only ever two candidates.

`rows` and `cols` select a submatrix first, so a **minor** is the same question
with no separate machinery. Entries must be integers: `2.5` is refused rather
than rounded. Rank is decided by counting pivots, not by comparing a singular
value against an epsilon — over ℤ there is no epsilon to choose and none to
defend.

`certo lint` warns before Smith runs: 10,000 entries is a note, 40,000 a
warning. A 64×64 Smith takes about 2 seconds, an 80×80 about 6.

**Inertia, and whether it is PSD.** `question="inertia"` takes a *symmetric*
matrix of exact *rationals* — integers, `Fraction`, or `"3/7"` — and answers
with a congruence:

```
S · A · Sᵀ = D      D diagonal
S · S_inv  = I      so S is invertible
```

By Sylvester's law of inertia the signs of `D` are the numbers of positive,
negative and zero eigenvalues of `A`, and checking it is two rational products
— certificate kind `symmetric_inertia`. `question="psd"` asks the yes-or-no
version: **PROVED** with the congruence, or **REFUTED** with a vector `x` where
`xᵀAx < 0`, which is checked on its own. A matrix with no usable pivot, like
`[[0,1],[1,0]]`, is handled by adding one row and column to another rather than
by giving up. `rows` selects a principal submatrix; a float is refused.

For tens of thousands of matrices, `certo.inertia.signature(rows)` returns the
same three numbers, **exact** and without the certificate: fraction-free
elimination, about 3.5 ms at 20×20 and 11 ms at 32×32, with no size limit. It
is exact but not independently checkable — when one of those numbers matters,
ask `certo matrix` for it and cite that certificate.

### `certo cone`

**Question** — Is this cone regular, at height one, and is subdividing it
crepant?
**Spec** — `ConeSpec`
**Answers** — primitivity per generator, the multiplicity, the height
functional `u` with `⟨u,v⟩ = 1`, and the discrepancy `⟨u,w⟩ − 1` of any ray you
name
**Certificate** — `toric_cone`, **solver-free**: exact determinant and solve
**Not established** — the geometry. That multiplicity one gives a smooth
chart, that discrepancy zero gives a crepant modification, that a fibre is SNC
or reduced: those are theorems about varieties, and a certificate that quietly
asserted them would be the substitution this project exists to refuse.

**The lattice is declared, never guessed, and it changes the answer.** A real
cell with generators `(4,0,0,0)`, `(2,2,0,0)`, `(2,0,2,0)`, `(1,1,1,1)` has
multiplicity **16** read in `ℤ⁴` and **1** read in the lattice its generators
are primitive in. Neither is an error. A multiplicity read without its lattice
is half a sentence, and `verify` says so every time.

**`crepant` is a question about what a subdivision adds.** A generator's
discrepancy is zero *by construction* wherever a height functional exists —
that is what `⟨u,v⟩ = 1` says. With no subdivision named the answer is `None`
rather than a vacuous `True`.

A non-simplicial cone still gets an answer: the missing multiplicity is
recorded with the reason, rather than refusing the certificate and losing the
other three quantities.

### `certo columns`

**Question** — What is the optimum of an LP over *every* clique of this graph —
without listing the cliques?
**Spec** — `CliqueLPSpec`
**Answers** — the exact optimum, the cliques in the support with their values,
and the exact dual of every edge row
**Certificate** — `clique_lp`, **solver-free**: rational arithmetic, and the
pricing search run again
**Not established** — anything about the integer program. This is the LP over
the cliques; its integer counterpart is `mixed --prove-optimal` over the
cliques as explicit columns. And that the graph is the one you meant is the
spec's claim.

    CliqueLPSpec(edges=[(0, 1), (0, 2), (1, 2), (2, 3)],
                 problem="partition", weight={"constant": 1}, min_size=2)

One column per clique `Q` with `|Q| >= min_size` (and `|Q| <= max_size` when
given: only edges and triangles, say), one row per edge, and a weight linear
in the counts: `w(Q) = a|E(Q)| + b|Q| + c` from `weight`
`{edges, vertices, constant}`.

**A partition that cannot exist is certified too.** With `min_size > 2` the
edges are no longer columns, and a partition may not exist. A phase one
decides it: one artificial column per edge, and columns generated the same
way. If its optimum is positive, its dual is a Farkas vector `y` with
`r·y > 0` and no allowed clique summing above zero on it. The verifier
checks that second part by rerunning the pricing search over the whole
family, and the answer is `UNSATISFIABLE` with that certificate.

| `problem` | Program |
|---|---|
| `packing` | max `Σ w(Q) x_Q`, each edge's load `<= rhs` |
| `cover` | min, each edge's load `>= rhs` |
| `partition` | min, each edge's load `= rhs`; with `min_size > 2` it may be infeasible, and that is certified |

**Why it needs its own certificate.** `opt` certifies an LP whose columns it
was given. Here the columns are implicit, and the LP that gets solved holds
only the ones that were generated. What makes its optimum the optimum over
*all* cliques is a statement about every clique that was not generated: none
has positive reduced cost against the exact dual `z`. With that, weak duality
closes the argument without the certificate listing a single other column.

**The oracle is rerun, not trusted.** "No clique has positive reduced cost" is
decided by an exact search over the cliques in a fixed order, pruned by a
bound valid for every extension of a partial clique. `verify` runs the same
search with the certificate's `z` and must get the same answer — the same
largest reduced cost, the same clique, the same node count — or rejects.

**When to use it.** Measured on a split graph with 30 vertices and 1048
cliques: listing them all for `opt` took 0.5 s, and `columns` 2.3 s. For a few
hundred or a few thousand cliques `opt` is as fast; `columns` is for the graphs
where listing is the problem. Checked against the explicit LP on 84 random
graphs across the three problems, with no disagreement.

An edge that lies in no allowed clique makes a `cover` infeasible, and is
named. A `partition` with only larger cliques may have no feasible point;
proving that needs a Farkas certificate over implicit columns, and is refused
rather than guessed.

### `certo profile`

**Question** — How does the optimum respond as ONE capacity runs from `lo` to
`hi` — the whole function, not one value?
**Spec** — `ProfileSpec`
**Answers** — the piecewise-affine `f(t)`, its breakpoints, the dual that
bounds each segment and the source that attains each breakpoint
**Certificate** — `capacity_profile`, **solver-free**: exact rational
arithmetic
**Not established** — that the columns are all the columns, or that the rows
mean what they are called. A profile is a statement about the column set it
declares; if those came from a graph, that translation is a separate
obligation this does not discharge.

**Not `parametric`.** That certifies a *bound* for a family whose parameter
sits in the data, `A(p)`, `b(p)`, `c(p)`. This certifies a *function* of one
capacity, and the answer is concave, piecewise affine, with breakpoints.

**Why it decides rather than bounds.** Three finite facts give a statement
about a continuum. A dual's feasibility is `Aᵀy ≥ c`, which never mentions a
capacity — so **one dual bounds every `t` in its segment at once**. Two sources
at a segment's ends attain the whole segment, because interpolating them is
feasible at the interpolated capacity and its value is the interpolation. And
sorted segments sharing their endpoints tile the domain. Bound plus attainment
plus coverage is an equality.

**What it is for.** `f(1)` is the ordinary optimum; the shape near `t = 0` is
what a single optimum throws away. Two chordal pieces can be the same graph
with the same gap, and repeating one along an interface leaves the gap bounded
while repeating the other makes it grow — the difference is in the profile,
not in the value.

**You supply the breakpoints, the duals and the sources.** Finding them is
parametric programming and any solver may do it; `α`, `β` and every value are
recomputed here from the columns. A profile whose segments leave a gap, whose
dual misses a column, whose source overloads a row, or whose bound never meets
its source is **refused with no certificate** — a profile that does not hold is
not a smaller profile.

### `certo semigroup`

**Question** — Is this lattice point a non-negative integer combination of
these generators, and is the semigroup normal?
**Spec** — `SemigroupSpec`
**Answers** — whether the semigroup is pointed, with the grading that proves
it; whether the generating set is minimal, naming any redundant generator; and
per point, membership of the cone, of the group and of the semigroup itself
**Certificate** — `affine_semigroup`, **solver-free**: exact integer and
rational arithmetic
**Not established** — that the semigroup **is** normal. A witness refutes
normality; establishing it means deciding membership for every lattice point
of the cone, which is what Normaliz is for. `normal` is null by construction.

**The gap this fills.** `cone` answers questions about the *rational* cone
over a set of generators. A semigroup is what you can actually reach by
*adding* them, and the difference between the two is exactly where normality
lives. For `S = ℕ(1,0) + ℕ(1,1) + ℕ(1,3)`, the point `(1,2)` is in the cone,
is in the group — which is all of `ℤ²` — and is **not** in the semigroup. Those
three facts together refute normality, and each of them is arithmetic.

**Why every search terminates.** A pointed semigroup carries a grading: a
functional `u` with `⟨u,aᵢ⟩ ≥ 1` on every generator. Then any representation
`v = Σ cᵢaᵢ` with `cᵢ ≥ 0` satisfies `Σ cᵢ ≤ ⟨u,v⟩`, so the search is over a
finite set whose size is **computed, not guessed**, and the bound travels in
the certificate. `verify` redoes the search rather than believing it — which
is what a negative answer costs, and why it means something.

**A point outside the cone carries a separating functional**, not a promise.
`y` with `⟨y,aᵢ⟩ ≤ 0` for every generator and `⟨y,v⟩ > 0` is one vector,
checked by `k+1` dot products, instead of a claim that some search was
exhaustive.

**Not pointed is an answer, not a failure — and it carries its proof.** With
no grading no search here is finite, so the command says so and returns
`out_of_theory`, with the certificate it *can* establish. "Not pointed" comes
with non-negative integers, not all zero, that combine the generators to zero,
checked by one multiplication. When neither that nor a grading was found,
`pointed` is `null`: undecided, which is not the same as no. Before 0.17 it
said `false` whenever no grading was found, about cones that had one.

**With `certo[polyhedra]` these questions are decided rather than searched.**
pycddlib gives the facets of the cone exactly, and with them the cone is
pointed or it is not, a point is in the cone or a facet it violates is the
separator, and the grading is the one with the smallest largest degree, by an
exact LP. Measured on random cones: the subset search graded 77 of 140 pointed
cones and the facets all 140; on 26 generators in dimension 5 the subset search
gave up on a point outside after twelve seconds, and the facets decided it in a
hundredth. Nothing it returns is believed — each vector is checked by the same
dot products as without it — so it can cost an answer, never make one wrong.
pycddlib ships wheels only for Windows; on Linux and macOS it builds against
cddlib and GMP (`apt install libcdd-dev libgmp-dev`, `brew install cddlib
gmp`). `certo doctor` says which is in use, and so does the certificate's
`backend`.

**A proposed minimal generating set is *decided*, not merely refuted.** Give
`hilbert` a set and certo settles whether it is the minimal generating system
of `S` — the one positive assertion in this command. For a pointed semigroup
that set is unique and is exactly the irreducible non-zero elements, so three
bounded questions settle it: every element is in `S`, every element is
irreducible, and every generator is reachable from the proposed set. The two
inclusions are the equality. `h` is reducible exactly when some generator `a`
has `h − a ∈ S` and `h − a ≠ 0`, which is `k` membership questions one rung
down in the grading — and a reducible element comes back with the
decomposition, because "not irreducible" is a claim.

**Unreachable and undecided are different answers.** A zero in the proposed
set breaks the grading and nothing below it terminates; that is reported as
`None`, never as "does not generate".

**Profiles, and each point's own answer.** `profiles={"q": {"point": [None,
99], "up_to": 10}}` asks for the LEAST value of the free coordinate with the
point in S: every smaller value excluded (each a redone search), the minimum a
membership. The result's `meta["points"]` says `member`, `not_member` or
`undecided` for each point -- the run's status is one word for many questions
-- and the scope says what the semigroup is: COUNTS, a combination of
generator vectors, not a physical object built from them. The search obeys
the time budget and stops as `undecided`, never as "no".

### `certo range`

**Question** — How far can this variable go — the whole interval, not one
point?
**Spec** — `Spec`, with `--var` naming the variable
**Answers** — the exact rational `min` and `max` over the regime, each with the
non-negative combination of hypotheses that yields it
**Certificate** — `variable_range`, **solver-free**: adding fractions
**Not established** — anything about the spec's **claim**, which is never read.
This bounds the variable over the hypotheses — the regime, not the theorem.

`check --hypotheses-only` exhibits a *point*. That answers whether the regime
is inhabited and nothing else, and a user who needed `a <= 1/3` got `a = 0` and
derived the rest by hand.

```
$ certo range examples/variable_range.py --var a
SATISFIABLE  [sat]
  a ranges over [0, 1/3], and that is the whole interval -- not one point of it
  a <= 1/3
    cheb x 1/3
  a >= 0
    a_nonneg x 1
```

The multipliers **are** the proof: `1/3` times the row `3a - 1 <= 0` gives
`a <= 1/3`, and LP duality says no combination gives a tighter one.

**The variables are free.** A regime is not a packing — `a` may be negative,
and a dual derived under `x >= 0` would certify a bound that does not hold. The
dual constraint here is an equality for exactly that reason.

**An unbounded end carries a ray, or it is not established.** `max x` over a
polyhedron is unbounded exactly when the polyhedron is non-empty *and* some
direction `d` has `A d <= 0` with `d[x] > 0`: from any feasible point you may
walk along `d` forever. That `d` travels in the certificate and `verify` walks
it against every row.

Without it, `unbounded` is a word rather than a claim — and that is what it
was until 0.11.2. A payload edited to say `unbounded` verified happily, and
`[0, 1]` came back as `[0, +inf)`: the one end with no evidence attached was
the one end nothing looked at. A certificate issued before 0.11.2 with an
unbounded end does not verify, because it asserts something it never carried
the evidence for.

**An empty regime is its own answer, not an infinite interval.** Over an empty
regime every direction is unbounded, and reading that as *the variable ranges
over everything* is the permissive-looking mistake, so inhabitation is asked
first — and a ray over an empty polyhedron establishes nothing, which is why
both halves are checked.

**A strict binding row leaves the endpoint open**: `a < 1/3` and `a <= 1/3`
have the same supremum and only one contains it.

Linear hypotheses only. A non-linear one is refused by name rather than
dropped, because dropping it would *widen* the range — wrong in the direction
that looks safe.

### `certo covering`

**Question** — On every point of this box where the conditions hold, does one
of these obligations hold?
**Spec** — `CoveringSpec`
**Answers** — the leaves of a partition of the box, each with its reason (an
obligation that keeps its sign on the whole leaf, or a condition negative on
it), the leaves left unresolved, or a point where every condition holds and
every obligation fails
**Certificate** — `conditioned_cover`, **solver-free**: Bernstein coefficients
and the tiling, recomputed
**Not established** — anything outside the box, or for an obligation not
listed. A leaf proved by an obligation is proved on the WHOLE leaf, which is
stronger than needed; an unresolved leaf is listed, and the statement holds
on the others only.

The shape users kept in code of their own: a physical domain (conditions
`g >= 0`, a selector, hypotheses), alternative sufficient obligations (`F > 0`
here, `U >= 0` there), thousands of leaves and their exhaustiveness. certo
halves the box along its widest side until a reason holds or `subdivide` runs
out. The leaves TILE the box -- each inside it, interiors pairwise disjoint,
volumes summing to the box's -- so the closed leaves cover every point,
boundaries included. `leaves=[{...}, ...]`, your own partition, is the
starting cut, checked to tile the box like the rest.

### `certo cycle`

**Question** — Does this parameter depend on itself — and can the loop close at
all?
**Spec** — `CycleSpec`
**Answers** — the chain, the growth class of every step, and the one comparison
that closes it
**Certificate** — `dependency_cycle`, **solver-free**: class arithmetic
**Not established** — that your growth classes are the real ones. That `k`
grows like a tower is what your lemma says; this checks what follows from it.
And a loop this route does not refute comes back *not established*, never
*there is no cycle*.

Three innocent lines, none of which mentions a cycle:

```
k     >= tower(1/delta)        the regularity lemma's bound
rho   <= K / (3 k**2)          what the crude count leaves
delta <= rho                   Chebyshev
```

There is one — `delta -> k -> rho -> delta` — and composing the bounds gives
`delta <= K/(3 tower(1/delta)**2)`, whose right-hand side vanishes faster than
any power of delta.

```
$ certo cycle examples/dependency_cycle.py
PROVED  [unsat]
  the cycle delta -> k -> rho -> delta cannot close: no positive delta survives it
  delta      >= tower      -> tower(u)^1
  k          <= poly ^-2   -> tower(u)^-2
  closes: delta (u^-1) <= rho (tower(u)^-2)
```

**The class is the argument, not a substitute for it.** Finding this by hand
means inventing a stand-in a solver can see — `k >= 1/delta` was the one
actually used — which proves something strictly weaker and leaves the tower
carried in prose.

**Monotonicity is tracked.** `rho <= K/(3k**2)` bounds rho from above only
because the map *decreases* in `k`, and a lower bound on `k` is what is
available. An edge whose available side does not support the direction needed
is **refused by name**: composing it anyway could declare a live regime empty,
which is the one error this must not make.

The ladder is `const < poly(d) < exp < tower`, and `exp` of a *vanishing*
argument is a constant rather than growth — claiming a tier there would close a
loop that does not close.

### `certo solve`

**Question** — What exactly solves this linear system — and if nothing does,
why not?
**Spec** — `LinearSystemSpec`
**Answers** — the solution over ℚ or ℤ, a kernel basis when it is
underdetermined, or an obstruction when there is none
**Certificate** — `linear_system`, **solver-free**: one matrix-vector product
**Not established** — that the solution is **non-negative**, or over ℚ that it
is **integral**. A rational solution to the equations of a packing is not a
packing.

The certificate is almost embarrassing: it is the solution, and checking it is
one product. That is the point. A number from a numerical library is a number
to be *trusted*; `x` with `A` and `b` beside it is a number to be
**multiplied** — and against the system that was *stated*, rather than the one
somebody remembers stating.

**Unsolvable is certified too:** `y` with `y·A = 0` and `y·b ≠ 0`, which is a
row operation the elimination already performed, kept instead of thrown away.

**Underdetermined is not rounded to "a solution".** A particular solution plus
a basis of the kernel says what the solution *set* is. Reporting one point of
an affine subspace as though it were the answer is how a free parameter
disappears from a write-up.

**Over ℤ the Smith normal form decides it**, and "no integer solution" is a
different answer from "no solution". The edge-by-triangle incidence matrix of
`K₄` with `y` all ones gives `(½,½,½,½)` over ℚ and *nothing* over ℤ, blocked
by the last invariant factor.

**Divisibility (0.34).** A `DivisibilitySpec(pieces={name: [elements]},
target=[elements] or {element: k})` builds the incidence matrix for you and
runs `solve` over Q and over Z. "Q yes, Z no" comes with its OBSTRUCTION:
weights on the elements under which every piece totals an integer and the
target does not (`examples/divisibility_triangles.py`: K4's edges by
triangles, 1/2). Negative multiplicities are allowed -- this is the lattice
question; a non-negative decomposition is `cover` or `exists`.

### `certo parametric`

**Question** — I checked it for `p = 5..12`. Does it hold for EVERY `p`?
**Spec** — `ParametricSpec`
**Answers** — a bound proved for the whole family, from one dual
**Certificate** — `parametric_bound`, **solver-free**: expand and read signs
**Not established** — anything below the floor, anything about an integer
optimum, and nothing at all on failure. The shift test is **sufficient and not
necessary**, so a failure means *not established by this route*, never
*false* — and **no certificate is emitted**, because a route that did not work
is not a bound.

For a linear program whose data are polynomials in a parameter, weak duality
is available symbolically: any `y ≥ 0` with `A(p)ᵀy ≥ c(p)` gives
`opt(p) ≤ b(p)·y` for every `p` at once.

```
$ certo parametric examples/parametric_bound.py
PROVED  [unsat]
  for all p >= 10, the optimum is at most 1/6*p^2 + 1/6*p - 2/3
  and that is every value with p >= 10 -- not a sample of them
```

And it is not loose — at `p` = 10, 11, 15, 30 the bound equals the optimum.
**One dual, read off one solved instance at `p = 10`, gives the exact optimum
for every `p` above it.**

certo does not search for `y`. `certo opt` on a single instance hands you one;
what this checks is that the `y` you already have works for the whole family,
and that check is arithmetic: substitute `p = p₀ + u`, expand, read the signs.

`sense="min"` with `≥` rows is the **cover** shape, bounding from below out of
a feasible packing. Two things change and both are forced: a cover's dual is
itself a packing, so a dual entry may be a polynomial; and a threshold in the
value function *is* the dual's feasibility running out. See
[Where parametric came from](CASES.md#where-parametric-came-from).

**Equality rows, free variables, a claim, a primal.** A `"=="` row has a dual
of either sign, so its `y ≥ 0` is not asked; a variable in `free=[...]` must
have its column balance exactly — the residual identically zero. `claim=T`
proves the bound against a target too (`bound ≤ T` with a dual on a
maximisation), and when the shift test cannot show it the bound is still
certified and the verdict is `inconclusive`. `primal={var: x(p)}` in place of
`dual` proves the other direction: every row holds and every non-free `x ≥ 0`,
so a minimisation is at most `c·x(p)` and a maximisation at least; any row
sense is allowed there.

**On a box, with the dual found.** `box={p: (lo, hi)}` claims the bound on a
box and decides every non-negativity by **Bernstein coefficients** there,
exactly — no reparametrisation of a bounded interval into a ray.
`subdivide=d` halves the box up to `d` times where one set of coefficients is
not enough; the certificate records the splits and `verify` recomputes every
leaf. `dual="bernstein"` with `dual_degree=k` has certo **find** a polynomial
dual: its Bernstein coefficients are the unknowns of one exact LP whose
constraints are the residuals' coefficients. See `examples/parametric_box.py`.

**When a box check fails, it says where.** A "not proved" names the column,
its most negative Bernstein coefficient, and what that means. At a **vertex**
the coefficient is the polynomial's value there, so it is negative at that
point and no subdivision will show otherwise: that box needs another dual, a
smaller box or a region. **Inside**, it names the coordinate and the point to
split at. On a ray it names the most negative shifted monomial. The same
record is in `meta["diagnosis"]` for a driver that decides where to cut.

**A box cut by a region.** With `region=[(name, g), ...]` as well, a residual
only has to be non-negative where every `g ≥ 0`. certo writes it as
`Σ λ·g + s`, where the `λ ≥ 0` are constants on the conditions and their
pairwise products, and `s` has non-negative Bernstein coefficients on the
box. The `λ` are found by an exact LP and stored in the leaf, and `verify`
subtracts them and reads the signs. With `dual="bernstein"` the same `λ`
join the dual's own LP, so certo finds a dual that leans on the region. The
multipliers are constants, not polynomials, and a region leaf is not
subdivided. The region is still scope, not something proved, and every
verification repeats it.

**One dual per box.** With `dual="bernstein"` and `subdivide=d`, certo finds a
dual on the box and, where there is none — or it misses the `claim` — halves
the box and finds one on each half, down to `d` levels. The certificate holds
the split tree and one piece per leaf; `verify` recomputes that the leaves tile
the box and verifies every piece on its own leaf. With `claim=T` the statement
of the whole is `opt ≤ T` on the box; where no leaf can reach it, the boxes
that fail are named and nothing is certified.

**Feasible on the whole box: a family of bases** *(0.39)*. `pieces=[...]`
instead of a dual or a primal: each piece a dict with `"basis"` (variables,
and rows whose slack is basic) or `"primal"` (formulas, rational functions
allowed), and optionally `"box"` (default the whole box) and `"region"` (its
frontier conditions). From a basis certo solves the tight rows exactly --
Cramer's rule with Bareiss' fraction-free elimination, one common
denominator -- and checks, piece by piece: `A(t) N(t) = D(t) d(t)` on the
tight rows as a polynomial identity, `D` of one sign on the piece's box, and
`N >= 0` and every slack `>= 0` on the piece's region (Bernstein, with the
region's multipliers). The basis is itself a claim: a column outside it is
zero, a row outside it is tight. The pieces must COVER the box: their boxes
tile it, and pieces sharing a box are told apart by frontiers -- `g >= 0` in
some and `-g >= 0` in the others -- so the cover is a tree of box cuts and
frontier cuts that `verify` walks, and nothing about a frontier has to be
solved. `claim=T` adds the objective at each piece's witness against `T`.
Certificate `parametric_family`, solver-free; `verify --obligation SPEC`
compares the program row by row. `examples/parametric_family.py`.

### `certo atlas`

**Question** — Each box is certified. Does the bound hold on the whole domain
the boxes are meant to cover?
**Spec** — `AtlasSpec`
**Answers** — one statement, `opt ≤ T` (or `≥`) on the domain, or the pieces
that fail and the cells of the domain that no piece covers
**Certificate** — `parametric_atlas`, **solver-free**: every piece verified
again and the covering recomputed
**Not established** — anything on a cell covered only by a `cited` box, which
the statement then rests on. A region is scope, as it is in `parametric`.

    AtlasSpec(domain={"p": (0, 1), "q": (0, 1)},
              region=[("cut", p - q - Fraction(1, 4))],
              claim=1,
              pieces=["out/box1.json", "out/box2.json", "out/box3.json"])

A bound proved box by box has one sentence left over, "so it holds on the
whole domain", and that is where a missing sliver hides. `atlas` checks four
things:
1. every piece verifies;
2. all pieces are about the **same program** (objective, constraints, sense,
   free variables) and prove the **same claim** in the same direction;
3. no piece assumes a region condition the domain does not;
4. the pieces **cover** the domain.

The covering is exact. The domain is split at the pieces' edges until every
cell lies inside one piece, or lies outside the region, which it shows by a
condition whose Bernstein coefficients are all negative on that cell. A cell
that is neither is **named**, with its coordinates. Boxes are closed, so
covered means covered point by point. A cell that only touches the region's
boundary is not excluded: it needs a piece.

Pieces given as paths are **referenced** by path and digest, so an atlas of
two thousand boxes does not carry them all. `verify` finds each piece where
it was recorded, or by name in the working directory, and refuses one whose
digest changed. Pieces given as `ParametricSpec`s are run and embedded. A
shift-test certificate on a ray `p ≥ p0` covers everything above its floors.
`cited=[(box, "source")]` covers boxes by an external result: the statement
is then **relative** to it, and every verification lists them.

**One program, one claim.** Every piece must be certified for the same
program -- objective, constraints, sense, free variables -- and a refusal
names the pieces that differ and in what. The claim is `claim=("<=", T)`, or
`claim=T` with the direction the pieces bound the optimum in; a piece
certified with its OWN bound `B` -- or with no claim at all -- counts where
`T - B >= 0` on its box, which is checked by Bernstein coefficients and
recomputed by `verify` from the piece's own bound. So pieces may prove a
tighter bound than the statement needs, and need not be re-certified with it.

Not yet: **charts**. A domain covered in several coordinate systems needs the
change of coordinates to be part of what is checked, and that is not here.

### `certo nonneg`

**Question** — Is this polynomial >= 0 on a box -- or on the part of it a
region cuts?
**Spec** — `NonnegSpec`
**Answers** — PROVED with the Bernstein certificate, or REFUTED with a point
of the box, inside the region, and the exact negative value there
**Certificate** — `polynomial_nonneg`, **solver-free**: Bernstein
coefficients recomputed on every leaf, or the point evaluated
**Not established** — anything when it is INCONCLUSIVE: the coefficients
stayed negative after `subdivide` halvings and no grid point was negative.
It may still hold; the detail says where to cut.

    NonnegSpec(poly=Fraction(3, 10) - x, box={"x": (0, Fraction(1, 2))},
               region=[("below_root", Fraction(3, 40) - x**2)])

**Reading a certificate** *(0.38)*. `certo.nonneg_leaves(cert)` walks the
tree the way `verify` does and returns every leaf with its exact box, its
degrees and its region multipliers -- or the `shift` multipliers on an open
end, or the point of a refutation. For an auditor that rebuilds the check
outside certo: the format, read once, here.

**The proof's degree** *(0.37)*. `degree=60`, or `{"x": 60}`, runs the
Bernstein test at a degree above the polynomial's: the coefficients enclose
it more tightly, and `(x - 1/2)^2 + 1/100` on `[0, 1]`, inconclusive at its
own degree without halving, is proved at 60. No condition of the region is
dropped for being of higher degree than the polynomial: every condition and
every pairwise product is used, at the largest degree any of them needs, and
the result names both (`meta["bernstein_degrees"]`, `meta["region_terms"]`).

"P >= 0 on a box" used to be disguised as an LP with a zero dual. The region
is also how an ALGEBRAIC endpoint is written exactly: `[0, sqrt(3/40)]` is the
box `[0, 1/2]` with `3/40 - x^2 >= 0`, instead of a rational cut nearby and
two bounds justified by hand. The machinery is the one `parametric` and
`atlas` already use; this is it as a command. A zero that TOUCHES inside the
box -- `x^2` on `[-1, 0.99]` -- keeps a coefficient negative on every cell
around it, so the box is cut at the rational roots of the polynomial and its
derivative, and the cut point is recorded and rechecked.

An open end, `box={"x": (0, None)}`, is a ray, and no Bernstein tree covers
one. There the test is the shift `v -> lo + u`: every coefficient >= 0 after
subtracting non-negative multiples of the region's conditions and of the
ceilings the box does have (`hi - v >= 0`), re-derived by `verify` by
arithmetic. It is sufficient, not necessary -- `(x-1)^2 + 1` on `[0, +inf)`
keeps a negative coefficient -- so what it misses is INCONCLUSIVE, and says
so; from `x >= 1` the same polynomial is shown. `(None, hi)` is refused:
substitute `v -> -v`.

Rays and bounded sides mix in one box, and the ceilings are used:

    R = Poly.var(("R", "x"), "R"); x = Poly.var(("R", "x"), "x")
    NonnegSpec(poly=R * (1 - x + x*x), box={"R": (0, None), "x": (0, 1)})

`meta["method"]` says which test ran -- `bernstein` or `shift` -- for a
client that should not parse it out of the detail.

**A polynomial written with `/`.** `NonnegSpec(clear_denominators=True)` reads
`poly` as `N / D`, proves the SIGN of `D` on the whole box (Bernstein, strict)
and certifies `N` -- or `-N` when `D` is negative there. The orientation, the
denominator and its proof travel in the certificate (`cleared`), and `verify`
redoes both; a `D` that vanishes or changes sign on the box is refused.

*(0.35)* The region's products are named the same whichever order the
conditions were declared in (0.34 refused valid certificates whose names were
out of order; a certificate written then still reads), and a condition's name
may not contain `*`. The run honours `--timeout` inside the Bernstein tensor
and the multipliers' simplex -- 0.34 ran for minutes past it. A CONSTANT needs
no box: its sign is read.

**A witness found elsewhere, checked here** *(0.39)*. Several sessions found
their multipliers with an external LP and rebuilt the certificate by hand.

* `multipliers={"g": "1/2", "g*h": 3, "g*h*k": 1}` -- constants on the
  conditions and their products (up to six factors, named with `*` in any
  order). certo checks each is a known term and `>= 0`, and certifies the
  remainder `poly - sum(lambda * term)` by Bernstein, halving up to
  `subdivide` times. Nothing is searched; what fails is said -- an unknown
  term, a negative multiplier, or a remainder with a negative coefficient
  (`why: negative_coefficient`). CLI `--multipliers JSON`, MCP `multipliers`.
* `witness=` -- an external Bernstein tree or FOREST, or a path to its JSON:
  the shape `nonneg_leaves` writes (`{"leaves": [{"box", "degrees", "region",
  "coefficients"?}]}`), certo's own `{"tree": ...}`, or a `polynomial_nonneg`
  certificate. Bound to THIS obligation first: a polynomial, ring, box or
  region it states must be the spec's, or it is refused naming what differs.
  The leaves must tile the box -- a forest becomes certo's tree by cuts no
  leaf crosses, and an overlap, a gap or a leaf outside is refused -- and
  every leaf is recomputed. Coefficients the witness carries are compared and
  the disagreements counted (`meta["coefficients_disagreeing"]`); certo's
  arithmetic decides. CLI `--witness FILE`, MCP `witness_path`.
* `products=3` -- when the conditions and their pairwise products are not
  enough, products of three (up to `products`) factors of the ACTIVE
  conditions -- those not already `>= 0` on the box -- are built and the
  multipliers looked for again. `verify` builds a product term from the
  conditions themselves. `examples/nonneg_multipliers.py`.

### `certo assign`

**Question** — Items to receivers under capacities: how many can be placed,
and why no more?
**Spec** — `AssignmentSpec`
**Answers** — the largest integral assignment, and a Hall set `U` of
receivers with `cap(U) + |items not confined to U|` equal to its size; with a
`target` out of reach, REFUTED and `U` names the bottleneck
**Certificate** — `assignment`, **solver-free**: each placement checked
against what the item is allowed, each load against its capacity, and the
Hall bound recounted from the data
**Not established** — that the data is your problem: the items, the allowed
receivers and the capacities are the claim's input, and a matrix nobody
wrote is the point -- an exact optimum of a wrong LP is still exact.

    AssignmentSpec(items=PAGES, allowed={page: [hosts it may use]},
                   capacities={host: k}, target=len(PAGES))

Every placed item lands in `U` (at most `cap(U)` of them) or is allowed
somewhere outside it (at most the items not confined to `U`), so no
assignment beats that number, and one that meets it is maximum. `U = {}`
says there are not enough items; `U` = every receiver, not enough capacity;
anything between is a bottleneck, and the detail names it.
`examples/assignment_hall.py`: six pages, five fit, and `{a, b}` is why.

**Physical conflicts** *(0.35)*: `resources={item: [...]}` (a base's
spokes, its ends) makes the question physical -- the items on one receiver
must use pairwise disjoint resources, a matching per host. The flow and its
Hall bound stay (the relaxation, and an upper bound for the physical
question); a PHYSICAL assignment is found beside it and checked. When the
relaxation's optimum repeats a resource the result says so by name -- "the
relaxation's optimum, NOT a physical packing" -- and is PROVED only when the
physical assignment reaches the target, REFUTED when the Hall bound is below
it, and INCONCLUSIVE in between.

**Weights** *(0.41)*: `weights={item: w}` or `{item: {receiver: w}}`, exact,
asks for the BEST assignment and not the largest. `sense="max"` leaves an item
out when that weighs more, unless `complete=True`; `sense="min"` reads the
weights as costs and places every item; `target` is then a total weight. The
certificate, `weighted_assignment`, holds a price per item and per receiver
slot with `item + receiver >= weight` on every allowed pair, so no assignment
weighs more than all the prices together -- and this one weighs exactly that.
When not every item fits and every item must, the answer is REFUTED with the
Hall set of the unweighted question. Weights and `resources` do not combine.
`examples/assignment_weighted.py`.

### `certo closure`

**Question** — A state is excluded when some move is such that, whatever the
response, some choice leads to a state excluded before. Does every target end
up excluded?
**Spec** — `ClosureSpec`
**Answers** — the exclusions, in rounds; or a set of states no move excludes,
with the target in it
**Certificate** — `state_closure`, **solver-free**: the targets and the
initial exclusions rebuilt from the model, every response enumerated again,
and each exclusion made to lean only on EARLIER rounds
**Not established** — that the model is your object. That a graph answers a
move with one of the listed responses, and that a renaming or a reordering
changes nothing about it, is the mathematics that stays with you.

The rule is the one behind Kempe exchanges, reducible configurations and
extensions of a precolouring: a state is a word of colours on the boundary, a
move is two colours, a response pairs the ends the two-coloured paths join,
and a choice is a nonempty set of those paths to switch.

    ClosureSpec(positions=6, colours=3, responses="noncrossing",
                targets="all",
                initial={"extends": {"vertices": VERTICES}, "among": "states"})

| Field | What it says |
|---|---|
| `positions`, `colours` | a state is a word of that length in those colours |
| `responses` | which pairings the hidden part may answer with: `"signed"` (ends of equal colour have opposite `signs`, of different colour the same), `"noncrossing"` (positions in cyclic order), `"any"` |
| `signs`, `blocks` | a side per position; lists of positions whose order does not matter |
| `renaming` | the names of the colours do not matter (default) |
| `targets` | words, digits fixed and lower-case letters free (`"0120aa"`), or `"all"` |
| `initial` | `{"distinct": [positions]}`, `{"words": [...]}`, or `{"extends": {"vertices": [...]}}` -- the colouring extends to that piece, each vertex a list of edges, a position or a name. `"among": "states"` asks it of every state, not only of the targets |
| `rounds` | exclusions found elsewhere, `[["word:ab", ...], ...]` |

A target is a state only if every pair of colours has some response; one that
does not is an error in the model, reported, never an exclusion for lack of
an answer.

`examples/closure_birkhoff.py` is Birkhoff's diamond: 31 boundary colourings,
16 that extend, 15 exclusions in five rounds. `examples/closure_kempe_gap.py`
does NOT close: five states answer every move without leaving the five. That
refutes the rule on this model. It does not say that some object has those
states.

* `--rounds FILE` -- replay exclusions found elsewhere (a certo certificate or
  JSON with `rounds`; MCP `rounds_path`). Rounds that check and do not reach
  every target are INCONCLUSIVE, with the targets left; one that does not
  check is named with the response it fails against.
* `--no-prune` keeps every exclusion found; by default only those the targets
  need stay. The count is not claimed to be the least.
* `--max-states N` -- the search stops there and says so (default 200,000).

**A system in code.** When the model does not fit the fields above, give
`moves(state)`, `respond(state, move)`, `outcomes(state, move, response)` and
optionally `canon(state)`. The certificate then holds the TABLE those
functions wrote. The game on the table is checked in full; that the table
lists every response is assumed, so `verify` answers with degree `relative`
and names the assumption.

**In Lean.** `certo export closure.json --lean` writes a file that imports
nothing: a checker of such games, the theorem that a replay evaluating to
`true` proves the conclusion, the data, and `decide +kernel`. What it leaves
to you is one hypothesis, `Realizable`: the states your objects show are
closed under the symmetries and answer each move with one of the pairings. The
pairings are enumerated inside Lean, never taken from the certificate.

### `certo pin`

**Question** — A cover gives `cp(G) <= X` and an LP gives `cp(G) >= X`: can the
two be ONE certificate that `cp(G) = X`?
**Spec** — `PinSpec`
**Answers** — `cp_r(G) = X` PROVED when the bounds meet; the certified range
`ceil(L) <= cp_r(G) <= X` when they do not
**Certificate** — `pinned_value`, **solver-free**: both halves re-verified,
tied to one edge list, and their numbers compared
**Not established** — for a lower half from your own LP (`opt --round`), that
the LP bounds `cp(G)` from below: `assumption=` states it, and the result is
RELATIVE to it.

    PinSpec(edges=EDGES, max_size=3,
            upper=CoverSpec(universe=EDGES, parts=FANO, cliques=True, max_size=3),
            lower=CliqueLPSpec(edges=EDGES, problem="partition",
                               weight={"constant": 1}, max_size=3))

The tie is the point, and it is the lesson of the 0.20.0 audit: two
certificates each verified on its own say nothing about each other. Here the
cover must be by cliques of order <= r of exactly the payload's edges, and
the LP must count cliques, cover each edge once and allow every piece of
order <= r -- an LP over fewer pieces has a LARGER optimum and bounds
nothing. `examples/pin_fano.py`: the Fano plane gives `cp_3(K_7) = 7`.

### `certo peak`

**Question** — I solved it for `n = 1..40`. Which integer is best for EVERY
`n`?
**Spec** — `PeakSpec`
**Answers** — the integer maximiser and the value there, for the whole family
**Certificate** — `integer_peak`, **solver-free**: expand and read signs
**Not established** — anything for a maximiser with non-integer coefficients,
which is **refused** rather than assumed integral. An argument about a point
that does not exist proves nothing.

A write-up reaches the answer like this: complete the square, observe the
objective is an integer at integer argument, conclude the maximum is the
**floor** of the continuous peak. Every step is right and none is checkable,
because the floor of a parametric expression is not a polynomial — there is
nothing to expand.

Move the origin to the claimed maximiser `x*` instead. For any integer step
`t`, `q(x* + t) − q(x*) = A t² + q'(x*) t`, which for `A < 0` is `≤ 0` for
every non-zero integer `t` **exactly when** `A ≤ q'(x*) ≤ −A`. Two polynomial
inequalities, checked by the same shift `parametric` uses. No floor anywhere.

`x*` is an integer, so the value **is attained**: the certificate says no
integer does better *and* that this integer does that well.

### `certo entry`

**Question** — Where does this first cross the line — and by how little?
**Spec** — `EntrySpec`
**Answers** — the index of the first crossing, the value there, and the two
terms that bracket it
**Certificate** — `first_entry`, **solver-free**: exact rationals
**Not established** — that the sequence is the one you meant. The prefix
carries the values up to the crossing and nothing past it, because nothing
past it is part of the claim.

```
$ certo entry examples/first_entry.py
PROVED  [unsat]
  first crosses 1/2 at index 9, where the value is 3/5 -- and by at most the
  step bound, so inside [1/2, 7/10)
```

### `certo moment`

**Question** — Is the expected number of bad events below one — so one good
object exists?
**Spec** — `MomentSpec`
**Answers** — the expectation, and the mass it leaves over
**Certificate** — `first_moment`, **solver-free**: re-add exact rationals and
compare
**Not established** — that the probabilities describe the experiment you
meant. What is checked is that they *are* probabilities, that the sum is the
sum, and that the comparison holds.

```
$ certo moment examples/first_moment.py
PROVED  [unsat]
  E[X] = 15/32 < 1, so SOME OUTCOME HAS NONE of them: an object avoiding
  every one of these 15 events exists
```

### `certo ratio`

**Question** — Is this fraction inequality true for EVERY `n`, without a
solver?
**Spec** — `RatioSpec`
**Answers** — the cleared numerator and the sign of the denominator
**Certificate** — `ratio_bound`, **solver-free**: cross-multiply, expand, read
signs
**Not established** — anything below the floor. It holds for every parameter
value at or above it and says nothing beneath.

```
$ certo ratio examples/ratio_window.py
PROVED  [unsat]
  for all n >= 2: (n - 2) / (n^2) <= (1) / (n)
  difference: 2*n
```

### `certo family`

**Question** — What is the largest of these ten thousand LPs — and can nothing
beat it?
**Spec** — `FamilySpec`
**Answers** — the winner, its value, and a dual certifying that nothing else
reaches it
**Certificate** — `family_extremum`; verification rebuilds each item's program
from the spec
**Not established** — that the family is the one you meant. Completeness of
`items` is the spec's claim, the way a sweep's domain is.

### `certo exists`

**Question** — Does one exist at all — and if not, can you prove it?
**Spec** — `CoverSpec`
**Answers** — a model, or a DRAT refutation
**Certificate** — `cnf_model` or `drat`, both **solver-free**
**Not established** — anything outside the candidate set you supplied.

```
$ certo exists examples/no_decomposition.py
PROVED  [unsat]
  NO exact cover exists over these 9 candidate parts, for a universe of 15.
  The DRAT refutation says so; it needs no solver to re-check
```

---

**Every clique as a candidate.** "No partition into at most k cliques" is only
as strong as the candidate set; `certo.existence.cliques_of(n, edges)` builds
every clique of the graph -- edges, triangles, K4s, `min_size`/`max_size` to
bound them -- so the refutation is about the graph and not about a list
(`examples/clique_partition.py`: the octahedron needs four cliques).
`triangles_of` is the case of size three.

## Does it hold for every case?

### `certo sweep`

**Question** — Does it hold for every graph on `n` vertices?
**Spec** — `SweepSpec` for graphs, `DomainSpec` for any finite domain
**Answers** — the verdict over the family, **and which of three levels was
established about the predicate**
**Certificate** — `sweep` / `domain_sweep`; solver-freedom depends on the
predicate
**Not established** — the theorem. A finite domain was checked, not every `n`.
And separately: nothing says the predicate answered correctly, unless it
returned certificates.

Those two caveats are independent, and the banner names which level you got:

| Level | What holds | When |
|---|---|---|
| **certified** | every evaluation carries its own certificate; the predicate is not trusted at all | the predicate returns `Outcome(ok, cert=...)` **and** `--cert-all` stores them |
| **reproducible** | the domain, its hash, and a verdict vector: re-running the predicate gives the same answers | a bare `bool` predicate — the common case |
| **recorded** | only the domain and its hash | the spec is gone, moved, or was never stamped |

A green banner over eleven thousand unchecked booleans is where the old
phrasing did the most damage: there is no counterexample to go and look at.

**Certified in one line, for a clique partition.** A predicate whose YES is
"these vertex sets split the edges into at most `k` cliques" returns

    return Outcome.clique_partition(g, parts, at_most=k)

and `cover` checks it. The certificate travels with the item, and `verify`
checks that each stored cover is a cover of **its own** graph's edges, so a
partition filed under the wrong graph fails. A partition that does not work
(a part that is not a clique, a missed edge, too many parts) makes that item
**inconclusive**, not a counterexample: another partition might work, and a
partition refutes nothing. With `--cert-all` every YES keeps its certificate,
and the sweep reaches the **certified** level.

`--witnesses` decomposes the counterexamples into orbits under a symmetry you
declare. `--collect` measures instead of refuting, in exact rationals.
`--n-range 3..8 --stop-on-first` gives one sub-certificate per size plus the
claim that nothing failed below the first failure, and names the sizes where
the family is **empty** — where the statement holds only by vacuity; `verify`
recomputes that list. `lint` also looks at n = 0, 1, 2 below the swept size.
Full treatment in
[What a sweep establishes](CASES.md#what-a-sweep-establishes).

### `certo cases`

**Question** — For every item of a finite domain / is this CNF unsat?
**Spec** — `CNFSpec`, or `DomainSpec`
**Answers** — satisfiability, with a **DRAT proof** when unsatisfiable
**Certificate** — `drat`, **solver-free**: RUP/RAT checking
**Not established** — the theorem. It settles the **finite case**.

The built-in CDCL is Python and slow. It exists because pysat's proof logging
does not work on Windows, and without a proof there is no certificate. For
large instances: `certo cases spec.py --solver-binary /path/to/cadical`.

You do not have to trust that CDCL. A malformed proof is rejected by the DRUP
checker and you get `ERROR`, not `PROVED`. **The checker audits the solver.**

*(0.37)* The checker watches two literals per clause and goes BACKWARDS: it
replays the proof to the contradiction, marks the clauses that contradiction
rests on, and checks only those lemmas, last first -- what drat-trim does.
The CDCL halves its learnt clauses past 2000 conflicts and writes each
deletion into the proof. The pigeonhole proof of 9 pigeons in 8 holes, which
0.36 could not check in ten minutes, is now solved in about one minute and
checked in about one and a half. A
proof line that does not end in `0` is refused as truncated.

*(0.38)* A run the clock stopped is `timeout`, not `resource_exhausted`
(that is a conflict budget), and says what to try: a SAT binary
(`--solver-binary`), a smaller obligation, a symmetry quotient first.

When the solver answers UNSAT but the check runs out of time, the result is
`INCONCLUSIVE` with outcome `UNCHECKED`, and the certificate is **kept**: the
detail says how long would finish it, at the rate measured, and `certo verify
CERT --timeout-ms N` decides. 0.36 answered `error` and kept nothing.

### `certo shrink`

**Question** — My counterexample is huge — what is the real one?
**Spec** — `SweepSpec` or `DomainSpec`, with a `reduce`
**Answers** — a minimal witness, with the descent recorded
**Certificate** — `shrink_graph` / `mus`; needs the spec module
**Not established** — minimum-ness. It gives a **1-minimal**, not minimum,
counterexample.

It has to know what "one step smaller" means. The shapes that keep coming back
have names:

| `reduce=` | Does |
|---|---|
| `"auto"` | picks from the item's type, or **refuses** |
| `"sets"` | drop one element |
| `"sequences"` | drop one element of a list or tuple |
| `"decrement"` | lower one integer coordinate by one |
| `"graphs"` | delete one vertex |
| `"masks"` | clear one set bit |
| a callable | whatever you wrote — untouched |

`auto` treats a tuple of integers as a **parameter point**, not a collection:
`(3, 1)` reduces to `(2, 1)` and `(3, 0)`, not to `(1,)` and `(3,)`. And it
refuses on a type it does not recognise rather than inventing something — a
witness that is minimal for the wrong relation looks exactly like one that is
minimal for the right one.

The trace records the **index** taken into `reduce()` at each step, not just
the resulting id, which is what lets verification replay the exact descent
instead of re-running the search.

### `certo sweep --witnesses`

**Question** — A thousand failures — how many objects is that?
**Spec** — `SweepSpec` or `DomainSpec` with `canonicalize=` or `labelling=`
**Answers** — the orbits of the counterexamples, and one minimal witness per
orbit
**Certificate** — `sweep` carrying the orbit decomposition
**Not established** — that two items sharing a canonical form really are in
the same orbit, when you pass `canonicalize`. That is the spec's claim.
Passing `labelling` instead moves it to the checked side.

A sweep reporting 1,400 counterexamples where there are four structural ones
has not told you four things and buried them — it has told you one thing 1,400
times and left the reading to you.

```
$ certo sweep examples/sweep_orbits.py
REFUTED  [sat]
  REFUTED: 10 counterexamples out of 64 examined -- 10 labelled, 3 up to symmetry
  orbits (of the counterexamples):
    (1,2,3)   x6   (1,2,3), (1,3,2), (2,1,3)
    (1,1,4)   x3   (1,1,4), (1,4,1), (4,1,1)
    (2,2,2)   x1   (2,2,2)
```

Nothing here knows what the group is, and it does not need to — it needs to
know when two items are equal. The representative is the one with the smallest
id: arbitrary, but **deterministic**, so two runs never produce certificates
that look contradictory while saying the same thing.

The honest line, and the alternative that moves it, are in
[Orbits you can check](CASES.md#orbits-you-can-check).

### `certo enum`

**Question** — Which graphs on `n` vertices are there, up to isomorphism?
**Spec** — `SweepSpec`, or flags
**Answers** — the canonical list and its hash
**Certificate** — `graph_set`, **solver-free**
**Not established** — **completeness**. The certificate verifies
non-isomorphism and the filters, not that the family is all of them.

`filters` accepts callables alongside the named ones. The counts stay separate
(`enumerated` before filtering, `in_family` after), and `verify` says plainly
that a programmable filter cannot be re-checked from the certificate alone,
because it lives in the spec.

---

## Algebra, numbers and structures

### `certo ideal`

**Question** — Do these polynomial equations have a solution?
**Spec** — `IdealSpec`
**Answers** — the Gröbner cofactors showing `1 ∈ I`, or certifying
`f = Σ hᵢgᵢ`
**Certificate** — `ideal`, **solver-free**: expand a product and compare
coefficients
**Not established** — anything about **real** roots. The field is ℂ. `1 ∈ I`
refutes solutions over ℂ, hence over ℝ, ℚ and ℤ; the converse does not hold.

```
$ certo ideal examples/ideal_inconsistent.py
PROVED  [unsat]
  the system has NO common solution: 1 is in the ideal, and the cofactors prove it
  cofactors:
    g0 * (2/7)
    g1 * (2/7*y - 3/7)
    g2 * (-2/7*x - 3/7)
```

Multiply that out and you get `1`. That is the whole proof. Finding the
cofactors is a Gröbner basis computation; a library that merely says "yes,
it's in the ideal" leaves you with nothing but its word.

**It decides.** Gröbner basis membership is decidable, so a negative answer is
`REFUTED`, not `unknown_solver`. That is rare in this tool and worth using:
`prove` on a system of polynomial equalities can grind where this answers.

**Cofactors you already have** go in the spec, `IdealSpec(cofactors=[...])`,
one per equation (0 where unused): certo expands the combination -- the
check `verify` makes -- and runs no search; a wrong cofactor comes back with
its residue (`examples/ideal_supplied.py`). **`--eliminate-linear`** (or
`eliminate_linear=True`) substitutes every definition with a non-zero
RATIONAL pivot first, solves the smaller system, and puts the cofactors back
on the ORIGINAL equations; each substitution is recorded and replayed by
`verify`, which refuses an edited one. **`nonzero=[...]`** declares the
denominators cleared to reach the polynomials: the identity holds where they
do not vanish, the degree is `relative`, and `status` lists them as owed.
**`--progress`** prints, at most once a second, the pairs done and pending,
the basis size and the largest term count -- never an expression.

**Denominators, cleared and recorded.** `--clear-denominators` (or
`IdealSpec(clear_denominators=True)`) reads an equation or claim written with
`/` as a fraction `N / D` and certifies `N`: exact wherever `D` does not
vanish, which is exactly what the certificate says. Every non-constant `D` is
added to `nonzero` and recorded in `cleared` with the equation it came from;
`verify` refuses a cleared denominator missing from the assumptions, and the
degree is `relative`. Nothing is cancelled, so no factor is divided away
unseen. Without the flag a division by a variable is refused, and the message
says how to ask for this.

### `certo eliminate`

**Question** — Get rid of `t` and tell me the condition on `s`
**Spec** — `EliminateSpec`
**Answers** — the resultant, with the Bézout identity `Res = A·f + B·g`
attached
**Certificate** — `resultant`, **solver-free**: expand two products and
subtract
**Not established** — sufficiency over ℝ. `Res = 0` is **necessary** for a
common root over any field, **sufficient** over an algebraically closed one,
and only where the leading coefficients do not both vanish. `verify` names
that locus specifically.

```
$ certo eliminate examples/eliminate_parameter.py
SATISFIABLE  [sat]
  eliminated t. A common root exists only where this vanishes: -4*s^3 + 1
```

That example is chosen so you can check it by hand: substitute `t² = s` into
`t³ + st + 1` to get `2st + 1`, so `t = −1/(2s)`, and back into `t² = s` gives
`4s³ = 1`.

Computing a resultant is a determinant over a polynomial ring; checking one is
expanding two products. The determinant is Bareiss — fraction-free, where every
division is a polynomial division whose remainder is **asserted to be zero**
rather than assumed.

A non-zero constant resultant is a refutation, conclusive in the strong
direction and costing one determinant.

**Two definitions of the same quantity are this question.** A first moment
fixing `A m = P6 t^4` and a second fixing `A^2 m = P11 t^6` are two equations
for one `A`, and whether they agree is the resultant of the pair in `A`:

```
$ certo eliminate examples/overdetermined.py
  eliminated A. A common root exists only where this vanishes:
  m*P6^2*t^8 - m^2*P11*t^6
```

which factors as `m t^6 (P6^2 t^2 - m P11)`, so away from the degenerate cases
the compatibility condition is `P6^2 / P11 = m / t^2` -- the identity a
doubling argument produces, recovered rather than assumed. An incompatibility
found this way is found now, not when the formalisation refuses to close.

**Exactly two polynomials**, because that is what a resultant is. Iterating
pairwise over a larger system introduces extraneous factors that nothing here
could certify away; three definitions of one quantity is an ideal membership
question, and `ideal` is the command for it.

### `certo sos`

**Question** — Is this polynomial non-negative everywhere?
**Spec** — `SOSSpec`
**Answers** — exact rational squares
**Certificate** — `sos`, **solver-free**: expand a product
**Not established** — negativity, ever. From degree 4 in 3 variables there are
non-negative polynomials that are not sums of squares — Motzkin's is the
standard one — and `certo sos` comes back `unknown_solver` on it, never "the
polynomial goes negative".

The pipeline: write `p = zᵀGz` (a linear condition on `G`), find a numeric `G`,
round it, **project back onto the subspace exactly in `Fraction`**, then do an
exact LDLᵀ. If every pivot is non-negative the decomposition *is* the sum of
squares.

**The numeric search is Clarabel when it is installed**, an interior-point SDP
solve that maximises the smallest eigenvalue of `G`; without it, alternating
projections onto the subspace and the PSD cone. The difference is where the
point lands. Projections stop on the *boundary* of the PSD cone, eigenvalues
clipped to exactly zero, and rounding a boundary point breaks semidefiniteness.
An interior point leaves room to round. On thirty random sums of squares, two to
four variables and degree four to six, projections certified **6** and Clarabel
**26**, mostly with denominator 1. Both are tried, best first, so installing
Clarabel can only add certificates. Clarabel ships in `certo[numerics]`.

It does not help a polynomial that is a sum of squares only through *singular*
Gram matrices: there is no interior to find. That is the case of **every
inequality with an equality case**, and it matters less than it sounds — the
seven tight ones measured (AM-GM in two, three and four variables, Lagrange, a
sextic) all certify, because their Gram matrices are rational with small
entries. What still fails is a sum of *few* squares with *generic*
coefficients. Facial reduction was tried and measured and is **not** the cure:
the minimal face is spanned by algebraic common zeros and is not rational. The
rational certificate lives on a lower-rank sub-face; finding it is open.
The floats were the search; they never reach the certificate.

For degree 2, `farkas --nonlinear` is cheaper and gets there first.

### `certo number`

**Question** — Is this integer prime?
**Spec** — `NumberSpec`, or `--n`
**Answers** — a Pratt certificate, or a factorisation with `--question factor`
**Certificate** — `number`, **solver-free**: modular exponentiation
**Not established** — nothing beyond primality of what you asked about.

`n.is_prime()` is true, fast and uncitable. A Pratt certificate is the same
fact with the evidence attached: `n` is prime exactly when some `a` generates
`(ℤ/n)*`, and those prime factors of `n−1` need certificates too, so the thing
is a **tree** recursing down to 2.

Three details that separate a certificate from a test:

* **The factor list must be complete.** Missing one prime factor of `n−1`
  would let a composite through, so `verify` checks the factors multiply back
  to `n−1` before it looks at the witness.
* **Carmichael numbers.** 561 passes the Fermat condition for most bases; the
  order condition catches it, and `certo number --n 561` comes back `REFUTED`
  with no certificate.
* **The witness is reproducible.** Small bases are tried in order rather than
  randomly, so the same `n` gives the same certificate — and the same digest —
  on every machine.

### `certo cover`

**Question** — Is this really a clique partition, and how large?
**Spec** — `CoverSpec`
**Answers** — every part checked to be a clique, every element counted exactly
once, and with `--optimize --prove-optimal`, how far that is from the minimum
**Certificate** — `exact_cover`, **solver-free**: counting
**Not established** — minimality, unless you ask for it. A cover certificate
is an **upper bound**.

That last line cost somebody real work: a user read one as an optimum,
reported a construction of 780 parts where the obvious one uses about 41, and
called the difference a property of the graph rather than a fact about their
construction. Nothing in the certificate was wrong; the missing half was the
lower bound.

```
$ certo cover examples/cover_optimize.py --optimize --prove-optimal
  and how close that is to the minimum:
    your cover      21 parts   (an UPPER bound, certified above)
    relaxation      7   (a LOWER bound, exact rational dual -- fractional,
                         so not a cover you can build)
    integer optimum 7   (PROVED by branch and bound)
```

Three numbers, three statuses, and the labels travel with them.
`CoverSpec(candidates=...)` is **required** for this and refused rather than
guessed: a cover is only minimal relative to what you were willing to use.

Three ways it goes wrong, reported as three different things:

| What is wrong | What comes back |
|---|---|
| a part is not a clique | **inconclusive**, with the offending pairs named — that is a statement about the graph, not about the cover, and no certificate is written |
| an edge is covered twice | **REFUTED**, naming the edges, and pointing out that `exact=False` would make the same data a valid cover |
| an edge is covered zero times | **REFUTED**, naming the edges |

Finding a minimum clique partition is NP-hard and deliberately not what this
does. Bring your own, from whatever found it.

**A change of a partition you received** is certified as a change, not only
by its result. `CoverSpec(..., repair={"before": {owner: part}, "withdraw":
[...], "insert": {owner: part}, "frozen": [...], "new": [...], "balance":
k})`: the withdrawn owners exist and are withdrawn once, no frozen owner is
touched, the inserted pieces cover EXACTLY what was freed (plus what is
declared new), the balance is the declared one, and the final cover is valid.
A final cover can be valid and the change still refused -- a frozen owner
replaced, or a piece taking an edge of an owner that was not withdrawn just
because the edge is in the graph. On K4, `abc, ad, bd, cd -> abd, ac, bc, cd`
is refused with `abc` frozen and accepted with `cd` frozen; `verify`
re-derives the whole change from the certificate.

`repair=` is a dict for one change or a LIST for a sequence: the first step
carries `before`, each later one starts from the partition the previous left
(owners as they were renamed there), and an owner frozen at any step stays
frozen for every later one -- a freeze for one step only is another contract.
A refused change is REFUTED with a `repair_refusal` certificate: the detail
names the step, the edge and the owner (`cover.repair.takes_other`), or the
balance (`cover.repair.balance`), and `meta.repair_problems` lists the keys --
a rejection of THIS data, not a proof that no change would do.

---

**`--minimum`: the optimum, not a bound.** With `candidates` (cliques from
`cliques_of`, say), `cover --minimum` proves the MINIMUM number of candidates
partitioning the universe (covering it, with `exact=False`) by a recurrence
over masks -- the lowest element left must be in some chosen part, so
branching on its candidates loses nothing. The `recurrence_table`
certificate holds every state the recurrence reached, each with its value and
choice, and `verify` checks each against its children: optimality and
exhaustiveness, solver-free (`examples/clique_partition_minimum.py`: the
octahedron needs four cliques). Up to 62 elements; `--max-states` bounds the
table.

**A refused cover is sealed too** *(0.41)*. Parts that miss, repeat or invent
an element return a `cover_refusal` certificate: the same data and the
elements at fault, counted again by `verify`
(`examples/cover_refused.py`). In a sequence of repairs `max_size` bounds the
FINAL partition; with `max_size_each_step=True` it also bounds the one
received and the one each step leaves, and the step that breaks it is named.

**A refused repair is sealed.** A repair that is not admissible returns a
`repair_refusal` certificate -- the change, the step that fails and why -- and
`verify` re-runs the same check and requires the same refusal
(`examples/repair_refused.py`).

`cover --minimum` also states the LP relaxation's bound beside the minimum,
and the gap between them: the exact cover number and what a fractional
argument reaches, in one output.

**Past the recurrence: SAT with a proof.** `cover --minimum --sat` -- taken by
itself past 62 elements -- and `cover --maximum` (a packing: the most pairwise
disjoint candidates; a hypergraph MATCHING) find the optimum by SAT (pysat
proposes, when installed) and return a `sat_optimum`: the chosen candidates,
counted, and a DRUP proof refuting certo's own encoding of one part fewer (one
more, for a packing), re-encoded and checked by `verify` without a solver
(`examples/triangle_cover_sat.py`). A `HypergraphSpec` runs here as a packing
(matching) or a cover (transversal), and `exists --max-parts k` takes a
transversal: tau > k by DRAT.

**The same from the API.** `certo.api.run("cover", spec, maximum=True)`,
`minimum=True` and `sat=True` are `--maximum`, `--minimum` and `--sat`, and a
`HypergraphSpec` is read by the command it runs under: under `cover` a
matching is a packing and a transversal a cover, under `exists` a transversal
is a cover, elsewhere it is its 0-1 program. Until 0.31 the API turned every
hypergraph into its program first, and `cover` refused it.

**A packing by table (0.33).** `cover --maximum` up to 62 elements is the
packing recurrence over masks -- `g(M) = max(g(M - e), 1 + g(M - C))`, the
lowest element unused or in exactly one chosen candidate -- its whole table
the certificate, solver-free (`recurrence_table` with `problem: packing`,
`examples/packing_table.py`). `--sat`, or more than 62 elements, takes the SAT
route with a DRUP proof, as before.

## Build it, assemble it, keep it

### `certo synth`

**Question** — Does an object with these properties exist?
**Spec** — `SynthSpec`
**Answers** — the object, plus the counterexamples that forced it; or that
none exists
**Certificate** — `cegis` for an object, `cegis_none` for none; both re-solve
**Not established** — a theorem. `synth` searches a **bounded** domain, the
banner says `CANDIDATE SYNTHESISED -- BOUNDED search`, and that is a discovery.

**A negative is certified too** (`examples/synth_none.py`). When no
implementation is left, the certificate holds the implementation's
constraints with the contract instantiated at each counterexample -- an
implication per input, helpers fresh each time -- and `verify` re-solves them
as unsatisfiable. Each instance only specialises the contract, so "none
exists" holds for the spec's whole input domain. The scope line says over
which implementations and inputs.

`--prove-candidate` chains the general statement onto it:

```
$ certo synth examples/synth_prove_identity.py --prove-candidate
CANDIDATE SYNTHESISED -- BOUNDED search  [sat]
    A = 2
    B = -2
UNIVERSAL SYMBOLIC PROOF: PASS  [unsat]
```

The combined certificate carries both halves and `verify` checks each
separately, because they say different things. The spec has to **declare**
what the general statement is, because it is not derivable: it usually changes
the domain *and the sort*. The search runs over bounded integers and the proof
over the reals, which is where polynomial arithmetic is decidable.

**What the search is about.** `SynthSpec(scope={"model": ..., "relaxed":
[...], "counterexamples": "realisable" | "relaxation"})` says it with the
result: what the formulas model, what they over-approximate, and whether a
counterexample is a real object. It travels in the certificate; `verify` and
the scope line repeat it, and a `cegis_none` over a relaxation says that "no
candidate" refutes the RELAXED contract, not the object. A found object is
checked with a solver (`with_solver`), never `solver_free`. The `on_round`
callback now also receives the ACCEPTED round (`"accepted": True`,
`"counterexample": None`), so it is called `iterations` times; `--trace`
prints it.

**Counterexamples against the real domain** *(0.38)*. When `behavior` relaxes
the problem, `SynthSpec(original=predicate)` -- over the input variables --
has every counterexample evaluated against it: `meta
["counterexamples_in_original"]` counts those inside, outside and undecided,
and the result says when some lie outside (they refute the relaxation only).
Read, not certified: it is not in the certificate.

**Which obligation, and the best candidate.** `correctness={"access": ...,
"payment": ...}` is one contract with named parts, and each counterexample in
the trace says which it `breaks`. `minimize=expr` (or `maximize`), an integer
expression over the implementation variables, keeps asking for a better
candidate until none exists: `synth_optimum` carries the candidate that
attains the value and the refuted search for a better one, both verified and
tied to the same contract -- optimal within the template and its bounded
domain, which the scope repeats.

**Functions, and the counterexamples that decide (0.34).** A template
(`certo.templates.polynomial(name, vars, degree, lo, hi)` or
`combination(name, terms, ...)`) passed as `SynthSpec(templates=[...])` makes
the found object a FUNCTION: its coefficients are implementation variables,
and the result names it (`meta["functions"]`), optimised with `minimize` and
proved unbounded with `--prove-candidate` (`examples/synth_template.py`).
When no candidate exists -- or nothing better than the optimum -- the
certificate names a MINIMAL set of decisive counterexamples ("these inputs
force it"), and `verify` checks that it alone leaves no candidate and that
none of it can be dropped. `--prove-candidate` now works after `minimize` and
`maximize` too.

**Two scales, named** *(0.35.1; the top level changed in 0.40, below)*. In
an optimised synthesis `iterations`, `counterexamples` and `trace` were the
search that FOUND the optimum, and `rounds` is every search together. Both are now typed:
`last_candidate` (that search) and `optimization` (`total_rounds`,
`improvements`, `path`, every search, and `better_value_refutation`, the
search that found nothing better).

**A domain verifier: the real problem, as a program** *(0.39)*.
`SynthSpec(domain_verifier=fn, domain_verifier_version="...")`: `fn` is
called on every candidate the MODEL accepts, with `{impl name: value}` (int,
Fraction, bool), and answers valid (`True`, `None`, `{"valid": True}`) or
invalid (`False`, or `{"valid": False, "counterexample": {...}, "reason":
...}`). A rejected candidate is excluded and the search goes on; a
counterexample given is learnt as well. Every call's input hash, result hash
and the verifier's version join the trace (`meta["domain_verifier"]`). Found:
the `cegis` certificate records the last call, and `verify` says it was not
re-run. None: the `cegis_none` refutation carries the rejected candidates as
exclusions, so it is RELATIVE to the verifier's answers -- and says so. A
verifier that raises is inconclusive, never a refutation.
`examples/synth_domain_verifier.py`.

**Helpers without quantifiers** *(0.40)*. A counterexample is an input NO
helper value saves -- `exists x . forall h . not correctness`, a quantified
query, and z3 answered `incomplete quantifiers` or `canceled` on domains of a
few values. When the helpers appear only in the correctness, the search now
asks plain queries instead: an input no KNOWN helper value saves, then -- that
input fixed -- a helper value that saves it; none is a real counterexample,
one joins the witnesses and the loop asks again. The quantified query stays
as the fallback after 64 tries (`meta["helper_search"]` says how many
witnesses, and whether it fell back). The witnesses are the STRATEGY, and the
`cegis` certificate keeps them (`helper_witnesses`): `verify` checks that
every input is saved by one of them with one quantifier-free query, which
repeats the same way under load, and falls back to the quantified check when
they do not close. A witness must assign exactly the declared helpers.
`examples/synth_helpers.py`.

**What the result says about itself** *(0.40)*. A candidate whose domain is
EMPTY meets every contract: the headline says `VACUOUS`, the payload carries
`vacuous`, and `verify` warns whatever it claims. `meta["input_domain"]` says
which inputs the domain leaves unbounded; when some are, the result reads
"works on every input of the domain" -- the check covered all of them, and
only the template was bounded. An inconclusive synthesis says WHERE it
stopped (`meta["stalled"]`: the step -- candidate, counterexample, helpers,
quantified, domain verifier, rounds, clock -- with z3's reason, the round,
the sizes, the rlimit spent and the candidate it was examining), and
`phases_ms` splits the search by step. In an optimised synthesis
`iterations`, `counterexamples` and `trace` are now EVERY search together
(each trace row says which); `last_candidate` keeps the search that found
the optimum, and `better_value_refutation` the inputs that block a better
value, with the decisive few. `scope` takes a free-text `note`;
`counterexamples` stays `SynthSpec.CE_REALISABLE` or `CE_RELAXATION`.

### `certo compose`

**Question** — How do I assemble my lemmas into one proof?
**Spec** — `ProofSpec`
**Answers** — the theorem, with every lemma either **linked** or named as a
**bridge**
**Certificate** — `proof`; re-solves
**Not established** — any bridge. A bridge is asserted, not derived, and it is
reported by name **every single time the proof is verified**.

A lemma given by `proves=` is discharged and **linked**: what its certificate
really closes *entails* the statement handed to the final step. A lemma proved
for `x ≥ 1` and declared as `x ≥ 2` is refused by name, at the point of
assembly, and nothing is emitted.

A lemma given by `certificate=` is a **bridge**. A DRAT proof talks about
propositional variables called `e0_1`; it does not talk about a Ramsey number.
The step from "this encoding is unsatisfiable" to "R(3,3) ≤ 6" is the
encoding's *meaning*, and no checker can confirm it. So bridges are not
refused — they are made visible.

```
$ certo verify out/proof.json
  [ok] the final step uses only the lemmas and the theorem's own hypotheses
  [ok] nothing entered the proof undeclared
  WARNING: BRIDGE: upper is asserted, not derived -- the DRAT proof closes...
  WARNING: lemmas the theorem does not need: spare
```

The bridge is in the author's head either way. The difference is whether the
reader can see it and weigh it.

"NOT needed" comes from the final step's own unsat core, not from a guess.
Expect it to catch more than you think: over linear real arithmetic Z3
rederives most auxiliary lemmas by itself, and the ones that survive as
*needed* are precisely those carrying something the theory cannot reach.

Two *derived* lemmas can never contradict each other — both are true. Only
**bridges** can, and two bridges that clash make the whole theorem vacuous,
which is reported by name.

**A lemma certo cannot recompute** — a section of a paper, a result proved in
another tool — is `p.cite("sec16", states=G <= b*s, source="Section 16 of …")`.
It enters the final step like any lemma, and the theorem is then true
**relative** to it: the verdict says so, and every `verify` lists each cited
lemma with its source and says whether the final step actually used it. A
citation needs a source, and cannot carry a certificate of its own — if there
is one, it is a `lemma(..., certificate=...)`.

**A stored certificate is linked when certo can read what it states.** A
`lemma(..., certificate=...)` was always a bridge; now, when the certificate
is a `farkas`, an `unsat_core` or a `polynomial_nonneg`, the lemma's negation
is checked to entail what the certificate refutes, and a lemma that links is
DERIVED. For `polynomial_nonneg` what it states is the box (no ceiling on an
open end), the region and `poly >= 0`: a certificate on `[0, 1]` links to a
lemma about `[0, 1]`, not to one about `x >= 0`, and not to another
polynomial. `lemma(..., proves=NonnegSpec(...))` discharges it in place.
What does not link stays a bridge, as before.

**A proof by cases** names its cases: `p.case("small", when=n <= 10,
proves=...)`, one per branch. `compose` proves the cases EXHAUST the
hypotheses -- `hypotheses -> when_1 or ... or when_k` -- as a certificate of
its own, and `verify` checks that it is about these cases and these
hypotheses. A gap between the cases refuses the proof with the instance that
falls in it.

**Prerequisites, and a chain that is not closed.** `p.pending("access",
states=..., why="...")` declares a step the chain needs and nobody has proved;
`p.lemma("payment", ..., needs=["access"])` says payment means nothing before
access. A payment proved on its own stays proved. A theorem that rests on a
pending step -- directly, or as a prerequisite of a lemma it uses, at any
depth -- is reported **NOT CLOSED**, with the chain (`not_closed` in the
certificate, recomputed by `verify`), the card lists it as pending, and
`status` counts it as resting on pending.

**Contracts across a construction** *(0.35)*. `compose` also takes a
`ConstructionSpec`: graphs and resources under stable names, and steps --
`lift`, `catalogue`, `credit`, `hosting`, `glue`, `certificate`, `cegis`,
`charts`, `substitution` -- each checked from the data, in order, each able
to use what an earlier one established. One `construction` certificate,
re-derived by `verify` without calling any constructor; embedded certificates
travel inside it. The fields are in SPECS.md; the vertical example:

```
$ certo compose examples/construction_split.json
PROVED  [unsat]
  CONSTRUCTION HOLDS: 7 steps (catalogue, cegis, certificate, credit, hosting, lift) ...
  [ok] split_catalogue catalogue    complete
  [ok] lift_t         lift         complete
  [ok] lift_s         lift         complete
  [ok] hosting        hosting      complete
  [ok] credit         credit       complete
  [ok] releases       certificate  with_solver
  [ok] releases_exist cegis        with_solver
```

A failing step names its first failed check -- "shares an edge with the
child's packing: b-c", "1 extension(s) missing: R3_0+[0, 1, 2]", "the
probabilities sum to 7/8, not 1" -- and nothing is written.

### `certo verify`

**Question** — Is this stored certificate still good?
**Spec** — none; it takes a certificate path
**Answers** — every check, passed or failed, plus **the warnings repeated**
**Certificate** — none
**Not established** — that the spec still matches. If the file changed since
the certificate was issued, `verify` accepts the certificate and warns: it is
still valid on its own, but it no longer corresponds to what is there now.

The warnings are the part that ages well. A vacuous proof keeps saying it is
vacuous; a sweep keeps saying what it did not certify; a multiplicity keeps
naming its lattice. Months later, on the artefact alone.

Every report ends with its **degree of checking**, one word instead of one
`ok`: `complete` (every step re-derived by certo's exact arithmetic),
`with_solver` (re-derived by asking a solver again), `relative` (valid, and
resting on bridges, cited results or a declared symmetry, listed), `partial`
(part of it not re-derived -- a spec that could not be replayed, a predicate
nothing certified -- listed). `--json` carries `degree`, `partial` and
`assumed`. For a counterexample, `verify` also prints what each formula does
at its point, exactly; for a core, which hypotheses it used and which it did
not; for a Farkas certificate, the combination as an identity; for an LP
dual, which rows are tight and what each is worth, and `--md` gives that as a table to paste into a
proof. `--tamper` adds the STRUCTURAL forgeries -- emptied and shortened
lists, out-of-range indices, swapped sub-certificates, one value rewritten
everywhere -- which is how the 0.22 fixes were found.

**The card.** After the checks, `verify` prints what the result IS: its kind
and degree, the role and link of the chain it belongs to, its scope, the
hypotheses used and how many are cited, what it is PENDING on ("NOT
established here"), and its provenance -- producing and verifying versions,
schema, id. Role, link and pending are declared by the spec
(`s.role("consumer").link("step 3").pending("CP7")`, or
`certo.card.declare(spec, ...)`, or `"card": {...}` in a JSON spec), carried in
the payload as the optional field `card` -- so they count in the digest -- and
labelled DECLARED: nothing about them is checked. `verify --json`, the MCP
`verify` and `api` carry the whole card, interpreter and package path
included. Roles: `consumer`, `existence`, `refutation`, `finite_check`.

**About THIS obligation.** `verify CERT --obligation SPEC` adds one check: the
certificate is about the obligation the spec states, read the way the engine
reads it (`certo.obligation.same_obligation(cert, spec)` in the API). For an
ideal, a nonneg, a sum of squares, a cover, a CNF, an LP, a synthesis
(`cegis`, `cegis_none`, `synth_optimum`, `synth_proved`), a ratio, a
resultant, an integer peak, a step between bounds and a parametric bound
*(0.35.1)* the certificate carries the whole obligation and both sides get a
canonical **fingerprint**
(`certo.obligation.fingerprint`, and `obligation` in `verify --json`); for a
proof by `prove`, which keeps only the hypotheses it used, each one is
compared by name, with the claim. A valid certificate of `0 = 0` standing in
for your claim is reported as such, the differences named, and `verify`
exits 1.

**What kind of evidence.** Every result, the card and `status` say what the
certificate IS: a proof, a refutation, an identity, a sign on a domain, a
counterexample, a witness, a FEASIBLE object (a bound, not the optimum), an
LP optimum, an optimum, a relaxation bound, a finite check, a synthesis, a
composition ... (`evidence` in the JSON and the MCP).

**Does it prove MY claim?** *(0.37)* `verify CERT --obligation SPEC --expect
sign --complete` answers in one line, and as `claim` in `verify --json` and
the MCP `verify` (`expect=[...]`, `complete=true`): valid, about the
obligation the spec states, evidence of one of the classes expected (`--expect
universal,sign`), and -- with `--complete` -- re-derived by certo's own
arithmetic, no solver and nothing assumed. `proves_claim` is `true`, `false`
with the `reasons`, or `null` when no obligation was given: valid on its own
terms only. A counterexample certified correctly is `counterexample` evidence,
and is not a proof of the claim it refutes; an LP optimum is `lp_optimum`,
not `proved`. Exit 1 when it is `false`.

`--spec` that matches by hash and sits elsewhere than the recorded path is a
relocation, said as such, not a warning that the spec is gone.

**Coherent forgeries (0.33).** `--tamper` adds a third battery: the claim
changed AND its metadata fixed to match -- a part duplicated with `size`
bumped, a claim moved with the cofactors kept, a clause dropped with the
DIMACS header recounted, an objective raised with its declared value, an
optimum raised with the chosen list extended. Each is caught; the battery
keeps it so. `verify --obligation SPEC` also ties a standalone `farkas_ray`
to your program: the system in its payload against your `A x <= b`.
Over MCP the same batteries are `verify(..., tamper=true)` *(0.35.1)*, as data.


**Where the certificate is written** *(0.38)*. `--cert` refuses (exit `3`) a
name that differs only in case from a file already in the folder --
`pair_PV.json` beside `pair_Pv.json` -- because on Windows and macOS they are
one file and the second certificate would replace the first. Writing over a
certificate of ANOTHER obligation is said on stderr, and done: re-running an
edited spec does exactly that.

**Inconclusive links** *(0.39)*. A composed proof, an induction or a binding
whose link z3 answered `unknown` to was INVALID: `entails` read `unknown` as
False. Now `certo.certificate.entailment` returns `(True | False | None,
reason)`, a link left open is `inconclusive` with z3's reason, and a nested
certificate that could not be re-checked leaves its parent open, not failed.

### `certo step`

**Question** — From this bound and these substitutions, does that bound
follow?
**Spec** — `StepSpec`
**Answers** — for each substitution `x <= u`, that the bound is nondecreasing
in `x` on the box and that `u` stays in `x`'s interval; then that the
conclusion is above the substituted bound where the conditions hold -- or the
point where the step fails, with the bound that DOES follow
**Certificate** — `bound_step`, **solver-free**: every rule a
`polynomial_nonneg` certificate of the exact rational function it is about
**Not established** — anything off the box, or a step of another shape than
"substitute upper bounds where the bound is monotone, then compare". Upper
bounds only; a lower bound is an upper bound on `-D`.

Written for a step a user took and the auditor caught: from
`D <= B / (1 + B/n)` and `B <= y B1` they concluded `D <= y B1 / (1 + B1/n)`.
The bound is increasing in `B`, so what follows is `y B1 / (1 + y B1/n)`, and
the two differ exactly when `y != 1`; `certo step` refutes the first at
`y = 1/2` and proves the second (`examples/bound_step.py`). Certifying the
coefficients that went into the step would not have caught it.

### `certo roles`

**Question** — Can these roles be exchanged without changing the graph?
**Spec** — `RoleSpec`
**Answers** — the permutation of the vertices that maps the edge set onto
itself and each old role onto its new one, and each declared property
(`independent`, `clique`, `disjoint`, `complete_to`, `anticomplete_to`,
`neighbourhood_within`) before and after
**Certificate** — `role_transport`, **solver-free**: edge sets compared
**Not established** — that the roles mean what their names say, or anything
about another graph. When no permutation is found, that is an exhaustive
search and not a certificate.

`q' = q`, a scalar identity, says nothing about whether the configuration
with the new roles is the same configuration renamed; an automorphism that
carries the roles says exactly that, and every property transports with it.
Give `roles_after` and certo looks for the permutation (a backtracking search
by role and degree, then the check), or give `mapping` and it is checked.

### `certo bind`

**Question** — Does the Lean lemma actually give what my certificate assumed?
**Spec** — `BindSpec`
**Answers** — whether what you say the declaration **provides** entails the
hypothesis the certificate rests on
**Certificate** — `lean_binding`; re-asks the entailment, so not solver-free
**Not established** — that your rendering of the declaration is faithful.
Nothing here reads Mathlib. It is a **bridge**, and `verify` says so every
time.

The failure this exists for: a bound certified *assuming* the fine counting
estimate, and a packaged `patCount_K4_le` that uses density `<= 1` and gives
something useless — found three modules later, by going to read the statement.

```
$ certo bind examples/lean_binding.py
REFUTED  [sat]
  PaperIV.MomentErrors.N1_from_counting does NOT provide what fine_count
  assumed: the certificate rests on something stronger than the declaration gives
```

certo reads the certificate's provenance, loads the spec it came from, finds
the hypothesis named in `discharges`, and asks the entailment. What changes is
**when** it bites — at bind time, while you are looking at the statement — and
that `status` can count it.

**A spec that has moved is reported stale** rather than read as if it had not.
The certificate carries the hash of the file it was made from, and a binding
checked against a statement that has since changed would be worse than none.

**Lean reads the declaration.** With `lean_project` and `lean_file` (or
`lean_module`) in the `BindSpec`, `bind` runs Lean once: the declaration's
ELABORATED type, its hash and its axioms are recorded. Two modes:

* **with `discharges`** -- the declaration supplies a hypothesis, as before:
  `provides` stays your transcription, and the correspondence is
  `user_asserted`; the recorded type catches a statement that moves.
* **without `discharges`** -- the declaration STATES the certificate: certo
  regenerates its own export of the certificate and asks Lean's kernel
  `type_of% @D = type_of% @Export := rfl`. Accepted, with no `sorryAx`, the
  binding is PROVED and `kernel_checked`; otherwise REFUTED -- a correct
  identity bound to the wrong theorem, or to one whose hypothesis changed.

`verify --elaborate` (or `CERTO_LEAN_ELABORATE=1`) runs Lean again and refuses
a type that changed. Mathlib's import makes each run take a minute or more.

### `certo export`

**Question** — Get this into Lean
**Spec** — none; it takes a certificate or a spec
**Answers** — a spec as SMT-LIB2 or DIMACS; to Lean, five kinds: a **linear
Farkas certificate** and an **exact LP bound** as `linarith` examples, an
**integer matrix** as literal matrices and the identities over them, an
**affine semigroup** as its membership, pointedness, irreducibility and
freeness theorems, and an **ideal** certificate as a `linear_combination`
with its cofactors
**Certificate** — none
**Not established** — anything for the other kinds: they are refused rather
than written hopefully. Each exporter joined only after its output compiled
against a real Mathlib.

```lean
set_option maxRecDepth 512 in
set_option linter.unusedVariables false in
example (x y : ℝ)
    (x_ge_1 : 1 - x ≤ 0)
    (y_ge_1 : 1 - y ≤ 0)
    : -2 + x + y ≥ 0 := by
  linarith only [x_ge_1, y_ge_1]
```

`linarith only` is handed exactly the hypotheses the certificate used, and
`maxRecDepth` grows with them: a combination of 169 rows used to stop at
Lean's default depth with every step right.

**`--theorem NAME`** writes `theorem NAME` where the anonymous `example` was
(`NAME_1`, `NAME_2`... when there are several), so a production file can use
the result; for a semigroup, whose stages are already named theorems, NAME
replaces the `Certo` namespace. A Lean identifier, dotted parts allowed;
anything that would need escaping is refused. The statement is unchanged, and
the correspondence check reads it back the same way.

    certo export cert.json --lean --theorem E11.incidence_B --out B.lean

**An affine semigroup** goes out in four stages, every fact `decide`d by Lean
and every consequence proved once in the file: (1) each point shown in the
semigroup, by its non-negative combination; (2) with a grading, the semigroup
is POINTED -- a non-negative combination giving 0 is zero; (3) each generator
is IRREDUCIBLE -- not a non-negative combination of the others -- by a
separating functional, and a generator in the cone of the rest is left out
and said; (4) for a unimodular generator matrix, its integer inverse and the
statement that a point is in the semigroup exactly when its coordinates are
non-negative: the free monoid on the generators.

**An ideal certificate** goes out as one `example` closed by
`linear_combination` with the certificate's cofactors: Lean searches nothing,
`ring1` -- a decision procedure for commutative-ring identities -- checks the
identity certo already checked. The ring is in the statement: integer data
holds in every commutative ring (`[CommRing R]`), a denominator needs a field
of characteristic zero (`[Field K] [CharZero K]`), and an inconsistent system
is `False`. Measured before it shipped: 67 emissions compiled with no error and
no warning; past 120 terms `ring1` runs out of Lean's budget -- five times the
budget did not rescue those -- so past 100 terms the file is refused, and so is
an identity whose claim expanded to `0 = 0`. The text is read back and
compared with the certificate: each hypothesis, the claim, the ring, the
cofactors.

Compiling shows a file is consistent with itself, not that its data is the
certificate's. So the DATA is read back from the emitted text and recomputed:
the generators in the certificate's order (and that order named), the
dimension, the grading, each membership, each separator separating its
generator, and the integer inverse inverting. A file edited in any of them
is refused. That the generators are the paper's cone, in the project's
order, is what `bind` ties.

Everything else certo used to emit was scaffolding that did not compile, and
a Lean file that does not compile is worse than no Lean file: it costs a build
to discover. Where the multipliers are already verified and `linarith` decides
the fragment the goal lives in, the export is trustworthy; everywhere else the
certificate is the deliverable, and what a formalisation needs from it is the
numbers and the statement, which are both in there.

`certo status` scans a directory for Lean statements of the shape
`theorem foo : True := by`, so a hollow file left behind by an older workflow
is found rather than assumed gone.

### `certo ledger`

**Question** — What did I run last month?
**Spec** — none
**Answers** — an append-only log, re-verifiable
**Certificate** — none
**Not established** — nothing; it stores paths and digests, never copies.

```bash
certo opt spec.py --cert c.json --log --note "K6 bound" --tag paper
certo ledger verify
```

```
  [ok] 2026-09-16T00:45:23  core     core of 4 formulas
  [!!] 2026-09-16T00:45:25  opt      digest 3653579e... != logged 681631ea...
  2 entries: 1 verified, 0 FAILED, 1 changed since logged
```

**Append-only**: a later run that contradicts an earlier one is a new line, not
an edit. **No copies**: only each certificate's path and digest, so a tampered
or missing certificate shows up as a failure rather than being quietly
duplicated into the log.

---

## Entry points and bookkeeping

### `certo ask`

**Question** — Just run whatever this spec asks for
**Spec** — any of them
**Answers** — whatever the routed command produces
**Certificate** — whatever the routed command produces
**Not established** — nothing extra; routing changes who answers, not what the
answer means.

One entry point that loads a spec, reads its type, and runs the command that
type belongs to. `certo what` is the same command.

### `certo find`

**Question** — Is it in certo, and where?
**Spec** — none: what you need, in your words, English or Spanish
**Answers** — the commands, flags, spec fields, certificate kinds and Python
API functions that match, best first, each with how to call it.
`--exact NAME` returns one contract: a command with its flags and API
options, a spec with its fields and defaults, a flag, a field or a kind
**Certificate** — none
**Not established** — that what it lists can answer your instance. The
search is lexical, over text derived from the code; a hit is a place to read,
not a route.

```
$ certo find "polynomial nonnegative on an interval" -n 2
  nonneg                         command    is this polynomial >= 0 on a box -- or on the part a region cuts?
                                            certo nonneg SPEC
  sos                            command    Is this polynomial non-negative everywhere?
                                            certo sos SPEC
$ certo find --exact opt.round
opt --round  (flag)
  with an integer objective (integer coefficients on integer variables): also certify ...
  use          certo opt SPEC --round
```

Most of certo is flags and fields, not commands, and agents kept rebuilding
what a flag already did: `opt --round` by hand, a rational endpoint where
`NonnegSpec.region` writes the algebraic one exactly. The index is built from
the argument parser, the routing table, the spec dataclasses (their field
comments included), the verifiers and the public API, so it cannot drift from
what ships. `--json` gives the rows; over MCP it is the `find` tool.

**A verdict, not only a ranking.** `find` now answers `found`,
`not_available` (certo does not do this: why, and what to use instead) or
`not_in_certo`, and each result carries its `confidence`, the words it
`matched`, what it does NOT establish (from this file), an `example`, and its
`call` for each surface -- the CLI line, the MCP tool, `certo.api.run`.
Spec methods (`ProofSpec.pending`) are indexed. `find --spec FILE` lists what
can be done with that spec: every command that takes it, how it is read there,
and what to know before running it.

### `certo commands`

**Question** — Which command answers which question?
**Spec** — none
**Answers** — this page, in your terminal, in your language
**Certificate** — none
**Not established** — that a listed command can answer *your* instance. It
routes by the shape of the question, not by whether the problem is in range.

```
$ certo commands
  HOW BIG, HOW SMALL, HOW MANY?
    certo opt                          What is the optimum, exactly?
    certo order                        Does this term DECAY in n, or is it Theta(1)?
```

This exists because of a failure worth recording. `certo order` shipped in
0.5.0 with its own section, example and two table rows. A user spent a session
writing it by hand in Python three times, then asked for it as *the one
function I would want in 0.7*. They had searched for "asymptotic" and
"decays"; the command is called `order`.

So `certo asymptotics` and `certo decays` now run it, the help line leads with
*"does this term DECAY in n"* rather than with the exponent, and `lint` names
the command when a claim divides by a product of symbols — the shape of a
magnitude question, which `prove` cannot answer. That trigger is deliberately
narrow: **two or more** distinct symbols at negative exponent, because one is
far too common to mean anything. Across the shipped examples it fires zero
times.

`certo what <command>` asks the same question about one command: its spec,
engine, certificate kind and tier.


### `certo promote`

**Question** — The cheap look said yes. Does the certified run agree?
**Spec** — none; the record `--explore --record FILE` wrote
**Answers** — the certified run, and whether it agrees with what was explored
**Certificate** — the certified run's own
**Not established** — anything the certified run does not establish itself.

    certo parametric spec.py --explore --record try.json   # seconds
    certo promote try.json --cert proved.json               # pays, once

**Explore first.** Most of the time certo spends on a hard question goes into
the certificate, not the answer. An LP takes 1.3 ms in floating point and
seconds through exact reconstruction. An integer optimum that HiGHS finds in a
second took branch and bound over an hour. While a route is being searched,
most of those answers are thrown away. `--explore` answers the same question
the cheap way, for `opt`, `mixed`, `parametric` and `sweep`:

| | What `--explore` does |
|---|---|
| `opt`, `mixed` | the floating-point LP or MILP value, with no exact route |
| `parametric` | the LP solved in floating point on a grid of the box or ray (inside the region), with the claim compared at every point |
| `sweep` | a seeded random sample of the family |

**It says so.** The status is `explored` and the verdict `likely`, never
`proved`. There is no certificate, and the exit code is `2`, so a script treats
it as the uncertified answer it is. Other commands run certified, and say so.
**A closed form is proposed for a floating-point value** -- `10.66666656` as
`32/3`, `1.6180339887` as `(1 + sqrt(5))/2` -- by PSLQ (`mpmath.findpoly`),
only as a small rational or a quadratic irrational, and only when the match
is significant for its size: a CONJECTURE, in `meta["closed_form"]`, and
`promote` says whether the exact value was it. At seven digits about one
random number in a hundred gets a proposal, which is why it is never more
than one.

**A counterexample is still certified when that is cheap.** A parametric claim
that fails at a sampled point is re-solved exactly at that point, and comes
back `refuted` with the certificate of that instance: a "no" is cheap to
certify, and the "yes" is what costs. **Floating point can be wrong** near a
degenerate optimum or at the edge of a tolerance, which is why `promote`
reports whether the certified run agrees rather than assuming it. Over MCP the
cheap look is `explore=true` on those four tools.

### `certo pack`

**Question** — Thousands of certificate files: can they be one archive, with
each certificate still readable alone?
**Spec** — none; a directory of certificates
**Answers** — one `.zip`, each member compressed on its own, with a
`manifest.json` of names, digests, kinds and boxes
**Certificate** — none of its own; `verify` checks every member and the
manifest
**Not established** — anything about a member beyond what verifying it
establishes. Packing moves bytes.

    certo pack out/family                 # family.zip beside it; -o or --cert to choose
    certo verify family.zip --jobs 4
    certo verify "family.zip#box0412.json"

Measured on eight box certificates of one program, 1.3 MB of JSON: gzip per
file is 7.8x smaller, and so is a zip, but as ONE file, so listing a
directory of nine thousand stops taking minutes. xz gains another third at
fifty times the time. Sharing the program between boxes gained 1.4x, and
nothing on top of compression, so it is not done. A single certificate can be
compressed on its own too: `--cert x.json.gz` writes gzip, and everything that
reads a certificate reads it (`verify`, `atlas`, `status`, `repro`, MCP). The
digest is over the content, so compression changes nothing a certificate
says. `atlas` takes `family.zip#member` wherever it takes a path.

### `certo batch`

**Question** — Hundreds of small specs: can they run without one process
each?
**Spec** — none; a command and a directory of specs
**Answers** — one row per spec, in the directory's order: verdict, time, and
the certificate written beside the others, named after the spec
**Certificate** — one per spec, each self-checked exactly as a single run is
**Not established** — anything about the specs together. A batch is many
separate runs; joining boxes into one statement is `atlas`, and "each
exactly once" is `status --manifest`.

    certo batch parametric pieces/ -o pieces/certs --jobs 4

179 lemma pieces were 179 processes, each paying the interpreter and the
imports for twenty milliseconds of work. `--jobs N` uses N workers, each
started once; a worker that dies at start-up (a `site` hook does that on some
machines) has its specs run in this process instead of lost.

### `certo mcp`

**Question** — I reinstalled certo. Which MCP servers are still running the
old code?
**Spec** — none
**Answers** — the installed version and when it was installed, and every certo
MCP server with when it started, the ones started before the install marked
**stale**
**Certificate** — none
**Not established** — anything about a server's answers. It reads the process
table.

    certo mcp status
    certo mcp restart          # shows what it would stop
    certo mcp restart --yes    # stops the stale and orphaned ones; --all, every one

An MCP server is started by its client and keeps the code it loaded. After a
`pip install` it goes on answering as the old version, and results from two
versions mixed without anyone noticing. certo cannot start a server, because
only the client can, but it can stop the stale ones so that the client starts
fresh ones: `/mcp` in Claude Code, or a restart of Claude Desktop. Listing is
the default, because stopping a server ends that client's session with it.
And every MCP answer carries `certo_version`, plus `stale: true` with a note
when the server's code is older than the package installed.

**Every call has a deadline.** Each tool call runs under a run deadline
(`CERTO_MCP_CALL_S`, 600 s by default) that every engine reads, so it ends
with TIMEOUT and what it had; a call that does not return 15 s after it is
answered by the watchdog instead, and once two such calls are still running
the server refuses new work (`CircuitOpen`) until they end or it is
restarted. `timeout_ms` keeps its meaning: one solver call's budget.

An **orphaned** server is one whose client is gone: nobody can talk to it
again. Since 0.26.2 a server exits when its parent does (a parent that exits
in the first seconds is a launcher and is not watched;
`CERTO_MCP_NO_PARENT_WATCH=1` turns the watch off), `status` marks the orphans
of older versions, `restart --yes` stops them, and `certo doctor` counts the
servers running, stale and orphaned.

### `certo repro`

**Question** — What does a referee need to redo this?
**Spec** — none
**Answers** — a bundle: spec, certificates, versions and hashes
**Certificate** — the bundle itself
**Not established** — that the referee's machine will agree. It will, for our
engines; a `sweep` predicate calling scipy is outside that guarantee.
