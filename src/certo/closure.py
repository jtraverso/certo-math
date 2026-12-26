"""Finite state reduction: exclude states, round by round, until the targets are.

The shape is a game, and combinatorics keeps meeting it. A state is what is
visible of an unknown object -- the colours at the ends of a graph with loose
edges. A state is EXCLUDED when we have a move such that, whatever the hidden
part answers, some choice of ours leads to a state already excluded:

    exists move    (two colours a, b)
    forall response  (how the a-b paths pair the ends inside)
    exists choice    (a nonempty set of those paths to switch)
        canon(result) is excluded already

Kempe's argument is one round of it; the D-reducibility of a configuration in
the four colour theorem is the whole iteration. Nothing excluded in a round
may lean on another state of the same round.

WHAT TRAVELS IS THE MODEL, NOT ITS ENUMERATION. The certificate holds the
positions, the signs, the blocks, the templates of the targets and the rule
for the initial states -- a page of data -- and the exclusions, state and
move. The checker builds the targets, every response and every choice again.
A certificate never gets to say "the enumeration was exhaustive": there is no
field for it, because nothing reads one.

THE OTHER ANSWER IS A CERTIFICATE TOO. When the reduction does not close there
is a set of states that no move excludes: for each of them and each move, one
response all of whose choices stay in the set. That set is checked the same
way, and it says exactly how the argument fails -- Kempe's own proof fails at
a vertex of degree five for a set of this kind.

A TABLE is the escape for systems this language cannot say: the caller's code
lists moves, responses and outcomes, and the certificate holds that table.
Everything is checked relative to it, and that the table lists every response
is the caller's word -- said as an assumption, never as a check.

WHAT THIS DOES NOT SAY is that the words describe your graphs. That an actual
object has one of the listed responses, and that a choice is realised by
another object of the same class, is a theorem about them.
"""
from __future__ import annotations

from itertools import combinations, permutations, product

from .budget import tick
from .i18n import t as _t

#: The quantifiers, as the certificate records them. One rule, compared in
#: full: a certificate that declares another is refused, not reinterpreted.
RULE = "exists move, forall response, exists nonempty choice"

RESPONSES = ("signed", "any", "noncrossing")

MAX_POSITIONS = 32
MAX_COLOURS = 8
MAX_STATES = 200_000
#: words an `all` target family may enumerate before canonical forms
MAX_WORDS = 3_000_000


class BadModel(ValueError):
    """The data is not a model this can read; the message says why."""


class TooManyStates(RuntimeError):
    """The search met more states than it was allowed to keep."""


def _need(cond, key, **kw):
    if not cond:
        raise BadModel(_t(key, **kw))


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


# ---------------------------------------------------------------------------
# words on positions
# ---------------------------------------------------------------------------


class WordModel:
    """Words over `colours` on `positions`, with paths between equal ends.

    `responses` says which pairings of the a/b ends the hidden part may use:

      signed       ends on opposite sides have equal colours, on the same side
                   different ones -- a bipartite inside, `signs` the sides
      any          every perfect matching of them -- no assumption
      noncrossing  the matchings that do not cross, positions in cyclic order
                   -- a planar inside

    Two words are the same state when a renaming of the colours (unless
    `renaming` is false) and a reordering inside each block carries one to the
    other; the representative is the least such word.
    """

    KEYS = {"kind", "rule", "positions", "colours", "signs", "blocks",
            "responses", "renaming", "targets", "initial"}

    def __init__(self, data):
        _need(isinstance(data, dict), "closure.model.shape")
        extra = sorted(set(data) - self.KEYS)
        _need(not extra, "closure.model.unknown", names=", ".join(extra))
        _need(data.get("rule") == RULE, "closure.model.rule",
              got=str(data.get("rule")), want=RULE)
        n, k = data.get("positions"), data.get("colours")
        _need(_is_int(n) and 1 <= n <= MAX_POSITIONS, "closure.model.positions",
              cap=MAX_POSITIONS)
        _need(_is_int(k) and 2 <= k <= MAX_COLOURS, "closure.model.colours",
              cap=MAX_COLOURS)
        self.n, self.k = n, k
        self.letters = "".join(map(str, range(k)))
        self.kind = data.get("responses")
        _need(self.kind in RESPONSES, "closure.model.responses",
              got=str(self.kind), known=", ".join(RESPONSES))
        signs = data.get("signs")
        if self.kind == "signed":
            _need(isinstance(signs, list) and len(signs) == n
                  and all(_is_int(s) and s in (1, -1) for s in signs),
                  "closure.model.signs", n=n)
        else:
            _need(signs is None, "closure.model.signs_unused", kind=self.kind)
        self.signs = signs
        self.renaming = data.get("renaming", True)
        _need(isinstance(self.renaming, bool), "closure.model.renaming")
        self.blocks = self._blocks(data.get("blocks") or [])
        self._memo = {}
        self._perms = {}
        #: fixed positions, and whether they all come before the blocks: then
        #: the least renaming is the order of first appearance on them
        in_block = {i for b in self.blocks for i in b}
        self._head = n
        for i in range(n):
            if i in in_block:
                self._head = i
                break
        self.data = {"kind": "words", "rule": RULE, "positions": n,
                     "colours": k, "signs": signs,
                     "blocks": [list(b) for b in self.blocks],
                     "responses": self.kind, "renaming": self.renaming,
                     "targets": data.get("targets"),
                     "initial": data.get("initial")}
        self._target_words = self._read_targets(data.get("targets"))
        self._read_initial(data.get("initial"))
        self._targets = None
        self._init_memo = {}

    # -- reading the declaration -------------------------------------------

    def _blocks(self, given):
        _need(isinstance(given, list) and all(isinstance(b, list) for b in given),
              "closure.model.blocks")
        seen, out = set(), []
        for b in given:
            _need(all(_is_int(i) and 0 <= i < self.n for i in b) and b
                  and len(set(b)) == len(b) and not (seen & set(b)),
                  "closure.model.blocks")
            seen |= set(b)
            if self.signs is not None:
                # Reordering ends of different sides is not a symmetry of the
                # rule: it would call two different states one.
                _need(len({self.signs[i] for i in b}) == 1,
                      "closure.model.block_signs", block=str(b))
            out.append(tuple(sorted(b)))
        _need(not (out and self.kind == "noncrossing"),
              "closure.model.block_cyclic")
        return sorted(out)

    def _word(self, w, key="closure.model.word"):
        _need(isinstance(w, str) and len(w) == self.n
              and all(c in self.letters for c in w), key, word=str(w),
              n=self.n, k=self.k)
        return w

    def _read_targets(self, d):
        _need(isinstance(d, dict) and len(d) == 1, "closure.model.targets")
        (how, what), = d.items()
        if how == "all":
            _need(what is True, "closure.model.targets")
            return self._all_words
        _need(isinstance(what, list) and what, "closure.model.targets")
        if how == "words":
            words = [self._word(w) for w in what]
            return lambda: iter(words)
        _need(how == "templates", "closure.model.targets")
        forms = []
        for w in what:
            _need(isinstance(w, str) and len(w) == self.n
                  and all(c in self.letters or ("a" <= c <= "z") for c in w),
                  "closure.model.template", word=str(w), n=self.n)
            free = sorted({c for c in w if c.isalpha()})
            _need(self.k ** len(free) <= MAX_WORDS, "closure.model.too_many",
                  cap=MAX_WORDS)
            forms.append((w, free))

        def words():
            for w, free in forms:
                for vals in product(self.letters, repeat=len(free)):
                    sub = dict(zip(free, vals))
                    yield "".join(sub.get(c, c) for c in w)
        return words

    def _all_words(self):
        """Every admissible word, up to renaming when that is a symmetry."""
        n, k = self.n, self.k
        size = k ** (n - 1 if self.renaming else n)
        _need(size <= MAX_WORDS, "closure.model.too_many", cap=MAX_WORDS)

        def grow(prefix, used):
            if len(prefix) == n:
                w = "".join(map(str, prefix))
                if self.admissible(w):
                    yield w
                return
            for c in range(min(used + 1, k) if self.renaming else k):
                prefix.append(c)
                yield from grow(prefix, max(used, c + 1))
                prefix.pop()
        return grow([], 0)

    def _read_initial(self, d):
        _need(isinstance(d, dict), "closure.model.initial")
        d = dict(d)
        among = d.pop("among", "targets")
        _need(among in ("targets", "states") and len(d) == 1,
              "closure.model.initial")
        self.among = among
        (how, what), = d.items()
        # written out in full: whether it is asked of the targets or of every
        # state is part of the claim, and a default is easy to lose
        self.data["initial"] = {how: what, "among": among}
        if how == "words":
            _need(isinstance(what, list), "closure.model.initial")
            given = {self.canon(self._word(w)) for w in what}
            self._holds = lambda s: s in given
        elif how == "distinct":
            _need(isinstance(what, list) and what
                  and all(_is_int(i) and 0 <= i < self.n for i in what)
                  and len(set(what)) == len(what), "closure.model.distinct")
            for b in self.blocks:
                # A predicate that looks at part of a block depends on the
                # order inside it, and the state does not have one.
                _need(set(b) <= set(what) or not (set(b) & set(what)),
                      "closure.model.distinct_block", block=str(list(b)))
            at = sorted(what)
            self._holds = lambda s: len({s[i] for i in at}) == len(at)
        else:
            _need(how == "extends", "closure.model.initial")
            piece = Multipole(what, self.n, self.k)
            self._holds = lambda s: self._extends(piece, s)

    def _extends(self, piece, s):
        got = piece.extends(s)
        for b in self.blocks:
            for i, j in zip(b, b[1:]):
                w = list(s)
                w[i], w[j] = w[j], w[i]
                _need(piece.extends("".join(w)) == got,
                      "closure.model.extends_block", block=str(list(b)))
        return got

    # -- states -------------------------------------------------------------

    def admissible(self, s) -> bool:
        """Does every move have a response? Then none is excluded in vacuo.

        Signed: every colour has the same signed count. Otherwise: the counts
        of the colours have one parity -- the parity lemma."""
        if self.kind == "signed":
            tot = [0] * self.k
            for c, g in zip(s, self.signs):
                tot[int(c)] += g
            return len(set(tot)) == 1
        return len({s.count(c) & 1 for c in self.letters}) == 1

    def canon(self, s) -> str:
        got = self._memo.get(s)
        if got is None:
            got = self._memo[s] = self._least(s)
        return got

    def _least(self, s):
        if not self.renaming:
            return self._sorted_blocks(s)
        # The positions before the first block are compared first, so the least
        # word numbers their colours by first appearance; only the colours
        # they do not show are free.
        first, seen = {}, 0
        for c in s[:self._head]:
            if c not in first:
                first[c] = str(seen)
                seen += 1
        rest = [c for c in self.letters if c not in first]
        names = [str(i) for i in range(seen, self.k)]
        best = None
        for p in permutations(names):
            m = dict(first, **dict(zip(rest, p)))
            w = self._sorted_blocks([m[c] for c in s])
            if best is None or w < best:
                best = w
        return best

    def _sorted_blocks(self, s):
        a = list(s)
        for b in self.blocks:
            for i, c in zip(b, sorted(a[i] for i in b)):
                a[i] = c
        return "".join(a)

    def check_state(self, s):
        self._word(s, "closure.state.word")
        _need(self.canon(s) == s, "closure.state.canonical", state=s,
              canon=self.canon(s))
        _need(self.admissible(s), "closure.state.admissible", state=s)

    def targets(self) -> list:
        if self._targets is None:
            out = set()
            for w in self._target_words():
                tick()
                _need(self.admissible(w), "closure.state.admissible", state=w)
                out.add(self.canon(w))
            _need(out, "closure.model.no_targets")
            self._targets = sorted(out)
            self._target_set = out
        return self._targets

    def is_initial(self, s) -> bool:
        got = self._init_memo.get(s)
        if got is None:
            self.targets()
            got = ((self.among == "states" or s in self._target_set)
                   and bool(self._holds(s)))
            self._init_memo[s] = got
        return got

    # -- the game -----------------------------------------------------------

    def moves(self, _s):
        return ["".join(c) for c in combinations(self.letters, 2)]

    def check_move(self, _s, m):
        _need(isinstance(m, str) and len(m) == 2 and m[0] != m[1]
              and all(c in self.letters for c in m), "closure.move", move=str(m))

    def responses(self, s, m):
        """Every admissible pairing of the ends coloured `m`, first available
        end first, its partners in order."""
        ends = tuple(i for i in range(self.n) if s[i] in m)
        if self.kind == "noncrossing":
            return self._noncrossing(ends)
        return self._pairings(ends, s)

    def _compatible(self, s, i, j):
        if self.kind != "signed":
            return True
        return (self.signs[i] != self.signs[j]) == (s[i] == s[j])

    def _pairings(self, ends, s):
        if not ends:
            yield ()
            return
        i = ends[0]
        for x in range(1, len(ends)):
            j = ends[x]
            if self._compatible(s, i, j):
                for q in self._pairings(ends[1:x] + ends[x + 1:], s):
                    yield ((i, j),) + q

    def _noncrossing(self, ends):
        if not ends:
            yield ()
            return
        for x in range(1, len(ends), 2):
            for inner in self._noncrossing(ends[1:x]):
                for outer in self._noncrossing(ends[x + 1:]):
                    yield ((ends[0], ends[x]),) + inner + outer

    def outcomes(self, s, m, r):
        """The state after each nonempty set of paths of `r` is switched."""
        a, b = m
        for mask in range(1, 1 << len(r)):
            w = list(s)
            for x, (i, j) in enumerate(r):
                if mask >> x & 1:
                    w[i] = b if w[i] == a else a
                    w[j] = b if w[j] == a else a
            yield self.canon("".join(w))

    def write_response(self, r):
        return [list(p) for p in r]

    def read_response(self, s, m, given):
        """A response as written, checked to BE one."""
        try:
            r = tuple((i, j) for i, j in given)
        except (TypeError, ValueError):
            r = None
        ends = sorted(i for i in range(self.n) if s[i] in m)
        ok = (r is not None and all(_is_int(i) and _is_int(j) for i, j in r)
              and sorted(i for p in r for i in p) == ends
              and all(self._compatible(s, i, j) for i, j in r))
        if ok and self.kind == "noncrossing":
            ok = not any(min(p) < min(q) < max(p) < max(q)
                         for p in r for q in r)
        _need(ok, "closure.response", state=s, move=m, response=str(given))
        return r


class Multipole:
    """A graph with loose ends, as `extends` reads one: the edges at each
    vertex, an integer for the position it leaves by and a name for an edge
    inside. A word extends when the edges can be coloured with every vertex
    seeing different colours."""

    def __init__(self, data, n, k):
        _need(isinstance(data, dict) and set(data) == {"vertices"}
              and isinstance(data["vertices"], list), "closure.piece.shape")
        self.k = k
        at = {}
        for v, inc in enumerate(data["vertices"]):
            _need(isinstance(inc, list) and len(set(map(repr, inc))) == len(inc),
                  "closure.piece.vertex", v=v)
            for e in inc:
                _need((_is_int(e) and 0 <= e < n) or (isinstance(e, str) and e),
                      "closure.piece.vertex", v=v)
                at.setdefault(e, []).append(v)
        for e, vs in at.items():
            _need(len(vs) == (1 if _is_int(e) else 2), "closure.piece.edge", e=e)
        _need(all(i in at for i in range(n)), "closure.piece.ports")
        self.nv = len(data["vertices"])
        self.port_at = [at[i][0] for i in range(n)]
        self.inner = self._order({e: vs for e, vs in at.items()
                                  if isinstance(e, str)})
        self._memo = {}

    @staticmethod
    def _order(edges):
        """Edges touching what is already coloured first: fewer dead ends."""
        out, seen, left = [], set(), sorted(edges)
        while left:
            left.sort(key=lambda e: (-len(seen & set(edges[e])), e))
            e = left.pop(0)
            seen |= set(edges[e])
            out.append(tuple(edges[e]))
        return out

    def count(self, word, stop=None) -> int:
        used = [0] * self.nv
        for v, c in zip(self.port_at, word):
            b = 1 << int(c)
            if used[v] & b:
                return 0
            used[v] |= b
        total = 0

        def go(x):
            nonlocal total
            tick()
            if x == len(self.inner):
                total += 1
                return
            u, v = self.inner[x]
            for c in range(self.k):
                b = 1 << c
                if (used[u] | used[v]) & b:
                    continue
                used[u] |= b
                used[v] |= b
                go(x + 1)
                used[u] ^= b
                used[v] ^= b
                if stop is not None and total >= stop:
                    return
        go(0)
        return total

    def extends(self, word) -> bool:
        got = self._memo.get(word)
        if got is None:
            got = self._memo[word] = self.count(word, stop=1) > 0
        return got


# ---------------------------------------------------------------------------
# a table somebody's code wrote
# ---------------------------------------------------------------------------


class TableModel:
    """`states[s][move]` is the list of responses, each the list of states its
    choices lead to. Checked relative to the table: that it lists every
    response is the assumption the report names."""

    KEYS = {"kind", "rule", "targets", "initial", "states"}
    assumed = True

    def __init__(self, data):
        _need(isinstance(data, dict), "closure.model.shape")
        extra = sorted(set(data) - self.KEYS)
        _need(not extra, "closure.model.unknown", names=", ".join(extra))
        _need(data.get("rule") == RULE, "closure.model.rule",
              got=str(data.get("rule")), want=RULE)
        T, I, S = data.get("targets"), data.get("initial"), data.get("states")
        strings = lambda x: isinstance(x, list) and all(  # noqa: E731
            isinstance(s, str) for s in x)
        _need(strings(T) and T and strings(I) and isinstance(S, dict)
              and len(set(T)) == len(T) and len(set(I)) == len(I)
              and all(isinstance(ms, dict) and all(
                  isinstance(rs, list) and all(strings(r) for r in rs)
                  for rs in ms.values()) for ms in S.values()),
              "closure.table.shape")
        self.data = {"kind": "table", "rule": RULE, "targets": sorted(T),
                     "initial": sorted(I), "states": S}
        self._init = set(I)

    def check_state(self, s):
        _need(isinstance(s, str), "closure.state.word", word=str(s), n="-", k="-")

    def targets(self):
        return self.data["targets"]

    def is_initial(self, s):
        return s in self._init

    def moves(self, s):
        return sorted(self.data["states"].get(s) or {})

    def check_move(self, s, m):
        rs = (self.data["states"].get(s) or {}).get(m)
        _need(rs, "closure.table.no_entry", state=s, move=str(m))

    def responses(self, s, m):
        return iter(range(len(self.data["states"][s][m])))

    def outcomes(self, s, m, r):
        return iter(self.data["states"][s][m][r])

    def write_response(self, r):
        return r

    def read_response(self, s, m, given):
        _need(_is_int(given) and 0 <= given < len(self.data["states"][s][m]),
              "closure.response", state=s, move=m, response=str(given))
        return given


class CallableModel:
    """The caller's functions, for the SEARCH only. What it finds is written
    as a `TableModel`, which is what is certified."""

    def __init__(self, targets, initial, moves, responses, outcomes, canon=None):
        self._canon = canon or (lambda s: s)
        self._name = {}
        self._obj = {}
        self._moves_of = {}
        self._f = (moves, responses, outcomes)
        self._initial = (initial if callable(initial)
                         else {self._id(s) for s in initial}.__contains__)
        self._by_value = callable(initial)
        self._targets = sorted({self._id(s) for s in targets})
        _need(self._targets, "closure.model.no_targets")

    def _id(self, s):
        c = self._canon(s)
        k = c if isinstance(c, str) else repr(c)
        old = self._obj.setdefault(k, c)
        _need(old == c, "closure.table.collide", a=repr(old), b=repr(c))
        return k

    def targets(self):
        return self._targets

    def is_initial(self, s):
        return bool(self._initial(self._obj[s] if self._by_value else s))

    def moves(self, s):
        if s not in self._moves_of:
            self._moves_of[s] = {str(m): m for m in self._f[0](self._obj[s])}
        return list(self._moves_of[s])

    def responses(self, s, m):
        self.moves(s)
        obj, mv = self._obj[s], self._moves_of[s][m]
        for i, r in enumerate(self._f[1](obj, mv)):
            yield (i, r)

    def outcomes(self, s, m, r):
        self.moves(s)
        for w in self._f[2](self._obj[s], self._moves_of[s][m], r[1]):
            yield self._id(w)

    def write_response(self, r):
        return r[0]

    def table(self, rounds, live) -> dict:
        """The part of the game a certificate needs, written out."""
        states = {}
        for rd in rounds:
            for s, m in rd:
                states.setdefault(s, {})[m] = [
                    list(self.outcomes(s, m, r)) for r in self.responses(s, m)]
        for s in live:
            for m in self.moves(s):
                states.setdefault(s, {})[m] = [
                    list(self.outcomes(s, m, r)) for r in self.responses(s, m)]
        return self._written(states)

    def retold(self, table) -> dict:
        """The entries another table has, asked of the functions again: a
        response left out of it, or an outcome changed, comes back different."""
        states, todo, seen = {}, list(self._targets), set(self._targets)
        while todo:
            s = todo.pop()
            for m in table.get(s) or {}:
                if m not in self.moves(s):
                    continue
                states.setdefault(s, {})[m] = rows = [
                    list(self.outcomes(s, m, r)) for r in self.responses(s, m)]
                new = {w for r in rows for w in r} - seen
                seen |= new
                todo.extend(new)
        return self._written(states)

    def _written(self, states) -> dict:
        met = set(self._targets) | set(states) | {
            w for ms in states.values() for rs in ms.values() for r in rs for w in r}
        return {"kind": "table", "rule": RULE, "targets": list(self._targets),
                "initial": sorted(s for s in met if self.is_initial(s)),
                "states": {s: states[s] for s in sorted(states)}}


def model_of(data):
    """The model a certificate or a spec declares."""
    kind = data.get("kind") if isinstance(data, dict) else None
    if kind == "words":
        return WordModel(data)
    if kind == "table":
        return TableModel(data)
    raise BadModel(_t("closure.model.kind", got=str(kind)))


# ---------------------------------------------------------------------------
# replaying what is claimed
# ---------------------------------------------------------------------------


def write_rounds(rounds) -> list:
    return [["{}:{}".format(s, m) for s, m in rd] for rd in rounds]


def read_rounds(given) -> list:
    _need(isinstance(given, (list, tuple))
          and all(isinstance(rd, (list, tuple)) for rd in given), "closure.rounds")
    out = []
    for rd in given:
        row = []
        for st in rd:
            if isinstance(st, str):
                s, colon, m = st.rpartition(":")
                _need(colon, "closure.rounds")
            else:
                _need(isinstance(st, (list, tuple)) and len(st) == 2,
                      "closure.rounds")
                s, m = st
            row.append((s, m))
        out.append(row)
    return out


def replay(model, rounds) -> dict:
    """Check every exclusion, in order, against the rounds before its own.

    Returns `{"excluded": {state: round}, "counts": ..., "problem": None or
    text}`; the initial states met are round 0. Stops at the first problem."""
    T = model.targets()
    excluded = {s: 0 for s in T if model.is_initial(s)}
    counts = {"targets": len(T), "initial": len(excluded), "exclusions": 0,
              "responses": 0, "choices": 0}
    out = {"excluded": excluded, "counts": counts, "problem": None}

    def before(w, j):
        lv = excluded.get(w)
        if lv is None and model.is_initial(w):
            lv = excluded[w] = 0
        return lv is not None and lv < j

    for j, rd in enumerate(rounds, 1):
        new = {}
        try:
            _need(rd, "closure.replay.empty_round", round=j)
            for s, m in rd:
                model.check_state(s)
                model.check_move(s, m)
                _need(not before(s, j) and s not in new, "closure.replay.twice",
                      state=s, round=j)
                any_response = False
                for r in model.responses(s, m):
                    tick(256)
                    any_response = True
                    counts["responses"] += 1
                    hit = late = False
                    for w in model.outcomes(s, m, r):
                        counts["choices"] += 1
                        if before(w, j):
                            hit = True
                            break
                        late = late or w in new or w == s
                    _need(hit, "closure.replay.same_round" if late
                          else "closure.replay.open", state=s, move=m, round=j,
                          response=str(model.write_response(r)))
                # "for every response" is true of none at all, and a state
                # with no response is a mistake in the model, not a victory
                _need(any_response, "closure.replay.vacuous", state=s, move=m)
                new[s] = j
                counts["exclusions"] += 1
        except BadModel as e:
            out["problem"] = str(e)
            return out
        excluded.update(new)
    return out


def check_live(model, live, excluded) -> str | None:
    """Is `live` a set no move excludes? For each state and EVERY move, the
    response named is one, and all its choices stay inside."""
    if not isinstance(live, dict) or not live:
        return _t("closure.live.empty")
    try:
        for s, by_move in live.items():
            model.check_state(s)
            _need(not model.is_initial(s) and s not in excluded,
                  "closure.live.excluded", state=s)
            moves = model.moves(s)
            _need(isinstance(by_move, dict) and sorted(by_move) == sorted(moves),
                  "closure.live.moves", state=s)
            for m in moves:
                tick(256)
                r = model.read_response(s, m, by_move[m])
                for w in model.outcomes(s, m, r):
                    _need(w in live, "closure.live.leaves", state=s, move=m,
                          to=w)
    except BadModel as e:
        return str(e)
    return None


# ---------------------------------------------------------------------------
# finding it
# ---------------------------------------------------------------------------


def search(model, prune=True, max_states=MAX_STATES) -> dict:
    """The least fixed point, from the targets outwards.

    States are met only as some response needs them. For each state and move
    the search keeps the first response not yet answered; excluded states stay
    excluded, so an answered response never has to be looked at again.

    `{"closed", "rounds", "live", "residual", "states", "found"}`: `rounds`
    excludes every target that can be, `live` holds the rest and what keeps
    them -- with both, every target is accounted for.
    """
    T = model.targets()
    level, pending, seen = {}, [], set()

    def meet(w):
        if w in seen:
            return
        if len(seen) >= max_states:
            raise TooManyStates(_t("closure.search.states", cap=max_states))
        seen.add(w)
        if model.is_initial(w):
            level[w] = 0
        else:
            fresh.append(w)

    fresh = []
    for s in T:
        meet(s)
    watch, how, rounds = {}, {}, []

    def answered(s, m):
        """Advance past the responses already answered; True when none is
        left and there was at least one."""
        st = watch.get((s, m))
        if st is None:
            st = watch[(s, m)] = [model.responses(s, m), None, None, False]
        while True:
            tick(256)
            if st[1] is None:
                r = next(st[0], None)
                if r is None:
                    return st[3]
                outs = list(dict.fromkeys(model.outcomes(s, m, r)))
                for w in outs:
                    meet(w)
                st[1], st[2], st[3] = r, outs, True
            if any(w in level for w in st[2]):
                st[1] = None
                continue
            return False

    while True:
        pending = sorted(set(pending) | set(fresh))
        fresh = []
        new = {}
        for s in pending:
            for m in model.moves(s):
                if answered(s, m):
                    new[s] = m
                    break
        if new:
            rounds.append(sorted(new.items()))
            for s, m in new.items():
                how[s] = m
                level[s] = len(rounds)
            pending = [s for s in pending if s not in new]
        if all(s in level for s in T) or not (new or fresh):
            break
    residual = [s for s in T if s not in level]
    live = {}
    stack = list(residual)
    while stack:
        s = stack.pop()
        if s in live:
            continue
        live[s] = {}
        for m in model.moves(s):
            r = watch[(s, m)][1]
            # no response at all: not excluded for lack of one, and not a
            # state anything keeps alive either -- the model is wrong
            _need(watch[(s, m)][3], "closure.replay.vacuous", state=s, move=m)
            live[s][m] = model.write_response(r)
            stack.extend(w for w in watch[(s, m)][2] if w not in live)
    found = sum(map(len, rounds))
    if prune:
        rounds = _pruned(model, T, level, how)
    return {"closed": not residual, "rounds": rounds,
            "live": {s: live[s] for s in sorted(live)}, "residual": residual,
            "states": len(seen), "found": found}


def _pruned(model, targets, level, how) -> list:
    """Only the exclusions the targets lean on, the ones already needed used
    again before a new one is asked for. Shorter, not shown shortest."""
    need = set()
    # from the latest round down, so what a round needs is settled first
    by_round = {}
    for s in targets:
        if level.get(s, 0):
            by_round.setdefault(level[s], set()).add(s)
    out = []
    for j in range(max(level.values(), default=0), 0, -1):
        row = sorted(by_round.get(j, ()))
        need.update(row)
        for s in row:
            m = how[s]
            for r in model.responses(s, m):
                tick(256)
                ok = [w for w in model.outcomes(s, m, r)
                      if level.get(w, j) < j]
                if any(level[w] == 0 or w in by_round.get(level[w], ())
                       for w in ok):
                    continue
                w = min(ok, key=lambda x: (level[x], x))
                by_round.setdefault(level[w], set()).add(w)
        if row:
            out.append([(s, how[s]) for s in row])
    return out[::-1]
