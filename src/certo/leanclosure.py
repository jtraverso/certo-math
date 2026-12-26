"""Lean 4 from a `state_closure` certificate: the checker, the data, one line.

The file is `data/Closure.lean` -- definitions and the theorem that a replay
evaluating to `true` proves the conclusion -- followed by the model and the
exclusions, and `by decide +kernel`. It imports nothing. Lean enumerates the
targets and every response itself; what certo adds is a hint per response,
the switch to make and where its result is, so the kernel looks one state up
instead of searching for it.

What stays a hypothesis is `Realizable`: that YOUR objects show words closed
under the symmetries and answer with one of the listed pairings.
"""
from __future__ import annotations

from importlib.resources import files
from itertools import permutations

from . import closure as C
from .i18n import t


def _nats(xs) -> str:
    return "[" + ",".join(map(str, xs)) + "]"


def _word(w) -> str:
    return _nats(w)


def _rows(items, indent="  ") -> str:
    if not items:
        return "[]"
    return "[\n" + ",\n".join(indent + i for i in items) + "]"


class _Names:
    """For a word, a renaming of the colours that brings it to normal form."""

    def __init__(self, model):
        self.model = model
        ident = tuple(model.letters)
        self.all = list(permutations(model.letters)) if model.renaming else [ident]
        self.memo = {}

    def __call__(self, w) -> str:
        got = self.memo.get(w)
        if got is None:
            goal = self.model.canon(w)
            r = next(r for r in self.all if self.model._sorted_blocks(
                [r[int(c)] for c in w]) == goal)
            got = self.memo[w] = _nats(r)
        return got


def _raw_outcomes(s, m, r):
    a, b = m
    for mask in range(1, 1 << len(r)):
        w = list(s)
        for x, (i, j) in enumerate(r):
            if mask >> x & 1:
                w[i] = b if w[i] == a else a
                w[j] = b if w[j] == a else a
        yield mask, "".join(w)


def _targets(model) -> str:
    (how, what), = model.data["targets"].items()
    if how == "all":
        return "allTargets model"
    if how == "words":
        return _rows([_word(w) for w in what])
    rows = []
    for w in what:
        free = sorted({c for c in w if c.isalpha()})
        rows.append("template model {} [{}]".format(len(free), ", ".join(
            ".inr {}".format(free.index(c)) if c.isalpha() else ".inl " + c
            for c in w)))
    return " ++\n  ".join(rows)


def _colouring(piece, word) -> str:
    """A colouring of the inner edges that extends `word`, in `piece`'s order."""
    used = [0] * piece.nv
    for v, c in zip(piece.port_at, word):
        used[v] |= 1 << int(c)
    out = []

    def go(x):
        if x == len(piece.inner):
            return True
        u, v = piece.inner[x]
        for c in range(piece.k):
            if (used[u] | used[v]) >> c & 1:
                continue
            for z in (u, v):
                used[z] |= 1 << c
            out.append(c)
            if go(x + 1):
                return True
            out.pop()
            for z in (u, v):
                used[z] ^= 1 << c
        return False

    go(0)
    return _nats(out)


def _start_facts(model, start, names) -> list:
    """What the initial states satisfy, as statements Lean evaluates."""
    out = []

    def from_words(name, words, source, doc):
        back = {}
        for w in words:
            back.setdefault(model.canon(w), w)
        out.extend([
            "/-- {} -/".format(doc),
            "def {}_from : List (Word × List Nat) := {}".format(name, _rows(
                ["({}, {})".format(_word(back[s]), names(back[s])) for s in start])),
            "",
            "theorem {} : ({}_from.map fun s => normal model s.2 s.1) = start ∧".format(
                name, name),
            "    ({}_from.all fun s => isRenaming model s.2 && ({}).contains s.1) = true := by".format(
                name, source),
            "  decide +kernel", ""])

    init = dict(model.data["initial"])
    among = init.pop("among", "targets")
    (how, what), = init.items()
    if among == "targets":
        from_words("start_targets", model._target_words(), "targets",
                   t("lean.closure.start_targets"))
    if how == "words":
        from_words("start_words", what, _rows([_word(w) for w in what], "    "),
                   t("lean.closure.start_words"))
    elif how == "distinct":
        out += ["/-- {} -/".format(t("lean.closure.start_distinct")),
                "theorem start_distinct : (start.all (distinct {})) = true := by".format(
                    _nats(sorted(what))),
                "  decide +kernel", ""]
    else:
        piece = C.Multipole(what, model.n, model.k)
        number = {e: model.n + x for x, e in enumerate(_inner_names(what))}
        out += ["/-- {} -/".format(t("lean.closure.piece")),
                "def piece : List (List Nat) := {}".format(_rows(
                    [_nats([number.get(e, e) for e in inc])
                     for inc in what["vertices"]])), "",
                "def start_colours : List Word := {}".format(_rows(
                    [_colouring(piece, s) for s in start])), "",
                "/-- {} -/".format(t("lean.closure.start_extends")),
                "theorem start_extends : start.length = start_colours.length ∧",
                "    ((start.zip start_colours).all fun s => extends_ model piece s.1 s.2) = true := by",
                "  decide +kernel", ""]
    return out


def _inner_names(what) -> list:
    """The named edges, in the order `Multipole` colours them."""
    at = {}
    for v, inc in enumerate(what["vertices"]):
        for e in inc:
            if isinstance(e, str):
                at.setdefault(e, []).append(v)
    out, seen, left = [], set(), sorted(at)
    while left:
        left.sort(key=lambda e: (-len(seen & set(at[e])), e))
        e = left.pop(0)
        seen |= set(at[e])
        out.append(e)
    return out


def closure_to_lean(data, source="") -> str:
    from .leanexport import FOOTER, NotExportable, _header, _trim_header

    p = data["payload"]
    if p["model"].get("kind") != "words":
        raise NotExportable(t("lean.closure.table"))
    if p.get("closed") is not True:
        raise NotExportable(t("lean.closure.open"))
    model = C.WordModel(p["model"])
    rounds = C.read_rounds(p["rounds"])
    rep = C.replay(model, rounds)
    if rep["problem"] or any(s not in rep["excluded"] for s in model.targets()):
        raise NotExportable(rep["problem"] or t("lean.closure.open"))
    names = _Names(model)

    level = {s: j for j, rd in enumerate(rounds, 1) for s, _m in rd}
    place = {s: i for i, s in enumerate(s for rd in rounds for s, _m in rd)}
    start = {}

    def at(s):
        """Its place in the list of states out: `(initial?, index)`."""
        if s in place:
            return False, place[s]
        return True, start.setdefault(s, len(start))

    body = []
    for j, rd in enumerate(rounds, 1):
        row = []
        for s, m in rd:
            hints = []
            for r in model.responses(s, m):
                for mask, raw in _raw_outcomes(s, m, r):
                    w = model.canon(raw)
                    if level.get(w, j) < j or (w not in level and model.is_initial(w)):
                        hints.append((mask, names(raw), at(w)))
                        break
            row.append((s, m, hints))
        body.append(row)
    finish = [(names(w), at(model.canon(w))) for w in model._target_words()]
    index = lambda x: x[1] if x[0] else len(start) + x[1]  # noqa: E731

    def excl(s, m, hints):
        return "⟨{},{},{},[{}]⟩".format(_word(s), m[0], m[1], ",".join(
            "⟨{},{},{}⟩".format(k, r, index(x)) for k, r, x in hints))

    checker = files("certo").joinpath("data/Closure.lean").read_text(encoding="utf-8")
    checker = checker.replace("namespace Certo.Closure", "namespace Closure")
    checker = checker.replace("end Certo.Closure", "").rstrip()
    boolean = lambda b: "true" if b else "false"  # noqa: E731
    lines = [_header("state_closure", data.get("digest", "?"), source, imports=[]),
             checker, "",
             "set_option maxRecDepth 100000", "",
             "/-- {} -/".format(t("lean.closure.model")),
             "def model : Model where",
             "  positions := {}".format(model.n),
             "  colours := {}".format(model.k),
             "  signs := [{}]".format(", ".join(
                 boolean(s == 1) for s in model.signs or [])),
             "  blocks := [{}]".format(", ".join(map(_nats, model.blocks))),
             "  answers := .{}".format("any" if model.kind == "any" else model.kind),
             "  names := {}".format(boolean(model.renaming)), "",
             "def targets : List Word :=\n  {}".format(_targets(model)), "",
             "def start : List Word := {}".format(_rows([_word(s) for s in start])), ""]
    for j, row in enumerate(body, 1):
        lines += ["def round{} : List Exclusion := {}".format(
            j, _rows([excl(*x) for x in row])), ""]
    lines += ["def trace : Trace where",
              "  start := start",
              "  rounds := [{}]".format(", ".join(
                  "round{}".format(j) for j in range(1, len(body) + 1))),
              "  finish := {}".format(_rows(
                  ["({},{})".format(r, index(x)) for r, x in finish], "    ")), ""]
    lines += _start_facts(model, list(start), names)
    lines += ["theorem replayed : check model targets trace = true := by",
              "  decide +kernel", "",
              "/-- {} -/".format(t("lean.closure.closed")),
              "theorem closed {live : Word → Prop} (h : Realizable model live)",
              "    {w : Word} (hw : w ∈ targets) (hl : live w) : ∃ v ∈ start, live v :=",
              "  closed_of_check h replayed hw hl", "",
              "end Closure", FOOTER]
    return _trim_header("\n".join(lines))
