"""Items to receivers under capacities -- an assignment, and why no larger one.

Pages each go to one of the receivers they are allowed, every receiver takes
at most its capacity. How many can be placed at most? A max flow answers, and
it answers integrally. What makes it a CERTIFICATE is the other half, which is
Hall's condition counted: for any set `U` of receivers,

    every placed item either lands in U        (at most cap(U) of them)
    or is allowed somewhere outside U          (at most the items NOT confined to U)

so no assignment places more than `cap(U) + |items not confined to U|`. An
assignment that reaches that number for some `U` is maximum, and the pair --
the assignment and `U` -- is checked by counting. No solver, no matrix: a
model of the problem as an LP would certify an exact optimum of whatever
matrix was written, and the matrix is exactly what users got wrong by hand.
Here the data IS the problem.

`U = {}` says there are not enough items; `U` = every receiver says there is
not enough capacity; anything between is a bottleneck, and it is named.
"""
from __future__ import annotations

from collections import deque

from .i18n import t as _t


class NotAnAssignment(ValueError):
    """The data cannot be read as an assignment problem; says why."""


def _key(x) -> str:
    return str(x)


def _injective(values, what):
    """Text keys, refused when two DIFFERENT values print alike (`1`, `"1"`)."""
    seen = {}
    for v in values:
        k = _key(v)
        if k in seen and not (seen[k] == v):
            raise NotAnAssignment(_t("assign.labels_collide", what=what,
                                     a=repr(seen[k]), b=repr(v)))
        seen.setdefault(k, v)


def normalise(items, allowed, capacities):
    """`(items, allowed, capacities)` with string keys, validated."""
    _injective(list(items), "items")
    _injective(list(capacities or {}) + [r for rs in (allowed or {}).values() for r in rs],
               "receivers")
    items = [_key(i) for i in items]
    if len(set(items)) != len(items):
        raise NotAnAssignment(_t("assign.items_repeat"))
    caps = {}
    for r, c in (capacities or {}).items():
        if not isinstance(c, int) or isinstance(c, bool) or c < 0:
            raise NotAnAssignment(_t("assign.bad_capacity", receiver=r, value=c))
        caps[_key(r)] = c
    amap = {_key(k): v for k, v in (allowed or {}).items()}
    allow = {}
    for i in items:
        rs = [_key(r) for r in amap.get(i, [])]
        unknown = [r for r in rs if r not in caps]
        if unknown:
            raise NotAnAssignment(_t("assign.unknown_receiver", item=i,
                                     receivers=", ".join(unknown[:4])))
        allow[i] = sorted(set(rs))
    extra = [k for k in (allowed or {}) if _key(k) not in set(items)]
    if extra:
        raise NotAnAssignment(_t("assign.unknown_item",
                                 items=", ".join(map(str, extra[:4]))))
    return items, allow, caps


def solve(items, allow, caps):
    """A maximum assignment `{item: receiver}` and its Hall set `U`.

    Augmenting paths on the bipartite graph with receiver capacities (a max
    flow with unit item edges); `U` is the receivers reachable from an
    unassigned item, or from the source side of the minimum cut, in the
    residual graph -- the standard reading, and the verifier does not rely
    on it: it recounts the bound.
    """
    assign = {}
    load = {r: 0 for r in caps}
    holders = {r: [] for r in caps}

    def augment(start):
        # BFS from an unassigned item over: item -> allowed receiver;
        # a receiver with room ends the path; a full one -> an item it holds.
        prev_r, prev_i = {}, {start: None}
        queue = deque([start])
        while queue:
            i = queue.popleft()
            for r in allow[i]:
                if r in prev_r:
                    continue
                prev_r[r] = i
                if load[r] < caps[r]:
                    # Walk back, flipping the path: each item moves to the
                    # receiver after it, freeing its old place for the item
                    # before it. Only the END receiver gains a load.
                    load[r] += 1
                    while True:
                        item = prev_r[r]
                        old = assign.get(item)
                        assign[item] = r
                        holders[r].append(item)
                        if old is None:
                            return True
                        holders[old].remove(item)
                        r = old
                for j in holders[r]:
                    if j not in prev_i:
                        prev_i[j] = r
                        queue.append(j)
        return False

    for i in items:
        if allow[i]:
            augment(i)

    # Hall set: receivers reachable in the residual graph from any item left
    # unassigned (through full receivers and the items they hold).
    seen_r, seen_i = set(), set()
    queue = deque(i for i in items if i not in assign)
    seen_i.update(queue)
    while queue:
        i = queue.popleft()
        for r in allow[i]:
            if r not in seen_r:
                seen_r.add(r)
                for j in holders[r]:
                    if j not in seen_i:
                        seen_i.add(j)
                        queue.append(j)
    return assign, sorted(seen_r)


def bound(items, allow, caps, U) -> dict:
    """`cap(U) + |items not confined to U|`, and its two parts."""
    U = set(U)
    confined = [i for i in items if set(allow[i]) <= U]
    return {"capacity": sum(caps[r] for r in U), "not_confined":
            len(items) - len(confined), "confined": len(confined),
            "value": sum(caps[r] for r in U) + len(items) - len(confined)}


def check(payload) -> dict:
    """Recount everything a certificate says. Returns `{ok, problems, size,
    bound}`; the verifier and the engine read the data the same way."""
    problems = []
    try:
        items, allow, caps = normalise(payload["items"], payload["allowed"],
                                       payload["capacities"])
    except (NotAnAssignment, KeyError, TypeError, AttributeError) as e:
        return {"ok": False, "problems": [str(e)], "legal": [str(e)],
                "hall": [], "size": 0, "bound": None}
    assign = {str(k): str(v) for k, v in (payload.get("assignment") or {}).items()}
    for i, r in assign.items():
        if i not in allow:
            problems.append(_t("assign.check.unknown_item", item=i))
        elif r not in allow[i]:
            problems.append(_t("assign.check.not_allowed", item=i, receiver=r))
    load = {}
    for r in assign.values():
        load[r] = load.get(r, 0) + 1
    over = sorted(r for r, n in load.items() if n > caps.get(r, 0))
    if over:
        problems.append(_t("assign.check.overload", receivers=", ".join(over[:4])))
    size = len(assign)
    if int(payload.get("size", size)) != size:
        problems.append(_t("assign.check.size", declared=payload.get("size"),
                           actual=size))
    hall = []
    U = [str(r) for r in (payload.get("hall") or {}).get("U", [])]
    if any(r not in caps for r in U):
        hall.append(_t("assign.check.unknown_receiver"))
        U = [r for r in U if r in caps]
    b = bound(items, allow, caps, U)
    declared = payload.get("hall") or {}
    for key in ("capacity", "not_confined", "value"):
        if declared.get(key) is not None and int(declared[key]) != b[key]:
            hall.append(_t("assign.check.declared", field=key,
                           declared=declared[key], actual=b[key]))
    if b["value"] != size:
        hall.append(_t("assign.check.not_tight", size=size, bound=b["value"]))
    return {"ok": not problems and not hall, "problems": problems + hall,
            "legal": problems, "hall": hall, "size": size, "bound": b}


# --- physical conflicts: a matching per receiver -----------------------------
#
# Assigning bases to hosts is not always an ordinary capacitated assignment:
# the bases on ONE host must also be pairwise disjoint in what they use (two
# triangle bases on a host may not reuse a spoke). An aggregate capacity does
# not see that, and the flow above can be OPTIMAL for the relaxation while
# repeating a spoke -- a witness that is not a physical packing at all.


def normalise_resources(items, resources):
    """`{item: sorted resource names}`; every key an item."""
    out = {}
    known = set(items)
    for k, rs in (resources or {}).items():
        if _key(k) not in known:
            raise NotAnAssignment(_t("assign.unknown_item", items=_key(k)))
        out[_key(k)] = sorted({_key(r) for r in rs})
    return {i: out.get(i, []) for i in items}


def collisions(assign, resources) -> list:
    """`[(receiver, resource, [items])]`: a resource used twice on one
    receiver. Empty means the assignment is physical."""
    use = {}
    for i, r in assign.items():
        for s in resources.get(i, []):
            use.setdefault((r, s), []).append(i)
    return sorted((r, s, sorted(its)) for (r, s), its in use.items() if len(its) > 1)


def solve_physical(items, allow, caps, resources, seconds=30):
    """A largest assignment with no collision, by a 0-1 program -- the
    PROPOSER. Its optimality is NOT certified here: the certificate holds the
    assignment (checked by counting) and the relaxation's Hall bound, and
    says whether they meet. Returns `{item: receiver}` or None."""
    import pulp

    from .engines.lp import _cbc, _new_var

    prob = pulp.LpProblem("physical", pulp.LpMaximize)
    # through `lp`'s adapter: PuLP 4 makes variables on the problem, and
    # refuses `LpVariable(..., cat=...)` -- what CI's newest PuLP said here
    x = {(i, r): _new_var(prob, "x_{}_{}".format(k, j), 0, 1, pulp.LpBinary)
         for k, i in enumerate(items) for j, r in enumerate(sorted(caps))
         if r in allow[i]}
    prob += pulp.lpSum(x.values())
    for i in items:
        row = [v for (a, _r), v in x.items() if a == i]
        if row:
            prob += pulp.lpSum(row) <= 1
    for r in caps:
        col = [v for (_i, b), v in x.items() if b == r]
        if col:
            prob += pulp.lpSum(col) <= caps[r]
        by_res = {}
        for (i, b), v in x.items():
            if b == r:
                for s in resources.get(i, []):
                    by_res.setdefault(s, []).append(v)
        for vs in by_res.values():
            if len(vs) > 1:
                prob += pulp.lpSum(vs) <= 1
    solver = _cbc(max(1, int(seconds)))
    if solver is None:
        return None
    try:
        prob.solve(solver)
    except Exception:  # noqa: BLE001 -- no solver: no proposal
        return None
    got = {i: r for (i, r), v in x.items() if (v.value() or 0) > 0.5}
    # Whatever the solver said, the proposal is kept only if it IS physical.
    return got if not collisions(got, resources) else None


def check_physical(payload) -> list:
    """What is wrong with the PHYSICAL half of a payload that declares
    `resources`: the physical assignment legal, within capacity, and with no
    resource repeated on a receiver; `[]` when nothing is."""
    problems = []
    try:
        items, allow, caps = normalise(payload["items"], payload["allowed"],
                                       payload["capacities"])
        res = normalise_resources(items, payload.get("resources"))
    except (NotAnAssignment, KeyError, TypeError, AttributeError) as e:
        return [str(e)]
    phys = (payload.get("physical") or {})
    got = {str(k): str(v) for k, v in (phys.get("assignment") or {}).items()}
    for i, r in got.items():
        if i not in allow:
            problems.append(_t("assign.check.unknown_item", item=i))
        elif r not in allow[i]:
            problems.append(_t("assign.check.not_allowed", item=i, receiver=r))
    load = {}
    for r in got.values():
        load[r] = load.get(r, 0) + 1
    over = sorted(r for r, n in load.items() if n > caps.get(r, 0))
    if over:
        problems.append(_t("assign.check.overload", receivers=", ".join(over[:4])))
    for r, s, its in collisions(got, res)[:3]:
        problems.append(_t("assign.check.collision", receiver=r, resource=s,
                           items=", ".join(its)))
    if int(phys.get("size", len(got))) != len(got):
        problems.append(_t("assign.check.size", declared=phys.get("size"),
                           actual=len(got)))
    return problems


# --- weights: the best assignment, not the largest ---------------------------
#
# The other half of the certificate is LP duality with nothing left of the LP:
# a number `u` per item and `v >= 0` per receiver with `u_i + v_r >= w_ir` on
# every allowed pair. Whatever is placed then weighs at most
# `sum u + sum cap * v`, and an assignment of that weight is the best. `u` is
# also `>= 0` unless every item has to be placed.


def normalise_weights(items, allow, weights):
    """`{item: {receiver: Fraction}}` over the allowed pairs. A weight is
    given per item (the same everywhere) or per item and receiver."""
    from .exact import to_fraction

    given = {_key(k): v for k, v in (weights or {}).items()}
    extra = sorted(set(given) - set(items))
    if extra:
        raise NotAnAssignment(_t("assign.unknown_item", items=", ".join(extra[:4])))
    out = {}
    for i in items:
        w = given.get(i)
        by = {_key(r): x for r, x in w.items()} if isinstance(w, dict) else None
        if by is not None and set(by) - set(allow[i]):
            raise NotAnAssignment(_t("assign.weight_not_allowed", item=i,
                                     receivers=", ".join(sorted(set(by) - set(allow[i]))[:4])))
        out[i] = {}
        for r in allow[i]:
            x = w if by is None else by.get(r)
            if x is None:
                raise NotAnAssignment(_t("assign.weight_missing", item=i, receiver=r))
            try:
                out[i][r] = to_fraction(x)
            except (TypeError, ValueError, ZeroDivisionError):
                raise NotAnAssignment(_t("assign.weight_bad", item=i, receiver=r,
                                         value=repr(x))) from None
    return out


def solve_weighted(items, allow, caps, w, complete=False):
    """The assignment of greatest weight, and potentials that prove it:
    `(assignment, u, v)`; None when every item has to be placed and cannot.

    One item more at a time along a best augmenting path; exact throughout.
    The potentials are then read off the difference constraints of
    complementary slackness, which have a solution exactly at an optimum."""
    from .budget import tick

    got, load = {}, {r: 0 for r in caps}
    holders = {r: set() for r in caps}
    while True:
        # Best gain of ending an augmenting path at each receiver, from any
        # item not placed: over `item -> receiver` gain w, back over the one
        # it holds, minus its weight there. No positive cycle at an optimum
        # for this size, so relaxing settles.
        gain, via = {}, {}
        work = deque()
        for i in items:
            if i not in got:
                for r in allow[i]:
                    if r not in gain or w[i][r] > gain[r]:
                        gain[r], via[r] = w[i][r], i
                        work.append(r)
        while work:
            r = work.popleft()
            tick(64)
            for j in list(holders[r]):
                back = gain[r] - w[j][r]
                for q in allow[j]:
                    if q != r and (q not in gain or back + w[j][q] > gain[q]):
                        gain[q], via[q] = back + w[j][q], j
                        work.append(q)
        ends = [r for r in gain if load[r] < caps[r]]
        if not ends:
            break
        r = max(ends, key=lambda q: (gain[q], q))
        if not complete and gain[r] <= 0:
            break
        load[r] += 1
        while True:
            j = via[r]
            old = got.get(j)
            got[j] = r
            holders[r].add(j)
            if old is None:
                break
            holders[old].discard(j)
            r = old
    if complete and len(got) < len(items):
        return None
    # Shortest distances solve `y[b] <= y[a] + c`: `v_r = y[r]`, `u_i = -y[i]`
    # and "0" stands for zero.
    edges = []
    for i in items:
        for r in allow[i]:
            edges.append((("r", r), ("i", i), -w[i][r]))       # u + v >= w
        if i in got:
            edges.append((("i", i), ("r", got[i]), w[i][got[i]]))  # tight
        else:
            edges.append((("i", i), "0", 0))                   # u <= 0
        if not complete:
            edges.append(("0", ("i", i), 0))                   # u >= 0
    for r in caps:
        edges.append((("r", r), "0", 0))                       # v >= 0
        if load[r] < caps[r]:
            edges.append(("0", ("r", r), 0))                   # v <= 0
    y = {x: 0 for a, b, _c in edges for x in (a, b)}
    y["0"] = 0
    for _round in range(len(y) + 1):
        moved = False
        for a, b, c in edges:
            tick(1024)
            if y[a] + c < y[b]:
                y[b] = y[a] + c
                moved = True
        if not moved:
            break
    zero = y["0"]
    return (got, {i: zero - y[("i", i)] for i in items if ("i", i) in y},
            {r: y[("r", r)] - zero for r in caps})


def check_weighted(p) -> dict:
    """Recount a weighted assignment: `{legal, dual, value, bound}`, the first
    two lists of what is wrong. For `sense: min` the weights are costs, every
    item is placed, and the inequalities turn round."""
    from fractions import Fraction

    legal, dual = [], []
    try:
        items, allow, caps = normalise(p["items"], p["allowed"], p["capacities"])
        w = normalise_weights(items, allow, p["weights"])
        sign = {"max": 1, "min": -1}[p["sense"]]
        complete = p["complete"]
        if not isinstance(complete, bool) or (sign < 0 and not complete):
            raise NotAnAssignment(_t("assign.min_complete"))
        got = {str(k): str(v) for k, v in p["assignment"].items()}
        u = {str(k): Fraction(v) for k, v in p["potentials"]["items"].items()}
        v = {str(k): Fraction(x) for k, x in p["potentials"]["receivers"].items()}
    except (NotAnAssignment, KeyError, TypeError, AttributeError, ValueError,
            ZeroDivisionError) as e:
        return {"legal": [str(e) or type(e).__name__], "dual": [], "value": None,
                "bound": None}
    load = {}
    for i, r in got.items():
        if i not in allow:
            legal.append(_t("assign.check.unknown_item", item=i))
        elif r not in allow[i]:
            legal.append(_t("assign.check.not_allowed", item=i, receiver=r))
        load[r] = load.get(r, 0) + 1
    over = sorted(r for r, n in load.items() if n > caps.get(r, 0))
    if over:
        legal.append(_t("assign.check.overload", receivers=", ".join(over[:4])))
    if complete and set(got) != set(items):
        legal.append(_t("assign.check.incomplete", n=len(set(items) - set(got))))
    value = None if legal else sum((w[i][r] for i, r in got.items()), Fraction(0))
    bound = None
    if set(u) != set(items) or set(v) != set(caps):
        dual.append(_t("assign.check.potentials"))
    else:
        for r in caps:
            if v[r] * sign < 0:
                dual.append(_t("assign.check.potential_sign", name=r))
        for i in items:
            if not complete and u[i] < 0:
                dual.append(_t("assign.check.potential_sign", name=i))
            for r in allow[i]:
                if (u[i] + v[r] - w[i][r]) * sign < 0:
                    dual.append(_t("assign.check.pair", item=i, receiver=r))
        bound = sum(u.values(), Fraction(0)) + sum(
            (caps[r] * v[r] for r in caps), Fraction(0))
    return {"legal": legal, "dual": dual, "value": value, "bound": bound}
