"""closure: the Birkhoff diamond is reducible, by Kempe switches alone.

Four vertices of degree five, two of them adjacent to the other two, sit
inside a ring of six. In the dual, colouring the map is colouring the edges
of a cubic planar graph with three colours, and the ring is six ends in
cyclic order. A colouring of the ends either extends to the inside -- 16 of
the 31 do -- or some pair of colours can be switched, however the outside
joins the ends, to reach one that does or one already settled.

Every colouring gets there, so no smallest counterexample to the four colour
theorem contains this configuration (Birkhoff, 1913). `verify` generates the
31 colourings, all the noncrossing pairings and every switch again; that the
outside answers with a noncrossing pairing is planarity, and is yours.

    certo closure examples/closure_birkhoff.py --cert out/birkhoff.json
    certo verify out/birkhoff.json
    certo export out/birkhoff.json --lean --out out/Birkhoff.lean
"""
from certo import ClosureSpec

#: the triangles of the configuration, as the edges each one has: a number is
#: an edge of the ring (a position), a name an edge inside
TRIANGLES = [
    [0, "0A", "1A"], [1, "1A", "2A"], [2, "2B", "3B"], [3, "3D", "4D"],
    [4, "4D", "5D"], [5, "0C", "5C"],
    ["2A", "2B", "AB"], ["3B", "3D", "BD"], ["5C", "5D", "CD"],
    ["0A", "0C", "AC"], ["AB", "BC", "AC"], ["BD", "BC", "CD"],
]


def spec():
    return ClosureSpec(
        title="the Birkhoff diamond",
        positions=6, colours=3, responses="noncrossing",
        targets="all",
        initial={"extends": {"vertices": TRIANGLES}, "among": "states"},
    )
