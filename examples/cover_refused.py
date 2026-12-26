"""cover: a partition that is not one, refused with something to keep.

Five elements, three parts. `3` is in two of them and `5` in none. The answer
is REFUTED, and it comes with a certificate like an acceptance does: the
same data, and the elements at fault, which `verify` finds again by counting.

    certo cover examples/cover_refused.py --cert out/not_a_cover.json
    certo verify out/not_a_cover.json
"""
from certo import CoverSpec


def spec():
    return CoverSpec(universe=[1, 2, 3, 4, 5],
                     parts=[[1, 2], [3, 4], [3]])
