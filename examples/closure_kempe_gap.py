"""closure: where Kempe's proof of the four colour theorem breaks.

A vertex of degree five inside a ring of five. Kempe (1879) argued that two
switches always free a colour for it; Heawood found the gap eleven years
later. Here the gap is a certificate: five colourings of the ring that do not
extend, and for each of them and each pair of colours a way the outside can
join the ends so that EVERY switch lands on one of the five again.

So the answer is REFUTED -- the switches do not do it -- and not that the
theorem is false. With degree four in place of five it closes.

    certo closure examples/closure_kempe_gap.py
"""
from certo import ClosureSpec


def spec(degree=5):
    return ClosureSpec(
        title="a vertex of degree {}".format(degree),
        positions=degree, colours=3, responses="noncrossing",
        targets="all",
        initial={"extends": {"vertices": [
            [i, "s{}".format(i), "s{}".format((i + 1) % degree)]
            for i in range(degree)]}, "among": "states"},
    )
