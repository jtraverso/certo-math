"""assign with weights: the best assignment, and the prices that prove it.

Four jobs, three machines, a profit for each job on each machine that may
run it. The largest assignment places all four; the best one is a question
about profit. The certificate holds a price per job and per machine slot, with
job + machine >= profit on every allowed pair. So no assignment earns more
than all the prices together -- and the one given earns exactly that.

    certo assign examples/assignment_weighted.py
"""
from certo import AssignmentSpec


def spec():
    return AssignmentSpec(
        title="four jobs, three machines",
        items=["cut", "drill", "paint", "pack"],
        allowed={"cut": ["m1", "m2"], "drill": ["m1", "m3"],
                 "paint": ["m1"], "pack": ["m2", "m3"]},
        capacities={"m1": 1, "m2": 1, "m3": 2},
        weights={"cut": {"m1": 9, "m2": "13/2"}, "drill": {"m1": 8, "m3": 5},
                 "paint": 4, "pack": {"m2": 7, "m3": "5/2"}},
    )
