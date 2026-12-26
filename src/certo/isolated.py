"""A solver call that ends when its budget does.

z3 looks at its clock between steps, and on integer products a single step can
take seconds: two seconds asked became fifty in a user's run, and half a
second becomes five to nine here, on a question that closes in ten
milliseconds under another random seed. Neither a timeout nor an interrupt
reaches it. A process can be killed, so on that fragment -- and only there,
since starting one costs a third of a second -- the call runs in children:
three settings of the same solver side by side, the first answer taken, all
of them stopped when the time is up.

The children run this module. They decide the same formulas with the same
solver certo would have used here; which of them answered is not recorded,
because it changes nothing about the answer.
"""
from __future__ import annotations

import json
import os
import queue
import subprocess
import sys
import threading
import time

from . import clock

#: the same solver under different settings; its run times on this fragment
#: have tails long enough that three tries beat one try three times as long.
#: `plain` asserts the formulas instead of assuming them, which lets z3 choose
#: its route for the fragment: it finds models the other two do not
SETTINGS = ({"arith.solver": 2}, {"random_seed": 1}, {"plain": True})

#: seconds allowed for a child to start, beside the budget of the question
START_S = 15.0


def risky(formulas) -> bool:
    """Do integers get multiplied together? That is where z3's clock stops
    being read; the linear and the real cases answer to theirs."""
    from . import hardness

    try:
        th = hardness.report({str(i): f for i, f in enumerate(formulas)})["theory"]
    except Exception:  # noqa: BLE001 -- a reading, never a failure
        return False
    return th in ("NIA", "NIRA")


class Answer:
    """`status`: `sat`, `unsat` or `unknown`, with `reason` for the last;
    `core` and `clash`: indices, when they were asked for; `model`: the
    numbers found, by constant, in SMT-LIB2."""

    def __init__(self, status="unknown", reason="timeout"):
        self.status, self.reason = status, reason
        self.core = self.clash = self.model = None

    # what `VerifyReport.undecide` asks of a solver
    def reason_unknown(self):
        return self.reason


def decide(formulas, limits, core=False, hypotheses=None) -> Answer:
    """Is the conjunction satisfiable? Within `limits.timeout_ms` and what is
    left of the run, whatever z3 is doing by then. With `core`, a shrunk
    unsat core -- as far as the budget allowed -- and, over the first
    `hypotheses` formulas, whether those clash by themselves."""
    from .z3util import smt2

    ms = clock.cap_ms(limits.timeout_ms)
    job = {"smt2": formulas if isinstance(formulas, str) else smt2(*formulas),
           "timeout": ms, "rlimit": limits.rlimit,
           "memory": limits.max_memory_mb, "core": bool(core),
           "hypotheses": hypotheses}
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONPATH=os.pathsep.join(
        [root] + [p for p in [os.environ.get("PYTHONPATH")] if p]))
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    said = queue.Queue()
    kids = []

    def listen(k, p):
        for line in p.stdout:
            try:
                said.put((k, json.loads(line)))
            except ValueError:
                pass
        said.put((k, None))

    out = Answer()
    try:
        for k, extra in enumerate(SETTINGS):
            p = subprocess.Popen([sys.executable, "-m", "certo.isolated"],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                 stderr=subprocess.DEVNULL, text=True,
                                 encoding="utf-8", env=env, creationflags=flags)
            kids.append(p)
            threading.Thread(target=listen, args=(k, p), daemon=True).start()
            try:
                p.stdin.write(json.dumps(dict(job, settings=extra)))
                p.stdin.close()
            except OSError:
                pass  # it ended before reading; `listen` reports it
        end = time.monotonic() + START_S
        ready, gone, winner = False, set(), None
        while True:
            left = end - time.monotonic()
            if left <= 0:
                break
            try:
                k, msg = said.get(timeout=left)
            except queue.Empty:
                break
            if msg is None:
                gone.add(k)
                if k == winner or len(gone) == len(kids):
                    break
                continue
            if "ready" in msg and not ready:
                # the budget is the question's, not the interpreter's start
                ready, end = True, time.monotonic() + ms / 1000
            if winner is None and msg.get("status") in ("sat", "unsat"):
                winner, out.status, out.reason = k, msg["status"], ""
                out.model = msg.get("model")
                if not core or out.status == "sat":
                    break
            elif winner is None and msg.get("status") == "unknown":
                out.reason = msg.get("reason") or "unknown"
            if k == winner:
                out.core = msg.get("core", out.core)
                out.clash = msg.get("clash", out.clash)
        return out
    finally:
        for p in kids:
            if p.poll() is None:
                p.kill()
        for p in kids:
            try:
                p.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass


def with_model(formulas, answer, limits):
    """A solver holding the model a child found: its numbers pinned, so that
    what is left to decide is arithmetic on constants. `(answer, solver)`."""
    import z3

    from .z3util import free_consts

    s = z3.Solver()
    limits.apply_to(s)
    s.add(*formulas)
    for c in free_consts(*formulas):
        val = (answer.model or {}).get(str(c))
        if val is not None:
            s.add(z3.parse_smt2_string("(assert (= c {}))".format(val),
                                       decls={"c": c.decl()}))
    return s.check(), s


def solver_for(formulas, setting, limits):
    """`check(indices)` and the solver behind it, under one setting."""
    import z3

    def fresh(new):
        s = new()
        limits.apply_to(s)
        for key, val in setting.items():
            if key != "plain":
                s.set(key, val)
        return s

    if setting.get("plain"):
        def check(idx):
            s = fresh(z3.Solver)
            s.add(*[formulas[i] for i in idx])
            return s.check(), s, list(idx)
        return check

    s = fresh(z3.SimpleSolver)
    ps = [z3.FreshBool("certo_ind") for _ in formulas]
    for p, f in zip(ps, formulas):
        s.add(z3.Implies(p, f))
    where = {p.get_id(): i for i, p in enumerate(ps)}

    def check(idx):
        r = s.check(*[ps[i] for i in idx])
        core = sorted(where[x.get_id()] for x in s.unsat_core()
                      if x.get_id() in where) if r == z3.unsat else None
        return r, s, core
    return check


def _child():
    import z3

    from .limits import Limits

    job = json.loads(sys.stdin.read())

    def say(**kw):
        print(json.dumps(kw), flush=True)

    fs = list(z3.parse_smt2_string(job["smt2"]))
    check = solver_for(fs, job["settings"], Limits(
        timeout_ms=job["timeout"], rlimit=job["rlimit"],
        max_memory_mb=job["memory"]))
    say(ready=True)
    r, s, got = check(range(len(fs)))
    if r == z3.unknown:
        say(status="unknown", reason=s.reason_unknown())
        return
    if r == z3.sat:
        from .z3util import free_consts

        m = s.model()
        say(status="sat", model={
            str(c): m.eval(c, model_completion=True).sexpr()
            for c in free_consts(*fs) if z3.is_arith(c) or z3.is_bool(c)})
        return
    say(status="unsat", core=got)
    if not job["core"]:
        return

    def shrink(idx, key):
        for i in list(idx):
            trial = [k for k in idx if k != i]
            if check(trial)[0] == z3.unsat:
                idx = trial
                say(**{key: idx})

    shrink(got, "core")
    n = job["hypotheses"] or 0
    if n:
        r, _s, clash = check(range(n))
        if r == z3.unsat:
            say(clash=clash)
            shrink(clash, "clash")


if __name__ == "__main__":
    _child()
