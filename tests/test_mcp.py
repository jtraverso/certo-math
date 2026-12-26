"""MCP server tests. `python tests/test_mcp.py`, or with pytest."""
from __future__ import annotations
# A test that leaves a question unsettled would otherwise append it to the
# coverage log of whoever runs the suite -- which is how two test runs ended
# up counted as real use in the first reading of one. Callers that chose a
# file keep it.
import os as _os  # noqa: E402
import tempfile as _tempfile  # noqa: E402
_os.environ.setdefault("CERTO_COVERAGE_FILE", _os.path.join(
    _tempfile.mkdtemp(prefix="certo_test_coverage_"), "coverage.jsonl"))

import json
import os
import tempfile
from pathlib import Path

import anyio

_WS = tempfile.mkdtemp(prefix="certo_mcp_")
os.environ["CERTO_WORKSPACE"] = _WS

from certo.mcp_server import mcp  # noqa: E402

AMGM = """
import z3
from certo import Spec
def spec():
    a, b, c, t = z3.Reals("a b c t")
    s = Spec()
    s.assume("a_pos", a > 0); s.assume("b_pos", b > 0); s.assume("c_pos", c > 0)
    s.assume("ruido", t == 42)
    s.claim((a+b)*(b+c)*(a+c) >= 8*a*b*c)
    return s
"""

RAMSEY = """
from itertools import combinations
from certo import CNF, CNFSpec
N = %d
def spec():
    cnf = CNF(title="R33")
    def x(i, j): return cnf.var("e%%d_%%d" %% (min(i,j), max(i,j)))
    for i, j in combinations(range(N), 2): x(i, j)
    for t in combinations(range(N), 3):
        a, b, c = x(t[0],t[1]), x(t[0],t[2]), x(t[1],t[2])
        cnf.add(-a,-b,-c); cnf.add(a,b,c)
    return CNFSpec(cnf=cnf)
"""


async def call(name, args):
    r = await mcp.call_tool(name, args)
    sc = getattr(r, "structuredContent", None)
    if sc is not None:
        return sc.get("result", sc) if isinstance(sc, dict) else sc
    text = r.content[0].text
    try:
        return json.loads(text)
    except json.JSONDecodeError:
        return text


def run(coro):
    return anyio.run(lambda: coro)


# ---------------------------------------------------------------------------


def test_every_command_is_exposed():
    tools = {t.name for t in run(mcp.list_tools())}
    expected = {"prove", "check", "core", "synth", "opt", "cases", "enum",
                "sweep", "shrink", "bisect", "verify", "export", "dsl_guide"}
    assert expected <= tools, expected - tools


def test_dsl_guide_covers_every_spec_type():
    guide = run(call("dsl_guide", {}))
    text = guide if isinstance(guide, str) else json.dumps(guide)
    for t in ("Spec", "SynthSpec", "LPSpec", "CNFSpec", "SweepSpec", "BisectSpec"):
        assert t in text


def test_inline_spec_then_verify_by_path():
    out = run(call("core", {"spec_source": AMGM}))
    assert out["verdict"] == "proved"
    assert out["meta"]["hypotheses_dropped"] == ["ruido"]

    path = out["certificate"]["path"]
    assert (Path(_WS) / path).exists()
    assert run(call("verify", {"certificate_path": path}))["ok"]


def test_certificates_go_to_disk_not_into_the_response():
    out = run(call("cases", {"spec_source": RAMSEY % 7}))
    assert out["verdict"] == "proved"

    blob = json.dumps(out)
    assert "p cnf" not in blob          # the DIMACS does not travel
    assert len(blob) < 4000             # the response stays small
    cert = json.loads((Path(_WS) / out["certificate"]["path"]).read_text("utf-8"))
    assert "dimacs" in cert["payload"] and cert["payload"]["proof"]


def test_refusal_outside_the_workspace():
    """Every path the running platform can use to leave the workspace.

    A backslash escapes a directory on Windows and is a legal character in a
    POSIX filename, so `..\\..\\secret.json` names a file INSIDE the
    workspace there and correctly draws no refusal. Asserting otherwise tested
    Windows semantics on a Linux runner, which is the failure that found this.
    """
    escapes = ["../../etc/passwd", "../" * 6 + "secret.json",
               str(Path(tempfile.gettempdir()).resolve() / "outside.json")]
    if os.name == "nt":
        escapes.append("..\\..\\secret.json")

    for bad in escapes:
        out = run(call("verify", {"certificate_path": bad}))
        assert out.get("ok") is False, bad
        assert "workspace" in out["error"].lower(), (bad, out)
        assert out["hint"]


def test_a_backslash_name_stays_inside_the_workspace_on_posix():
    """Not a refusal, and not a hole: it is a filename, and it is confined."""
    from certo.mcp_server import _resolve, _workspace

    if os.name == "nt":
        return                      # there it is a traversal, tested above
    inside = _resolve("..\\..\\secret.json")
    assert _workspace() in inside.parents


def test_wrong_spec_type_is_rejected_with_an_actionable_message():
    """The SDK turns any exception into "Error executing tool X" and swallows
    the reason; a model reading that cannot fix its spec. The server returns
    the error as DATA, hint included."""
    out = run(call("cases", {"spec_source": AMGM}))   # returns a Spec, not a CNFSpec
    assert out.get("ok") is False
    assert "CNFSpec" in out["error"] and "Spec" in out["error"]
    assert "dsl_guide" in out["hint"]


def test_a_broken_spec_reports_the_python_error():
    out = run(call("prove", {"spec_source": "def spec(): return no_existe"}))
    assert out.get("ok") is False
    assert out["error_type"] == "NameError"
    assert out["hint"]


def test_missing_spec_function_is_explained():
    out = run(call("prove", {"spec_source": "x = 1"}))
    assert out.get("ok") is False
    assert "spec()" in out["error"]
    assert "def spec()" in out["hint"]


def test_big_lists_are_capped():
    out = run(call("enum", {"n": 6, "filters": ["connected"]}))
    assert out["graphs_total"] == 112
    assert len(out["graphs_sample"]) <= 10


def test_bisect_over_mcp_computes_ramsey():
    src = RAMSEY % 0  # placeholder, replaced below
    src = """
from itertools import combinations
from certo import CNF, CNFSpec, BisectSpec
def build(n):
    cnf = CNF()
    def x(i, j): return cnf.var("e%d_%d" % (min(i,j), max(i,j)))
    for i, j in combinations(range(n), 2): x(i, j)
    for t in combinations(range(n), 3):
        a, b, c = x(t[0],t[1]), x(t[0],t[2]), x(t[1],t[2])
        cnf.add(-a,-b,-c); cnf.add(a,b,c)
    return CNFSpec(cnf=cnf)
def spec():
    return BisectSpec(build=build, lo=3, hi=8, integer=True)
"""
    out = run(call("bisect", {"spec_source": src}))
    assert out["meta"]["threshold"] == 6
    assert run(call("verify", {"certificate_path": out["certificate"]["path"]}))["ok"]


def test_farkas_returns_the_multipliers_and_the_lean_line():
    src = """
import z3
from certo import Spec
def spec():
    x, y, z = z3.Reals("x y z")
    s = Spec()
    s.assume("x_ge_1", x >= 1)
    s.assume("y_ge_1", y >= 1)
    s.assume("noise", z <= 100)
    s.claim(x + y >= 2)
    return s
"""
    out = run(call("farkas", {"spec_source": src}))
    assert out["verdict"] == "proved"
    assert set(out["multipliers"]) == {"x_ge_1", "y_ge_1", "__goal__"}
    assert out["lean"] == "linarith [x_ge_1, y_ge_1]"
    rep = run(call("verify", {"certificate_path": out["certificate"]["path"]}))
    assert rep["ok"] and rep["solver_free"]


def test_farkas_nonlinear_is_opt_in_and_says_so():
    src = """
import z3
from certo import Spec
def spec():
    a, b = z3.Reals("a b")
    s = Spec()
    s.claim(a * a + b * b >= 2 * a * b)
    return s
"""
    off = run(call("farkas", {"spec_source": src}))
    assert off["status"] == "out_of_theory"
    assert "nonlinear" in off["detail"]

    on = run(call("farkas", {"spec_source": src, "nonlinear": True}))
    assert on["verdict"] == "proved"
    assert "sq_a_b" in on["multipliers"]
    assert run(call("verify", {"certificate_path": on["certificate"]["path"]}))["ok"]

def test_compose_over_mcp_reports_bridges_and_unused_lemmas():
    import json as _json
    import os
    from pathlib import Path

    from certo import Limits, Spec
    from certo.engines import smt

    ws = Path(os.environ["CERTO_WORKSPACE"])
    (ws / "certs").mkdir(exist_ok=True)
    import z3

    x = z3.Real("x")
    src = Spec()
    src.assume("h", x >= 1)
    src.claim(x >= 1)
    sub = smt.prove(src, Limits(timeout_ms=10_000)).certificate
    (ws / "certs" / "bridge.json").write_text(
        _json.dumps(sub.to_dict()), encoding="utf-8")

    spec_src = """
import z3
from certo import ProofSpec, Spec
k = z3.Int("k")
def spec():
    p = ProofSpec(title="mcp compose")
    p.assume("k_ge_6", k >= 6)
    p.lemma("finite", certificate="certs/bridge.json", states=(k <= 10),
            bridge="checked exhaustively")
    sub = Spec(); sub.assume("h", k >= 6); sub.claim(k >= 0)
    p.lemma("spare", proves=sub)
    p.conclude(z3.And(k >= 6, k <= 10))
    return p
"""
    out = run(call("compose", {"spec_source": spec_src, "timeout_ms": 60_000}))
    assert out["verdict"] == "proved", out
    assert out["bridges"] == ["finite"]
    assert out["unused"] == ["spare"]
    assert run(call("verify", {"certificate_path": out["certificate"]["path"]}))["ok"]

def _installed(module) -> bool:
    import importlib.util

    return importlib.util.find_spec(module) is not None


#: `bounds` needs an interval backend and `sos` needs numpy for the Gram
#: search. Both come from the `numerics` extra, and an install without it is a
#: supported configuration -- `doctor` says so, and the CI leg on 3.13 runs
#: exactly that way because it is the shape nobody tests by accident.
#:
#: These are not skips. A test that skips stops guarding; these assert the
#: RIGHT behaviour for the install at hand, which means the minimal install
#: gets checked too: the command has to report the gap and name what to add,
#: not fail in some other way.
HAS_INTERVALS = _installed("flint") or _installed("mpmath")
HAS_GRAM = _installed("numpy")


def test_bounds_over_mcp_settles_a_transcendental_claim():
    src = """
from certo import BoundSpec
def spec():
    return BoundSpec(value=lambda m: m.e / m.pi, claim=("<", "0.866"),
                     describe="e / pi", prec=64)
"""
    out = run(call("bounds", {"spec_source": src}))
    if not HAS_INTERVALS:
        # The minimal install has to say what is missing, not fail obscurely.
        assert out["status"] == "out_of_theory", out
        assert "python-flint" in out["detail"], out["detail"]
        assert out["certificate"] is None
        return
    assert out["verdict"] == "proved", out
    assert out["backend"]
    assert run(call("verify", {"certificate_path": out["certificate"]["path"]}))["ok"]


def test_bounds_over_mcp_reports_running_out_of_precision_as_such():
    src = """
from certo import BoundSpec
def spec():
    return BoundSpec(value=lambda m: m.exp(1) - m.e, claim=("!=", "0"),
                     prec=64, max_prec=256)
"""
    out = run(call("bounds", {"spec_source": src}))
    if not HAS_INTERVALS:
        # Without a backend there is no enclosure to exhaust. The command has
        # to say which it is: a missing capability and a budget that ran out
        # are different answers, and collapsing them is the thing this project
        # refuses everywhere else.
        assert out["status"] == "out_of_theory", out
        assert "python-flint" in out["detail"], out["detail"]
        assert out["certificate"] is None
        return
    assert out["status"] == "resource_exhausted"
    assert out["certificate"] is None

def test_a_bare_bool_sweep_never_summarises_as_plain_proved_over_mcp():
    """The model reads the summary, so the summary carries the level."""
    src = """
from certo import DomainSpec
def spec():
    return DomainSpec(items=list(range(20)), predicate=lambda i: i >= 0,
                      key=lambda i: "i=" + str(i))
"""
    out = run(call("sweep", {"spec_source": src}))
    assert out["verdict"] == "proved"
    assert out["predicate_level"] == "reproducible"
    assert out["meta"]["predicate_uncertified"] == 20

    rep = run(call("verify", {"certificate_path": out["certificate"]["path"]}))
    assert rep["ok"]
    # The warnings are the honesty layer; dropping them from the response is
    # the same overclaim in a different place.
    assert any("carry no certificate" in w for w in rep["warnings"])
    assert rep["method"] == "cli.verify.by_replay"


def test_mcp_certificates_carry_provenance_so_they_can_be_replayed():
    src = """
from certo import DomainSpec
def spec():
    return DomainSpec(items=list(range(8)), predicate=lambda i: True,
                      key=lambda i: "i=" + str(i))
"""
    out = run(call("sweep", {"spec_source": src}))
    rep = run(call("verify", {"certificate_path": out["certificate"]["path"]}))
    assert any("re-running" in c["check"] and c["ok"] for c in rep["checks"])

def test_the_algebra_tools_reach_the_model_over_mcp():
    ideal_src = """
import z3
from certo import IdealSpec
def spec():
    x, y = z3.Reals("x y")
    return IdealSpec(variables=["x", "y"],
                     equations=[x - 2, x - 3], claim=None)
"""
    out = run(call("ideal", {"spec_source": ideal_src}))
    assert out["verdict"] == "proved"
    assert out["cofactors"]
    rep = run(call("verify", {"certificate_path": out["certificate"]["path"]}))
    assert rep["ok"] and rep["solver_free"]
    assert any("COMPLEX" in w for w in rep["warnings"])

    sos_src = """
import z3
from certo import SOSSpec
def spec():
    x, y = z3.Reals("x y")
    return SOSSpec(variables=["x", "y"], poly=x*x - 2*x*y + y*y)
"""
    out = run(call("sos", {"spec_source": sos_src}))
    if not HAS_GRAM:
        # `sos` searches for the Gram matrix by eigendecomposition: without
        # numpy there is nothing to search with, and saying so is the answer
        # rather than a crash.
        assert out["status"] in ("out_of_theory", "unknown_solver"), out
        assert out["certificate"] is None
        return
    assert out["verdict"] == "proved" and out["squares"]
    assert run(call("verify", {"certificate_path": out["certificate"]["path"]}))["ok"]


def test_number_over_mcp_refuses_a_composite():
    ok = run(call("number", {"n": 1000003}))
    assert ok["verdict"] == "proved" and ok["witness"]
    bad = run(call("number", {"n": 561}))
    assert bad["verdict"] == "refuted"
    assert bad["certificate"] is None


def test_lint_reaches_the_model_before_the_compute_is_spent():
    """The one finding worth the round trip: a regime nobody is in."""
    src = """
import z3
from certo import Spec
def spec():
    x, y = z3.Reals("x y")
    s = Spec(title="a regime nobody is in")
    s.assume("x_big", x > 10)
    s.assume("y_ok", y > 0)
    s.assume("x_small", x < 1)
    s.claim(y * y >= 0)
    return s
"""
    rep = run(call("lint", {"spec_source": src}))
    assert rep["kind"] == "Spec" and rep["errors"] == 1
    clash = [f for f in rep["findings"] if f["key"] == "spec.vacuous"]
    assert len(clash) == 1
    assert "x_big" in clash[0]["text"] and "x_small" in clash[0]["text"]
    assert "y_ok" not in clash[0]["text"]


def test_status_over_mcp_reports_what_the_workspace_still_owes():
    """A model picking up a workspace has no memory of what was established."""
    src = """
import z3
from certo import Spec
def spec():
    a, b = z3.Reals("a b")
    s = Spec(title="squares are not negative")
    s.assume("a_pos", a > 0)
    s.claim((a - b) * (a - b) >= 0)
    return s
"""
    run(call("prove", {"spec_source": src}))
    rep = run(call("status", {}))
    assert rep["certificates"] >= 1
    assert isinstance(rep["owed"], list)
    assert isinstance(rep["hollow"], list)
    assert isinstance(rep["results"], list)
    # It reads rather than re-verifies unless asked, and says which it did.
    assert rep["verified"] is False


def test_status_over_mcp_carries_a_vacuous_proof_through_as_hollow():
    src = """
import z3
from certo import Spec
def spec():
    x = z3.Real("x")
    s = Spec(title="an empty regime")
    s.assume("too_big", x > 10)
    s.assume("too_small", x < 1)
    s.claim(x == 42)
    return s
"""
    out = run(call("prove", {"spec_source": src}))
    where = str(Path(out["certificate"]["path"]).parent)
    rep = run(call("status", {"directory": where}))
    hollow = " ".join(h["text"] for h in rep["hollow"])
    assert "too_big" in hollow and "too_small" in hollow



def test_check_over_mcp_can_ask_whether_the_regime_is_non_empty():
    """The flag has to reach the model: it is who writes claim(False)."""
    src = """
import z3
from certo import Spec
def spec():
    d, k = z3.Reals("dens kappa")
    s = Spec(title="a regime")
    s.assume("dens_ok", d > z3.RealVal(1)/4)
    s.assume("kappa_large", k >= 4)
    s.assume("sparse", d <= z3.RealVal(1)/2)
    s.claim(z3.BoolVal(False))
    return s
"""
    plain = run(call("check", {"spec_source": src}))
    assert plain["verdict"] == "unsatisfiable"
    assert "hypotheses-only" in plain["detail"]

    asked = run(call("check", {"spec_source": src, "hypotheses_only": True}))
    assert asked["verdict"] == "satisfiable"
    assert asked["certificate"]["kind"] == "model"



def test_eliminate_reaches_the_model_with_the_identity_attached():
    """A determinant nobody can check is a number somebody takes on faith."""
    src = """
import z3
from certo import EliminateSpec
def spec():
    s, t = z3.Reals("s t")
    return EliminateSpec(variables=["s", "t"],
                         equations=[t**3 + s*t + 1, t*t - s],
                         eliminate="t", title="condition on s")
"""
    out = run(call("eliminate", {"spec_source": src}))
    assert out["verdict"] == "satisfiable"
    assert out["meta"]["resultant"] == "-4*s^3 + 1"
    assert out["certificate"]["kind"] == "resultant"

    rep = run(call("verify", {"certificate_path": out["certificate"]["path"]}))
    assert rep["ok"] and rep["solver_free"]
    # The caveat travels with it: necessary always, sufficient only over an
    # algebraically closed field.
    assert any("algebraically closed" in w for w in rep["warnings"])



def test_parametric_reaches_the_model_as_a_statement_about_a_family():
    src = """
from fractions import Fraction
from certo import ParametricSpec
from certo.polynomials import Poly
RING = ("p",)
P = Poly.var(RING, "p")
K = lambda c: Poly.const(RING, c)
def spec():
    return ParametricSpec(
        parameters={"p": 10}, sense="max",
        objective={"a": K(1), "b": K(1)},
        constraints=[("big", {"a": K(2), "b": K(1)}, "<=", P * P),
                     ("small", {"b": K(3)}, "<=", P - K(5))],
        dual={"big": Fraction(1, 2), "small": Fraction(1, 3)},
        title="t")
"""
    out = run(call("parametric", {"spec_source": src}))
    assert out["verdict"] == "proved"
    assert "p >= 10" in out["meta"]["floor"]
    assert out["certificate"]["kind"] == "parametric_bound"

    rep = run(call("verify", {"certificate_path": out["certificate"]["path"]}))
    assert rep["ok"] and rep["solver_free"]
    assert any("integer optimum" in w for w in rep["warnings"])



def test_cover_reaches_the_model_and_refuses_a_double_cover():
    src = """
from itertools import combinations
from certo import CoverSpec
FANO = [(0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2)]
def spec():
    return CoverSpec(universe=list(combinations(range(7), 2)),
                     parts=FANO, cliques=True, max_size=3, title="K7")
"""
    out = run(call("cover", {"spec_source": src}))
    assert out["verdict"] == "proved"
    assert out["meta"]["parts"] == 7 and out["meta"]["universe"] == 21

    rep = run(call("verify", {"certificate_path": out["certificate"]["path"]}))
    assert rep["ok"] and rep["solver_free"]
    assert any("smallest" in w for w in rep["warnings"])

    doubled = src.replace("parts=FANO,", "parts=FANO + [(0,1,3)],")
    bad = run(call("cover", {"spec_source": doubled}))
    assert bad["verdict"] == "refuted"


def LINES(rows) -> str:
    """A spec file as source, joined. Keeps the escaping out of the test."""
    return "\n".join(rows) + "\n"


def test_every_command_is_reachable_over_mcp():
    """A command that is not an MCP tool does not exist to a model.

    Five commands shipped in one day and were unreachable the whole time --
    the `certo order` failure again: the work was done and did not reach
    anyone. This is the check that stops it silently recurring.
    """
    import re

    root = Path(__file__).resolve().parent.parent / "src" / "certo"
    cli = set(re.findall(r'^    sp = add[(]"([a-z_-]+)"',
                         (root / "cli.py").read_text(encoding="utf-8"), re.M))
    text = (root / "mcp_server.py").read_text(encoding="utf-8")
    # A tool is a function, or a name given to one: `mcp` cannot be a
    # function name in a module whose server object is called `mcp`.
    tools = (set(re.findall(r"^async def ([a-z_]+)", text, re.M))
             | set(re.findall(r'^@mcp\.tool\(name="([a-z_]+)"', text, re.M)))
    missing = sorted(cli - tools)
    assert not missing, (
        "these commands cannot be called by a model: " + ", ".join(missing))


def test_the_routing_table_reaches_a_model_and_carries_the_cost():
    """`commands` is what a model calls when it knows the question and not the
    tool. Every row must name a real command and say what re-checking costs,
    which is the part invisible from the name."""
    from certo.routing import SOLVER_FREE

    got = run(call("commands", {}))
    rows = [r for g in got["groups"] for r in g["rows"]]
    assert len(rows) > 25
    for row in rows:
        assert row["question"] and row["command"]
        base = row["command"].split()[0]
        assert row["certificate_rechecks_without_a_solver"] is (
            base in SOLVER_FREE), row["command"]


def test_the_five_newest_tools_answer_over_mcp():
    """Reachability is not enough: they have to work through the transport."""
    ratio_src = LINES([
        "from certo import RatioSpec",
        "from certo.polynomials import Poly",
        "R = ('n',)",
        "n = Poly.var(R, 'n')",
        "K = lambda c: Poly.const(R, c)",
        "def spec():",
        "    return RatioSpec(parameters={'n': 2}, left=(n - K(2), n * n),"
        " right=(K(1), n))",
    ])
    assert run(call("ratio", {"spec_source": ratio_src}))["verdict"] == "proved"

    moment_src = LINES([
        "from fractions import Fraction",
        "from certo import MomentSpec",
        "def spec():",
        "    return MomentSpec(events=[('a', Fraction(1, 4))], counts=True)",
    ])
    assert run(call("moment", {"spec_source": moment_src}))["verdict"] == "proved"

    entry_src = LINES([
        "from fractions import Fraction",
        "from certo import EntrySpec",
        "def spec():",
        "    return EntrySpec(values=[Fraction(i, 4) for i in range(8)],"
        " threshold=Fraction(1))",
    ])
    assert run(call("entry", {"spec_source": entry_src}))["verdict"] == "proved"

    exists_src = LINES([
        "from itertools import combinations",
        "from certo import CoverSpec",
        "from certo.existence import triangles_of",
        "def spec():",
        "    gone = {(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)}",
        "    E = [e for e in combinations(range(7), 2) if e not in gone]",
        "    return CoverSpec(universe=[list(e) for e in E], parts=[],",
        "        candidates=[[list(x) for x in t] for t in triangles_of(7, E)],",
        "        exact=True)",
    ])
    assert run(call("exists", {"spec_source": exists_src}))["verdict"] == "proved"

    family_src = LINES([
        "from certo import FamilySpec, LPSpec",
        "def one(k):",
        "    lp = LPSpec(sense='max')",
        "    lp.variable('x', 0, None)",
        "    lp.objective({'x': 1})",
        "    lp.constraint({'x': 1}, '<=', k, name='cap')",
        "    return lp",
        "def spec():",
        "    return FamilySpec(items=[1, 2, 3], lp=one, key=lambda k: str(k))",
    ])
    got = run(call("family", {"spec_source": family_src}))
    assert got["verdict"] == "satisfiable" and got["meta"]["value"] == "3"


def test_explore_is_a_flag_on_the_tools_that_have_a_cheaper_route():
    """Over MCP the cheap look is `explore=true`, with the same labelling."""
    src = chr(10).join([
        "from certo import LPSpec",
        "def spec():",
        "    lp = LPSpec(sense='max')",
        "    lp.variable('x', 0, None)",
        "    lp.objective({'x': 1})",
        "    lp.constraint({'x': 1}, '<=', 2, name='cap')",
        "    return lp",
    ])
    got = run(call("opt", {"spec_source": src, "explore": True}))
    assert got["verdict"] == "likely" and got["status"] == "explored"
    assert got["conclusive"] is False and got["certificate"] is None


def test_every_answer_names_the_server_version():
    """A server started before a `pip install` keeps the old code, and
    results from two versions mixed silently. Every answer says which."""
    from certo import __version__

    src = chr(10).join([
        "from certo import LPSpec",
        "def spec():",
        "    lp = LPSpec(sense='max')",
        "    lp.variable('x', 0, None)",
        "    lp.objective({'x': 1})",
        "    lp.constraint({'x': 1}, '<=', 2, name='cap')",
        "    return lp",
    ])
    got = run(call("opt", {"spec_source": src}))
    assert got["certo_version"] == __version__, got.get("certo_version")


def test_find_and_run_reach_the_model_and_the_guide_is_derived():
    """`find` is where an agent learns a flag exists; `run` runs any command
    by name; `dsl_guide` carries the derived appendix."""
    got = run(call("find", {"query": "is a polynomial nonnegative on a box", "n": 3}))
    assert got["ok"] and got["results"][0]["id"] == "nonneg"
    exact = run(call("find", {"exact": "opt.round"}))
    assert exact["contract"]["id"] == "opt --round"
    src = "\n".join([
        "from fractions import Fraction",
        "from certo import NonnegSpec",
        "from certo.polynomials import Poly",
        "x = Poly.var(('x',), 'x')",
        "def spec():",
        "    return NonnegSpec(poly=x**2, box={'x': (-1, Fraction(99, 100))})",
    ])
    out = run(call("run", {"command": "nonneg", "spec_source": src}))
    assert out["verdict"] == "proved", out
    guide = run(call("dsl_guide", {}))
    text = guide if isinstance(guide, str) else json.dumps(guide)
    assert "NonnegSpec" in text and "PinSpec" in text


def test_farkas_takes_a_linear_program_over_mcp_and_returns_the_point():
    """The tool loaded with `Spec` only; an LPSpec is infeasibility asked
    directly, and a feasible one comes back with its point."""
    src = "\n".join([
        "from certo import LPSpec",
        "def spec():",
        "    m = LPSpec(sense='max')",
        "    m.variable('a', 0, None)",
        "    m.objective({'a': 1})",
        "    m.constraint({'a': 1}, '<=', 1, name='cap')",
        "    m.constraint({'a': 1}, '>=', 2, name='need')",
        "    return m",
    ])
    out = run(call("farkas", {"spec_source": src}))
    assert out["verdict"] == "proved", out
    assert set(out["multipliers"]) == {"cap", "need"}
    out = run(call("farkas", {"spec_source": src.replace("'>=', 2", "'>=', 0")}))
    assert out["verdict"] == "refuted" and "a" in out["point"], out



def test_a_construction_and_the_forgery_battery_over_mcp():
    """0.35.1: `compose` takes a ConstructionSpec, its answer says what it
    IS, and `verify` runs the forgery battery a model could not reach."""
    src = LINES([
        "from certo import ConstructionSpec",
        "def spec():",
        "    return ConstructionSpec(graphs={'G': [['a', 'b'], ['a', 's'], ['b', 's']]},",
        "        steps=[{'id': 'h', 'contract': 'hosting', 'graph': 'G',",
        "                'bases': {'ab': ['a', 'b']}, 'items': ['ab'],",
        "                'allowed': {'ab': ['s']}, 'capacities': {'s': 1},",
        "                'assignment': {'ab': 's'}, 'target': 1}],",
        "        conclusion='one triangle, hosted')",
    ])
    out = run(call("compose", {"spec_source": src}))
    assert out["verdict"] == "proved", out
    assert out["outcome"]["state"] == "CONSTRUCTION_VERIFIED"
    assert out["steps"][0]["contract"] == "hosting"
    path = out["certificate"]["path"]
    rep = run(call("verify", {"certificate_path": path, "tamper": True}))
    assert rep["ok"] and rep["tamper"]["original_ok"]
    assert rep["tamper"]["fields"]["caught"]

#: CLI options a tool does not take, each with why. A new CLI option on a
#: command with a tool fails the parity test until it is added to the tool or
#: here: `opt --gap` -- the fractional against the integral optimum -- was a
#: CLI option only, and a user over MCP could not ask for it.
CLI_ONLY = {
    "batch": {"glob", "gz", "out"},           # writes into a directory tree
    "bisect": {"trace"}, "synth": {"trace"},   # terminal presentation
    "ideal": {"progress"},                     # lines on a terminal's stderr
    "mixed": {"progress"},
    "cases": {"no_check", "proof", "solver_binary"},  # local files, binaries
    "columns": {"top"}, "opt": {"top"},        # rows printed to a terminal
    "assign": {"top"},
    "commands": {"markdown", "table"}, "lint": {"quiet"},
    "doctor": {"apply", "launcher", "mcp_path", "mcp_venv", "register_mcp",
               "repair"},                      # changes this machine
    "enum": {"filter", "no_geng", "out"},
    "export": {"check", "check_timeout_s", "graph", "lean", "lean_project",
               "manifest", "out", "theorem"},             # `export_lean` is its own tool
    "mcp": {"all", "yes"},                     # stops processes
    "report": {"certificate", "coverage", "stderr_file"},
    "repro": {"no_ledger"},
    "shrink": {"no_geng"}, "sweep": {"no_geng", "worst"},  # binary, printing
    "verify": {"jobs", "md",
               "elaborate"},             # elaborate: runs a local Lean toolchain
}

#: The same option under another name on the tool: (command, CLI dest) ->
#: the tool's parameter, which must exist.
RENAMED = {
    ("shrink", "no_keep_filters"): "keep_filters",
    ("sweep", "cert_all"): "cert_mode", ("sweep", "cert_none"): "cert_mode",
    ("status", "verify"): "verify_all",
    # a path on the MCP side, like `spec_path`: the server confines it
    ("nonneg", "witness"): "witness_path",
    ("closure", "rounds"): "rounds_path",
}


def test_every_cli_option_is_on_its_tool_or_declared_cli_only():
    import argparse

    from certo import mcp_server as m
    from certo.cli import build_parser

    sub = [a for a in build_parser()._actions
           if isinstance(a, argparse._SubParsersAction)][0]
    counts = {}
    for sp in sub.choices.values():
        for a in sp._actions:
            counts[a.dest] = counts.get(a.dest, 0) + 1
    common = {d for d, c in counts.items() if c > len(sub.choices) // 3}
    tools = {tl.name: tl for tl in m.mcp._tool_manager.list_tools()}
    missing = {}
    for name, sp in sub.choices.items():
        if name not in tools:
            continue
        cli = {a.dest for a in sp._actions
               if a.option_strings and a.dest not in common and a.dest != "help"}
        params = set(tools[name].parameters.get("properties", {}))
        renamed = {d for d in cli if RENAMED.get((name, d)) in params}
        gap = cli - params - renamed - CLI_ONLY.get(name, set())
        if gap:
            missing[name] = sorted(gap)
    assert not missing, missing


def test_the_tools_do_what_their_commands_do_since_0_25():
    """`sweep --witnesses`, `shrink` on a DomainSpec from an item, `reduce
    --parametric` refusing one instance, `status --manifest` -- each was a
    CLI option only."""
    from pathlib import Path

    ex = Path(__file__).resolve().parent.parent / "examples"
    orbits = (ex / "sweep_orbits.py").read_text(encoding="utf-8")
    out = run(call("sweep", {"spec_source": orbits, "witnesses": True}))
    assert out["certificate"]["kind"] == "orbit_witnesses", out
    assert len(out["witnesses"]) == 3

    out = run(call("shrink", {"spec_source": orbits, "item": "(2,2,2)"}))
    assert out["certificate"]["kind"] == "shrink_domain", out

    single = (ex / "symmetry_reduction.py").read_text(encoding="utf-8")
    out = run(call("reduce", {"spec_source": single, "parametric": True}))
    assert out.get("ok") is False or "error" in out, out

    out = run(call("status", {"manifest": True, "expect": ["no such headline"]}))
    assert "fingerprint" in out and out.get("complete") is False, out


def test_opt_gap_and_mixed_on_a_packing_over_mcp():
    """The fractional and the integral optimum, both certified, over MCP;
    and `mixed`, which refused a PackingSpec the CLI accepted."""
    from pathlib import Path

    src = (Path(__file__).resolve().parent.parent / "examples"
           / "packing_mixed.py").read_text(encoding="utf-8")
    out = run(call("opt", {"spec_source": src, "gap": True}))
    assert out["certificate"]["kind"] == "gap" and "mu" in out and "nu" in out, out
    out = run(call("mixed", {"spec_source": src, "prove_optimal": True,
                             "max_nodes": 200}))
    assert out["verdict"] in ("proved", "inconclusive"), out


def test_a_stale_server_says_so_first_in_every_answer():
    """After a `pip install` a running server keeps the code it started
    with. When the code it runs is the INSTALLED package and the installed
    version differs, every answer opens with a WARNING; code run from a
    checkout is not a stale server."""
    from certo import mcp_server as m

    site = "C:/py/Lib/site-packages/certo/__init__.py"
    assert "0.25.1" in m._stale_warning(site, running="0.24.0", installed="0.25.1")
    assert m._stale_warning(site, running="0.25.1", installed="0.25.1") is None
    assert m._stale_warning("C:/src/certo/__init__.py", running="0.24.0",
                            installed="0.25.1") is None
    real = m._stale_warning
    m._stale_warning = lambda: "STALE"
    try:
        out = run(call("find", {"query": "nonneg", "n": 1}))
    finally:
        m._stale_warning = real
    assert next(iter(out)) == "WARNING" and out["WARNING"] == "STALE"
    assert "runtime" in run(call("opt", {"spec_source": "\n".join([
        "from certo import LPSpec",
        "def spec():",
        "    m = LPSpec(sense='max')",
        "    m.variable('a', 0, 1)",
        "    m.objective({'a': 1})",
        "    return m"])}))


def test_the_prompts_route_a_first_use_and_read_the_code():
    """Ready instructions for a first use: find, guide, lint, run, verify.
    A spec's interface in them is read from the code -- an LPSpec's builder
    methods, an AssignmentSpec's fields -- so they cannot drift."""
    import anyio

    from certo import mcp_server as m

    async def go():
        names = [p.name for p in await m.mcp.list_prompts()]
        lp = await m.mcp.get_prompt("certify-lp", {"problem": "max x + y"})
        asg = await m.mcp.get_prompt("assign-with-hall", {})
        return names, lp.messages[0].content.text, asg.messages[0].content.text

    names, lp, asg = anyio.run(go)
    assert {"first-spec", "certify-lp", "prove-polynomial-nonneg",
            "assign-with-hall"} <= set(names)
    assert ".constraint(" in lp and "exact_required" in lp and "verify" in lp
    assert "capacities" in asg and "allowed" in asg


def test_the_compact_server_keeps_four_tools():
    """Fifty-odd tools is a long list to read before knowing what you need;
    `certo-mcp --compact` keeps find, run, verify and the guide."""
    import importlib

    import certo.mcp_server as m

    fresh = importlib.reload(m)
    try:
        fresh.compact()
        names = sorted(tl.name for tl in run(fresh.mcp.list_tools()))
        assert names == ["dsl_guide", "find", "run", "verify"]
    finally:
        importlib.reload(m)


def test_verify_never_runs_a_spec_named_from_outside_the_workspace():
    """CM-10: only the certificate's path was checked against the workspace.
    A certificate inside it whose payload named a spec OUTSIDE was replayed,
    and the spec -- Python -- ran."""
    from certo import numerics
    from certo.certificate import Certificate

    outside = Path(tempfile.mkdtemp(prefix="certo_outside_"))
    spec = outside / "outside.py"
    marker = outside / "executed.txt"
    spec.write_text(
        "from pathlib import Path\nfrom certo import BoundSpec\n"
        "Path(__file__).with_name('executed.txt').write_text('ran')\n"
        "def spec():\n"
        "    return BoundSpec(value=lambda m: m(0), claim=('<=', '1'))\n",
        encoding="utf-8")
    ball = Certificate("ball", True, {
        "lo": "0", "hi": "0", "claim": ["<=", "1"], "prec": 128,
        "backend": numerics.backend_name(), "spec_path": str(spec)})
    ws = Path(os.environ["CERTO_WORKSPACE"])
    (ws / "outside_ball.json").write_text(ball.to_json(), encoding="utf-8")
    before = os.environ.get("CERTO_SPEC_ROOT")
    got = run(call("verify", {"certificate_path": "outside_ball.json"}))
    assert not marker.exists(), "the outside spec was executed"
    assert any(spec.name in w for w in got.get("warnings", [])), got
    assert os.environ.get("CERTO_SPEC_ROOT") == before


if __name__ == "__main__":
    fns = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    fails = 0
    for fn in fns:
        try:
            fn()
            print("[ok] " + fn.__name__)
        except Exception as e:  # noqa: BLE001
            fails += 1
            print("[XX] {}: {}: {}".format(fn.__name__, type(e).__name__, e))
    print("\n{}/{} passed   (workspace: {})".format(len(fns) - fails, len(fns), _WS))
    raise SystemExit(1 if fails else 0)
