"""certo: a laboratory for supporting mathematical proofs.

Three cross-cutting rules, true of every command:

  1. Every command returns a certificate, or says explicitly why not.
  2. Six result states: unsat / sat / unknown_solver / timeout /
     resource_exhausted / out_of_theory. Only the first two are conclusive;
     the rest mean "no answer", each for a different reason.
  3. Determinism by work budget (z3 rlimit, SAT conflict budget), not by
     clock, so the same command gives the same answer on another machine.
     That covers our engines, not a user-supplied predicate.
"""
from __future__ import annotations

from .certificate import Certificate, VerifyReport, verify
from .cnf import CNF, CNFSpec
from .graphs import Graph
from . import api, doctor, reducers
from .structures import SetFamily, family_from_masks, mask_to_set, set_to_mask
from .packing import PackingSpec, loads_from_dual
from .hypergraph import HypergraphSpec
from .i18n import set_lang, t
from .limits import Limits
from .lpview import lp_view
from .reader import nonneg_leaves
from .buildinfo import build_info
from .polynomials import Poly
from .spec import (BisectSpec, BoundSpec, DomainSpec, IdealSpec,
                   InductSpec, StrengthenSpec, Lemma, LPSpec, NumberSpec, OrderSpec,
                   AssignmentSpec, ClosureSpec, ConstructionSpec, AtlasSpec, BindSpec, CoveringSpec, RoleSpec, StepSpec, DivisibilitySpec, CliqueLPSpec, NonnegSpec, PinSpec, ConeSpec, CoverSpec, SemigroupSpec, ProfileSpec, CycleSpec, EliminateSpec, EquitableQuotientSpec, LinearSystemSpec, MatrixSpec, ParametricSymmetrySpec, EntrySpec, FamilySpec, MomentSpec, ParametricSpec, SymmetrySpec, PeakSpec, RatioSpec,
                   SOSSpec,
                   MultiSpec, Outcome, ProofSpec, Spec, SweepSpec,
                   SynthSpec, load_spec)
from .status import Result, Status, Verdict

__version__ = "0.41.0"

# `spec.role(...)`, `.link(...)`, `.pending(...)` on every spec type: the
# card a certificate carries (`certo.card`).
from . import card as _card  # noqa: E402

_card.install(*[v for k, v in dict(globals()).items()
                if isinstance(v, type) and (k.endswith("Spec") or k == "CNF")])

__all__ = [
    "Spec", "SynthSpec", "LPSpec", "SweepSpec", "CNF", "CNFSpec",
    "BisectSpec", "BoundSpec", "DomainSpec", "IdealSpec", "InductSpec", "StrengthenSpec",
    "AssignmentSpec", "ClosureSpec", "ConstructionSpec", "CoveringSpec", "RoleSpec", "StepSpec", "DivisibilitySpec", "NumberSpec", "OrderSpec", "SOSSpec", "EliminateSpec", "ParametricSpec", "PeakSpec", "FamilySpec", "RatioSpec", "MomentSpec", "EntrySpec", "SymmetrySpec", "CoverSpec", "ConeSpec", "SemigroupSpec", "CliqueLPSpec", "AtlasSpec", "NonnegSpec", "PinSpec", "ProfileSpec", "CycleSpec", "BindSpec", "EquitableQuotientSpec", "MatrixSpec", "LinearSystemSpec", "ParametricSymmetrySpec", "Poly", "MultiSpec",
    "ProofSpec", "Lemma",
    "Outcome", "load_spec",
    "Limits", "Status", "Verdict", "Result",
    "Certificate", "VerifyReport", "verify",
    "Graph", "PackingSpec", "HypergraphSpec", "loads_from_dual", "doctor", "reducers", "SetFamily",
    "family_from_masks", "mask_to_set", "set_to_mask", "set_lang", "t",
    "api", "lp_view", "nonneg_leaves", "build_info",
    "__version__",
]
