"""Pytest suite for exact zero-float verification of hypergraph-state SRE theorems."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for candidate in (ROOT, ROOT / "scripts", ROOT / "python"):
    if candidate.is_dir() and str(candidate) not in sys.path:
        sys.path.insert(0, str(candidate))

import verify_hypergraph_sre as vh  # noqa: E402


def test_ast_zero_float() -> None:
    vh.verify_ast_zero_float(Path(vh.__file__))


def test_theorem_2_1_pauli_match() -> None:
    res = vh.verify_theorem_2_1_pauli_match()
    assert res["pauli_checks"] == 20


def test_theorem_3_1_n4_and_n5() -> None:
    res = vh.verify_theorem_3_1_n4_and_n5()
    assert res["n4_cosets"] == 32
    assert res["n4_total_states"] == 65536
    assert res["n5_total_hypergraphs"] == 1024


def test_theorem_4_1_cubic_norm_and_gl6() -> None:
    res = vh.verify_theorem_4_1_cubic_norm_and_gl6()
    assert res["gl6_total_hypergraphs"] == 1048576
    assert res["two_reg_4triples_ruled_out"] == 75


def test_theorem_5_1_gl7_phase_transition() -> None:
    res = vh.verify_theorem_5_1_gl7_phase_transition()
    assert res["gl7_total_hypergraphs"] == 34359738368


def test_theorem_6_1_random_alternating() -> None:
    res = vh.verify_theorem_6_1_random_alternating()
    assert res["exhaustive_n3_n4_k123"] is True
