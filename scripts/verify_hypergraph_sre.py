#!/usr/bin/env python3
"""
Exact zero-float verification suite for:
  "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States:
   Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification
   Through n = 7, Cubic Norm Saturation, and Random-Alternating Concentration"

Every numerical and algebraic quantity is computed in exact integer or
fractions.Fraction arithmetic. No floating-point literals, float() casts,
or floating-point math/numpy/scipy calls appear anywhere in this module
(verified by a built-in AST audit).
"""

from __future__ import annotations

import ast
from fractions import Fraction
from itertools import combinations
from pathlib import Path


# ---------------------------------------------------------------------------
# 1. Exact GF(2) linear algebra, derivative matrices, and Pauli spectra
# ---------------------------------------------------------------------------


def rank_f2(rows: list[int]) -> int:
    """Exact rank over GF(2) of a list of bitmask rows."""
    basis: list[int] = []
    for r in rows:
        x = r
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def basis_derivative_matrices(n: int, triples: list[tuple[int, int, int]]) -> list[list[int]]:
    """For each standard basis vector e_i, build the n x n alternating matrix A_{e_i}."""
    mats = [[0] * n for _ in range(n)]
    for i, j, k in triples:
        mats[i][j] ^= 1 << k
        mats[i][k] ^= 1 << j
        mats[j][i] ^= 1 << k
        mats[j][k] ^= 1 << i
        mats[k][i] ^= 1 << j
        mats[k][j] ^= 1 << i
    return mats


def derivative_rank_profile(
    n: int, triples: list[tuple[int, int, int]]
) -> tuple[tuple[int, int], ...]:
    """Exact multiset {(r, count)} of rank(A_a) over all 2^n - 1 nonzero a in F_2^n."""
    basis_mats = basis_derivative_matrices(n, triples)
    hist: dict[int, int] = {}
    for a in range(1, 1 << n):
        rows = [0] * n
        for bit in range(n):
            if (a >> bit) & 1:
                bm = basis_mats[bit]
                for u in range(n):
                    rows[u] ^= bm[u]
        r = rank_f2(rows)
        hist[r] = hist.get(r, 0) + 1
    return tuple(sorted(hist.items()))


def sre_moment_from_profile(
    n: int, profile: tuple[tuple[int, int], ...], alpha: int
) -> Fraction:
    """Exact 2^{(1-alpha) M_alpha} = 2^{-n} * (1 + sum_{r} c_r * 2^{(1-alpha)*r}) for integer alpha >= 0."""
    total = Fraction(1, 1)
    for r, cnt in profile:
        exp = (1 - alpha) * r
        if exp >= 0:
            total += Fraction(cnt * (1 << exp), 1)
        else:
            total += Fraction(cnt, 1 << (-exp))
    return total / (1 << n)


def walsh_hadamard_exact(vec: list[int]) -> list[int]:
    """Exact integer fast Walsh-Hadamard transform (length power of 2)."""
    a = list(vec)
    h = 1
    m = len(a)
    while h < m:
        for i in range(0, m, h * 2):
            for j in range(i, i + h):
                u = a[j]
                v = a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h *= 2
    return a


def boolean_phase_table(n: int, monomials: list[tuple[int, ...]]) -> list[int]:
    """Evaluate f(x) mod 2 on all x in {0, ..., 2^n - 1} for a list of squarefree monomials."""
    masks = []
    for mon in monomials:
        mask = 0
        for idx in mon:
            mask |= 1 << idx
        masks.append(mask)
    out = [0] * (1 << n)
    for x in range(1 << n):
        val = 0
        for mask in masks:
            if (x & mask) == mask:
                val ^= 1
        out[x] = val
    return out


def exact_pauli_sre_moment(n: int, f_vals: list[int], alpha: int) -> Fraction:
    """
    Compute 2^{(1-alpha) M_alpha(|psi_f>)} directly from the full 4^n Pauli spectrum
    using exact integer Walsh-Hadamard transforms:
      Xi_f(a, b) = 2^{-n} sum_x (-1)^{f(x) + f(x xor a) + b.x},
      2^{(1-alpha) M_alpha} = 2^{-n} sum_{a, b} Xi_f(a, b)^{2*alpha}.
    """
    dim = 1 << n
    num_sum = 0
    for a in range(dim):
        vec = [1 if (f_vals[x] ^ f_vals[x ^ a]) == 0 else -1 for x in range(dim)]
        wht = walsh_hadamard_exact(vec)
        if alpha == 0:
            for val in wht:
                if val != 0:
                    num_sum += 1
        else:
            p = 2 * alpha
            for val in wht:
                if val != 0:
                    num_sum += val**p
    if alpha == 0:
        return Fraction(num_sum, dim)
    return Fraction(num_sum, 1 << (n * (2 * alpha + 1)))


# ---------------------------------------------------------------------------
# 2. Exact random-alternating moments (Theorem 6.1)
# ---------------------------------------------------------------------------


def gaussian_q_binom_2(d: int, r: int) -> int:
    """Exact Gaussian binomial coefficient [d choose r]_2."""
    if r < 0 or r > d:
        return 0
    num = 1
    den = 1
    for i in range(r):
        num *= (1 << (d - i)) - 1
        den *= (1 << (i + 1)) - 1
    assert num % den == 0
    return num // den


def random_alternating_moment(n: int, alpha: int) -> Fraction:
    """
    Exact expectation E_{H ~ H_3(n)}[2^{(1-alpha) M_alpha(|psi_H>)}] for integer alpha >= 2.
    Set k = alpha - 1 >= 1, d = n - 1:
      E[2^{-k * rank(A)}] = 2^{-k*d} * sum_{r=0}^{min(k, d)} [d choose r]_2
                            * prod_{j=0}^{r-1}(2^k - 2^j) * 2^{-(r*d - r(r+1)/2)}.
    """
    assert alpha >= 2
    k = alpha - 1
    d = n - 1
    inner = Fraction(0, 1)
    for r in range(min(k, d) + 1):
        gb = gaussian_q_binom_2(d, r)
        prod = 1
        for j in range(r):
            prod *= (1 << k) - (1 << j)
        codim = r * d - (r * (r + 1)) // 2
        inner += Fraction(gb * prod, 1 << codim)
    e_alt = inner / (1 << (k * d))
    return Fraction(1, 1 << n) + Fraction((1 << n) - 1, 1 << n) * e_alt


def dickson_ceiling_moment_alpha2(n: int) -> Fraction:
    """Exact parity-split Dickson lower bound on 2^{-M_2}: 2^{-n}*(1 + (2^n - 1)*2^{-r_max})."""
    r_max = 2 * ((n - 1) // 2)
    return Fraction(1, 1 << n) + Fraction((1 << n) - 1, 1 << (n + r_max))


# ---------------------------------------------------------------------------
# 3. Finite-field cubic norm family f_{3k}(x) = Tr(x^{1 + 2^k + 2^{2k}})
# ---------------------------------------------------------------------------


def gf2_ext_mul(a: int, b: int, mod_poly: int, deg: int) -> int:
    """Exact multiplication in GF(2^deg) modulo irreducible mod_poly."""
    res = 0
    high_bit = 1 << deg
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & high_bit:
            a ^= mod_poly
        b >>= 1
    return res


def gf2_ext_pow(a: int, exp: int, mod_poly: int, deg: int) -> int:
    """Exact exponentiation in GF(2^deg)."""
    res = 1
    base = a
    e = exp
    while e:
        if e & 1:
            res = gf2_ext_mul(res, base, mod_poly, deg)
        base = gf2_ext_mul(base, base, mod_poly, deg)
        e >>= 1
    return res


def gf2_trace(a: int, mod_poly: int, deg: int) -> int:
    """Exact absolute trace Tr_{GF(2^deg)/GF(2)}(a) in {0, 1}."""
    acc = 0
    cur = a
    for _ in range(deg):
        acc ^= cur
        cur = gf2_ext_mul(cur, cur, mod_poly, deg)
    assert acc in (0, 1), f"Trace did not land in GF(2): {acc}"
    return acc


def cubic_norm_triples(k: int, mod_poly: int) -> list[tuple[int, int, int]]:
    """
    Extract exact cubic monomials (i, j, l) of f_{3k}(x) = Tr_{GF(2^{3k})/GF(2)}(x^{1+2^k+2^{2k}})
    via the 3rd-order polar trilinear form:
      T(e_i, e_j, e_l) = f(e_i+e_j+e_l) + f(e_i+e_j) + f(e_i+e_l) + f(e_j+e_l)
                         + f(e_i) + f(e_j) + f(e_l).
    """
    n = 3 * k
    exp = 1 + (1 << k) + (1 << (2 * k))
    cache: dict[int, int] = {}

    def f_eval(x: int) -> int:
        if x not in cache:
            cache[x] = gf2_trace(gf2_ext_pow(x, exp, mod_poly, n), mod_poly, n)
        return cache[x]

    triples: list[tuple[int, int, int]] = []
    for i, j, l in combinations(range(n), 3):
        ei, ej, el = 1 << i, 1 << j, 1 << l
        t = (
            f_eval(ei ^ ej ^ el)
            ^ f_eval(ei ^ ej)
            ^ f_eval(ei ^ el)
            ^ f_eval(ej ^ el)
            ^ f_eval(ei)
            ^ f_eval(ej)
            ^ f_eval(el)
        )
        if t:
            triples.append((i, j, l))
    return triples


# ---------------------------------------------------------------------------
# 4. Canonical GL(6,2) and GL(7,2) orbit tables (Cohen-Helminck / Schouten)
# ---------------------------------------------------------------------------


# Six GL(6,2) orbits on Lambda^3(F_2^6)
GL6_ORBITS: list[dict[str, object]] = [
    {
        "id": "O1",
        "name": "Zero",
        "triples": [],
        "orbit_size": 1,
        "expected_profile": ((0, 63),),
    },
    {
        "id": "O2",
        "name": "Single CCZ",
        "triples": [(0, 1, 2)],
        "orbit_size": 1395,
        "expected_profile": ((0, 7), (2, 56)),
    },
    {
        "id": "O3",
        "name": "Apex pair",
        "triples": [(0, 1, 2), (0, 3, 4)],
        "orbit_size": 54684,
        "expected_profile": ((0, 1), (2, 30), (4, 32)),
    },
    {
        "id": "O4",
        "name": "Disjoint CCZ^2",
        "triples": [(0, 1, 2), (3, 4, 5)],
        "orbit_size": 357120,
        "expected_profile": ((2, 14), (4, 49)),
    },
    {
        "id": "O5",
        "name": "Cubic norm (Dickson-saturating)",
        "triples": [(0, 1, 2), (0, 4, 5), (1, 3, 5), (2, 3, 4), (3, 4, 5)],
        "orbit_size": 166656,
        "expected_profile": ((4, 63),),
    },
    {
        "id": "O6",
        "name": "Generic 6-qubit orbit",
        "triples": [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)],
        "orbit_size": 468720,
        "expected_profile": ((2, 7), (4, 56)),
    },
]

# Twelve GL(7,2) orbits on Lambda^3(F_2^7) (Cohen-Helminck 1988)
GL7_ORBITS: list[dict[str, object]] = [
    {
        "id": "O1",
        "name": "Zero",
        "triples": [],
        "orbit_size": 1,
        "expected_profile": ((0, 127),),
    },
    {
        "id": "O2",
        "name": "Single CCZ (dim 3)",
        "triples": [(0, 1, 2)],
        "orbit_size": 11811,
        "expected_profile": ((0, 15), (2, 112)),
    },
    {
        "id": "O3",
        "name": "Apex pair (dim 5)",
        "triples": [(0, 1, 2), (0, 3, 4)],
        "orbit_size": 2314956,
        "expected_profile": ((0, 3), (2, 60), (4, 64)),
    },
    {
        "id": "O4",
        "name": "Disjoint CCZ^2 (dim 6)",
        "triples": [(0, 1, 2), (3, 4, 5)],
        "orbit_size": 45354240,
        "expected_profile": ((0, 1), (2, 28), (4, 98)),
    },
    {
        "id": "O5",
        "name": "Embedded O6 (dim 6)",
        "triples": [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)],
        "orbit_size": 59527440,
        "expected_profile": ((0, 1), (2, 14), (4, 112)),
    },
    {
        "id": "O6",
        "name": "Embedded cubic norm (dim 6)",
        "triples": [(0, 1, 2), (0, 4, 5), (1, 3, 5), (2, 3, 4), (3, 4, 5)],
        "orbit_size": 21165312,
        "expected_profile": ((0, 1), (4, 126)),
    },
    {
        "id": "O7",
        "name": "Apex triple (3-star)",
        "triples": [(0, 1, 2), (0, 3, 4), (0, 5, 6)],
        "orbit_size": 1763776,
        "expected_profile": ((2, 63), (6, 64)),
    },
    {
        "id": "O8",
        "name": "Triad + disjoint apex",
        "triples": [(0, 1, 2), (3, 4, 5), (0, 3, 6)],
        "orbit_size": 2222357760,
        "expected_profile": ((2, 13), (4, 82), (6, 32)),
    },
    {
        "id": "O9",
        "name": "Rank-6 dense sub-orbit",
        "triples": [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5), (0, 1, 6)],
        "orbit_size": 17778862080,
        "expected_profile": ((2, 3), (4, 76), (6, 48)),
    },
    {
        "id": "O10",
        "name": "Fano plane PG(2,2)",
        "triples": [
            (0, 1, 3),
            (1, 2, 4),
            (2, 3, 5),
            (3, 4, 6),
            (4, 5, 0),
            (5, 6, 1),
            (6, 0, 2),
        ],
        "orbit_size": 238109760,
        "expected_profile": ((2, 7), (4, 56), (6, 64)),
    },
    {
        "id": "O12",
        "name": "Rare 6-CCZ champion (max M_alpha, alpha < 7/2)",
        "triples": [(0, 1, 2), (0, 4, 5), (1, 3, 5), (2, 3, 4), (3, 4, 5), (0, 3, 6)],
        "orbit_size": 444471552,
        "expected_profile": ((2, 1), (4, 30), (6, 96)),
    },
    {
        "id": "O11",
        "name": "Open dense G_2(2) orbit (max M_alpha, alpha > 7/2)",
        "triples": [
            (0, 1, 2),
            (0, 4, 5),
            (1, 3, 5),
            (2, 3, 4),
            (3, 4, 5),
            (0, 3, 6),
            (1, 4, 6),
            (2, 5, 6),
        ],
        "orbit_size": 13545799680,
        "expected_profile": ((4, 63), (6, 64)),
    },
]


# ---------------------------------------------------------------------------
# 5. Verification routines for Theorems 2.1, 3.1, 4.1, 5.1, 6.1 + AST audit
# ---------------------------------------------------------------------------


def verify_ast_zero_float(filepath: Path) -> None:
    """AST-audit that filepath contains zero floating-point literals or float/math/numpy calls."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Float literal found in {filepath}: {node.value}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"float() builtin reference found in {filepath}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    raise AssertionError(f"Banned float module import: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_modules:
                raise AssertionError(f"Banned float module import: {node.module}")


def verify_theorem_2_1_pauli_match() -> dict[str, object]:
    """Certify Theorem 2.1: exact match between full 4^n Pauli spectrum and derivative-rank formula."""
    cases = [
        (3, [(0, 1, 2)]),
        (4, [(0, 1, 2), (0, 1, 3)]),
        (5, [(0, 1, 2), (0, 3, 4)]),
        (6, GL6_ORBITS[4]["triples"]),  # 5-CCZ cubic norm
        (6, GL6_ORBITS[5]["triples"]),  # generic 6-qubit
    ]
    checked = 0
    for n, triples in cases:
        t_list = list(triples)
        prof = derivative_rank_profile(n, t_list)
        # Verify every rank is even and <= 2*floor((n-1)/2)
        r_max = 2 * ((n - 1) // 2)
        for r, _ in prof:
            assert r % 2 == 0 and r <= r_max
        f_vals = boolean_phase_table(n, t_list)
        for alpha in (0, 2, 3, 4):
            lhs = exact_pauli_sre_moment(n, f_vals, alpha)
            rhs = sre_moment_from_profile(n, prof, alpha)
            assert lhs == rhs, f"Mismatch at n={n}, alpha={alpha}: {lhs} != {rhs}"
            checked += 1
    # Verify parity-split Dickson ceilings
    assert dickson_ceiling_moment_alpha2(3) == Fraction(11, 32)
    assert dickson_ceiling_moment_alpha2(4) == Fraction(19, 64)
    assert dickson_ceiling_moment_alpha2(5) == Fraction(47, 512)
    assert dickson_ceiling_moment_alpha2(6) == Fraction(79, 1024)
    assert dickson_ceiling_moment_alpha2(7) == Fraction(191, 8192)
    return {"pauli_checks": checked}


def verify_theorem_3_1_n4_and_n5() -> dict[str, object]:
    """Certify Theorem 3.1: exhaustive RM(4,4)/RM(2,4) (32 cosets = 65536 states) and all 1024 n=5 hypergraphs."""
    # Part A: ALL 32 Clifford cosets of RM(4,4)/RM(2,4)
    cubic_mons = list(combinations(range(4), 3))
    quartic_mon = (0, 1, 2, 3)
    coset_hist: dict[Fraction, int] = {}
    cubic_hist: dict[Fraction, int] = {}
    quartic_hist: dict[Fraction, int] = {}
    for mask in range(32):
        mons: list[tuple[int, ...]] = [cubic_mons[i] for i in range(4) if (mask >> i) & 1]
        is_quartic = bool((mask >> 4) & 1)
        if is_quartic:
            mons.append(quartic_mon)
        f_vals = boolean_phase_table(4, mons)
        m2 = exact_pauli_sre_moment(4, f_vals, 2)
        coset_hist[m2] = coset_hist.get(m2, 0) + 1
        if is_quartic:
            quartic_hist[m2] = quartic_hist.get(m2, 0) + 1
        else:
            cubic_hist[m2] = cubic_hist.get(m2, 0) + 1

    assert coset_hist == {Fraction(1, 1): 1, Fraction(197, 512): 16, Fraction(11, 32): 15}
    assert cubic_hist == {Fraction(1, 1): 1, Fraction(11, 32): 15}
    assert quartic_hist == {Fraction(197, 512): 16}
    assert Fraction(11, 32) < Fraction(197, 512) < Fraction(1, 1)

    # Certify exact Pauli amplitude support of x_0 x_1 x_2 x_3 is strictly {0, 1/4, 3/4, 1}
    q4_vals = boolean_phase_table(4, [(0, 1, 2, 3)])
    pauli_mags: set[Fraction] = set()
    for a in range(16):
        vec = [1 if (q4_vals[x] ^ q4_vals[x ^ a]) == 0 else -1 for x in range(16)]
        for w in walsh_hadamard_exact(vec):
            pauli_mags.add(Fraction(abs(w), 16))
    assert pauli_mags == {Fraction(0, 1), Fraction(1, 4), Fraction(3, 4), Fraction(1, 1)}

    # Part B: Exhaustive enumeration of ALL 2^10 = 1024 3-uniform hypergraphs on n = 5
    all_t5 = list(combinations(range(5), 3))
    orbit_counts: dict[tuple[tuple[int, int], ...], int] = {}
    moment_sum_a2 = Fraction(0, 1)
    moment_sum_a3 = Fraction(0, 1)
    for mask in range(1 << 10):
        triples = [all_t5[i] for i in range(10) if (mask >> i) & 1]
        prof = derivative_rank_profile(5, triples)
        orbit_counts[prof] = orbit_counts.get(prof, 0) + 1
        moment_sum_a2 += sre_moment_from_profile(5, prof, 2)
        moment_sum_a3 += sre_moment_from_profile(5, prof, 3)

    assert orbit_counts == {
        ((0, 31),): 1,
        ((0, 3), (2, 28)): 155,
        ((2, 15), (4, 16)): 868,
    }
    assert sum(orbit_counts.values()) == 1024
    assert moment_sum_a2 / 1024 == random_alternating_moment(5, 2) == Fraction(841, 4096)
    assert moment_sum_a3 / 1024 == random_alternating_moment(5, 3)
    max_n5_m2 = sre_moment_from_profile(5, ((2, 15), (4, 16)), 2)
    assert max_n5_m2 == Fraction(23, 128)
    assert dickson_ceiling_moment_alpha2(5) == Fraction(47, 512)
    assert dickson_ceiling_moment_alpha2(5) < max_n5_m2

    return {
        "n4_cosets": 32,
        "n4_total_states": 32 * (1 << 11),
        "n5_total_hypergraphs": 1024,
        "n5_max_moment": max_n5_m2,
    }


def verify_theorem_4_1_cubic_norm_and_gl6() -> dict[str, object]:
    """Certify Theorem 4.1: cubic norm family k=1,2,3, 5-CCZ minimality, and GL(6,2) 6-orbit table."""
    # Irreducible polynomials over GF(2):
    # deg 3: x^3 + x + 1 (0b1011 = 11)
    # deg 6: x^6 + x + 1 (0b1000011 = 67)
    # deg 9: x^9 + x^4 + 1 (0b1000010001 = 529)
    for k, poly in ((1, 0b1011), (2, 0b1000011), (3, 0b1000010001)):
        n = 3 * k
        triples = cubic_norm_triples(k, poly)
        prof = derivative_rank_profile(n, triples)
        assert prof == ((2 * k, (1 << n) - 1),), f"Failed constant rank at k={k}: {prof}"
        m2 = sre_moment_from_profile(n, prof, 2)
        expected_m2 = Fraction((1 << (2 * k)) + ((1 << (3 * k)) - 1), 1 << (5 * k))
        assert m2 == expected_m2

    # Verify minimal 5-CCZ coordinate hypergraph realization saturates even-Dickson at n=6
    f6_5 = list(GL6_ORBITS[4]["triples"])
    assert len(f6_5) == 5
    prof_f6 = derivative_rank_profile(6, f6_5)
    assert prof_f6 == ((4, 63),)
    assert sre_moment_from_profile(6, prof_f6, 2) == dickson_ceiling_moment_alpha2(6) == Fraction(79, 1024)

    # Also verify rank-3 alternating tensor decomposition (3 CCZ + CNOTs) lands in O5:
    # e0^e1^e2 + e3^e4^e5 + (e0+e3)^(e1+e4)^(e2+e5) expands to 6 coordinate triples (two cancel):
    rank3_triples = [
        (0, 1, 5),
        (0, 4, 2),
        (0, 4, 5),
        (3, 1, 2),
        (3, 1, 5),
        (3, 4, 2),
    ]
    rank3_norm = [tuple(sorted(t)) for t in rank3_triples]
    assert derivative_rank_profile(6, rank3_norm) == ((4, 63),)

    # Prove 5 CCZ is strictly minimal for even-Dickson saturation at n=6:
    # Any 4-triple hypergraph without a deg<=1 vertex must be 2-regular (sum deg = 12 = 6*2).
    all_t6 = list(combinations(range(6), 3))
    two_reg_count = 0
    for quad in combinations(all_t6, 4):
        deg = [0] * 6
        for i, j, l in quad:
            deg[i] += 1
            deg[j] += 1
            deg[l] += 1
        if all(d == 2 for d in deg):
            two_reg_count += 1
            assert derivative_rank_profile(6, list(quad)) != ((4, 63),)
    assert two_reg_count == 75

    # Verify GL(6,2) 6-orbit exhaustion and exact alpha=2, alpha=3 random-alternating averages
    gl6_order = 63 * 62 * 60 * 56 * 48 * 32
    total_size = 0
    avg_a2 = Fraction(0, 1)
    avg_a3 = Fraction(0, 1)
    for orb in GL6_ORBITS:
        triples = list(orb["triples"])
        size = int(orb["orbit_size"])
        prof = derivative_rank_profile(6, triples)
        assert prof == orb["expected_profile"]
        assert gl6_order % size == 0
        total_size += size
        avg_a2 += size * sre_moment_from_profile(6, prof, 2)
        avg_a3 += size * sre_moment_from_profile(6, prof, 3)

    assert total_size == (1 << 20)
    assert len({orb["expected_profile"] for orb in GL6_ORBITS}) == 6
    assert avg_a2 / total_size == random_alternating_moment(6, 2) == Fraction(3473, 32768)
    assert avg_a3 / total_size == random_alternating_moment(6, 3) == Fraction(122299, 4194304)

    return {
        "gl6_total_hypergraphs": total_size,
        "two_reg_4triples_ruled_out": two_reg_count,
        "n6_dickson_saturated": Fraction(79, 1024),
    }


def verify_theorem_5_1_gl7_phase_transition() -> dict[str, object]:
    """Certify Theorem 5.1: 12-orbit GL(7,2) exhaustion, MacWilliams cross-checks, and alpha_c = 7/2 transition."""
    gl7_order = 127 * 126 * 124 * 120 * 112 * 96 * 64
    total_size = 0
    avg_a2 = Fraction(0, 1)
    avg_a3 = Fraction(0, 1)
    avg_a4 = Fraction(0, 1)
    profiles: dict[str, tuple[tuple[int, int], ...]] = {}

    for orb in GL7_ORBITS:
        oid = str(orb["id"])
        triples = list(orb["triples"])
        size = int(orb["orbit_size"])
        prof = derivative_rank_profile(7, triples)
        assert prof == orb["expected_profile"], f"Mismatch in {oid}: {prof}"
        assert gl7_order % size == 0
        profiles[oid] = prof
        total_size += size
        avg_a2 += size * sre_moment_from_profile(7, prof, 2)
        avg_a3 += size * sre_moment_from_profile(7, prof, 3)
        avg_a4 += size * sre_moment_from_profile(7, prof, 4)

    assert total_size == (1 << 35)
    assert len(set(profiles.values())) == 12
    assert avg_a2 / total_size == random_alternating_moment(7, 2) == Fraction(14113, 262144)
    assert avg_a3 / total_size == random_alternating_moment(7, 3) == Fraction(1521143, 134217728)
    assert avg_a4 / total_size == random_alternating_moment(7, 4)

    # Exact Pauli-spectrum cross-check for BOTH Pareto champions O12 and O11 at n = 7!
    for champ_id in ("O12", "O11"):
        triples = [o["triples"] for o in GL7_ORBITS if o["id"] == champ_id][0]
        f_vals = boolean_phase_table(7, list(triples))
        for alpha in (0, 2, 3, 4):
            lhs = exact_pauli_sre_moment(7, f_vals, alpha)
            rhs = sre_moment_from_profile(7, profiles[champ_id], alpha)
            assert lhs == rhs, f"7-qubit Pauli mismatch for {champ_id} at alpha={alpha}"

    # Verify exact moments of O12 and O11 and the alpha_c = 7/2 phase transition!
    assert sre_moment_from_profile(7, profiles["O12"], 0) == Fraction(6629, 128)
    assert sre_moment_from_profile(7, profiles["O11"], 0) == Fraction(5105, 128)
    assert sre_moment_from_profile(7, profiles["O12"], 2) == Fraction(37, 1024)
    assert sre_moment_from_profile(7, profiles["O11"], 2) == Fraction(95, 2048)
    assert sre_moment_from_profile(7, profiles["O12"], 3) == Fraction(4928, 128 * 4096)
    assert sre_moment_from_profile(7, profiles["O11"], 3) == Fraction(5168, 128 * 4096)
    # At alpha = 3: O12 < O11 (O12 has strictly larger M_3)
    assert sre_moment_from_profile(7, profiles["O12"], 3) < sre_moment_from_profile(7, profiles["O11"], 3)
    # At alpha = 4: O11 < O12 (G_2(2) has strictly larger M_4!)
    assert sre_moment_from_profile(7, profiles["O11"], 4) < sre_moment_from_profile(7, profiles["O12"], 4)

    # Verify exact polynomial crossing P_12(x) - P_11(x) = x(1-x)(1-32x) at rational x = 4^{1-alpha}
    def poly_from_profile(prof: tuple[tuple[int, int], ...], x: Fraction) -> Fraction:
        return sum(Fraction(cnt, 1) * (x ** (r // 2)) for r, cnt in prof)

    for num, den in ((1, 2), (1, 4), (1, 16), (1, 32), (1, 64), (1, 256), (2, 1)):
        x = Fraction(num, den)
        diff = poly_from_profile(profiles["O12"], x) - poly_from_profile(profiles["O11"], x)
        assert diff == x * (1 - x) * (1 - 32 * x)
    # Exact tie at x = 1/32 (alpha_c = 7/2): P_12(1/32) = P_11(1/32) = 65/1024 -> 1089 / 2^17
    p12_crit = poly_from_profile(profiles["O12"], Fraction(1, 32))
    p11_crit = poly_from_profile(profiles["O11"], Fraction(1, 32))
    assert p12_crit == p11_crit == Fraction(65, 1024)
    assert (Fraction(1, 1) + p12_crit) / 128 == Fraction(1089, 1 << 17)

    # Verify exact double collision of O6 vs O8: P_8(x) - P_6(x) = (x - 1)(4x - 1)(8x - 1)
    # colliding at BOTH x = 1/4 (alpha = 2) and x = 1/8 (alpha = 5/2, moment 127/4096)
    for num, den in ((1, 2), (1, 4), (1, 6), (1, 8), (1, 16)):
        x = Fraction(num, den)
        diff68 = poly_from_profile(profiles["O8"], x) - poly_from_profile(profiles["O6"], x)
        assert diff68 == (x - 1) * (4 * x - 1) * (8 * x - 1)
        diff109 = poly_from_profile(profiles["O10"], x) - poly_from_profile(profiles["O9"], x)
        assert diff109 == 4 * x * (1 - x) * (1 - 4 * x)
    assert (Fraction(1, 1) + poly_from_profile(profiles["O6"], Fraction(1, 8))) / 128 == Fraction(127, 4096)
    assert (Fraction(1, 1) + poly_from_profile(profiles["O8"], Fraction(1, 8))) / 128 == Fraction(127, 4096)

    # Verify exact M_2 collisions separated at alpha = 3:
    assert sre_moment_from_profile(7, profiles["O6"], 2) == sre_moment_from_profile(7, profiles["O8"], 2)
    assert sre_moment_from_profile(7, profiles["O6"], 3) != sre_moment_from_profile(7, profiles["O8"], 3)
    assert sre_moment_from_profile(7, profiles["O9"], 2) == sre_moment_from_profile(7, profiles["O10"], 2)
    assert sre_moment_from_profile(7, profiles["O9"], 3) != sre_moment_from_profile(7, profiles["O10"], 3)

    # Verify stochastic dominance elimination of all 10 non-Pareto orbits (O1..O10):
    # For every non-Pareto orbit B, either O12 or O11 has strictly larger cumulative tail
    # (for every threshold r in {2, 4, 6}, #{a: rank >= r} is >=, with strict inequality at some r).
    def tails(prof: tuple[tuple[int, int], ...]) -> tuple[int, int, int]:
        d = dict(prof)
        t6 = d.get(6, 0)
        t4 = t6 + d.get(4, 0)
        t2 = t4 + d.get(2, 0)
        return (t2, t4, t6)

    t_o12 = tails(profiles["O12"])
    t_o11 = tails(profiles["O11"])
    assert t_o12 == (127, 126, 96)
    assert t_o11 == (127, 127, 64)
    for oid, prof in profiles.items():
        if oid in ("O11", "O12"):
            continue
        tb = tails(prof)
        dom_by_12 = all(a >= b for a, b in zip(t_o12, tb)) and t_o12 != tb
        dom_by_11 = all(a >= b for a, b in zip(t_o11, tb)) and t_o11 != tb
        assert dom_by_12 or dom_by_11, f"Orbit {oid} not stochastically dominated: {tb}"

    return {
        "gl7_total_hypergraphs": total_size,
        "o12_m2": Fraction(37, 1024),
        "o11_m2": Fraction(95, 2048),
        "crossing_x": Fraction(1, 32),
    }


def verify_theorem_6_1_random_alternating() -> dict[str, object]:
    """Certify Theorem 6.1: exact closed form 7/2^n - 14/4^n + 8/8^n for alpha=2 and general k=1,2,3."""
    for n in range(3, 12):
        closed_a2 = Fraction(7, 1 << n) - Fraction(14, 1 << (2 * n)) + Fraction(8, 1 << (3 * n))
        assert random_alternating_moment(n, 2) == closed_a2
        # Strict ordering: Dickson ceiling < random mean < 7/2^n
        assert dickson_ceiling_moment_alpha2(n) < closed_a2 < Fraction(7, 1 << n)
    # Cross-check exact formula at n=3,4 by exhaustive enumeration of all 2^C(n,3) hypergraphs
    for n in (3, 4):
        all_t = list(combinations(range(n), 3))
        total = 1 << len(all_t)
        for alpha in (2, 3, 4):
            acc = Fraction(0, 1)
            for mask in range(total):
                triples = [all_t[i] for i in range(len(all_t)) if (mask >> i) & 1]
                acc += sre_moment_from_profile(n, derivative_rank_profile(n, triples), alpha)
            assert acc / total == random_alternating_moment(n, alpha)
    return {"alpha2_checked_up_to_n": 11, "exhaustive_n3_n4_k123": True}


def run_all() -> dict[str, object]:
    verify_ast_zero_float(Path(__file__))
    res = {
        "ast_audit": "ZERO_FLOAT_AST_CLEAN",
        "theorem_2_1": verify_theorem_2_1_pauli_match(),
        "theorem_3_1": verify_theorem_3_1_n4_and_n5(),
        "theorem_4_1": verify_theorem_4_1_cubic_norm_and_gl6(),
        "theorem_5_1": verify_theorem_5_1_gl7_phase_transition(),
        "theorem_6_1": verify_theorem_6_1_random_alternating(),
    }
    return res


if __name__ == "__main__":
    summary = run_all()
    for key, val in summary.items():
        print(f"[PASS] {key}: {val}")
    print("ALL_HYPERGRAPH_SRE_THEOREMS_VERIFIED_EXACT_ZERO_FLOAT!")
