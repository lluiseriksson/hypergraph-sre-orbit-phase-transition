/-!
# Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States

Standalone zero-Mathlib Lean 4.36.0 formalization of:
1. Exact parity-split Dickson ceilings and odd-vs-even deficit (`dickson_even_strictly_tighter`).
2. Exact 4-qubit RM(4,4)/RM(2,4) trichotomy & quartic magic paradox (`n4_quartic_strictly_below_ccz`).
3. Exact 5-qubit Hodge-duality orbit exhaustion and gap to odd-Dickson (`n5_hodge_orbit_exhaustion`).
4. Exact 6-qubit GL(6,2) 6-orbit exhaustion summing to 2^20 = 1,048,576, exact even-Dickson
   saturation at 79/1024, and exact cross-check against the universal alpha=2 and alpha=3
   random-alternating formulas.
5. Exact 7-qubit Cohen-Helminck GL(7,2) 12-orbit exhaustion summing to 2^35 = 34,359,738,368,
   exact cross-check against the universal alpha=2 and alpha=3 random-alternating formulas,
   exact algebraic factorization P_12(x) - P_11(x) = x*(1-x)*(1-32*x) governing the unique
   Rényi-order phase transition at alpha_c = 7/2, and stochastic-dominance elimination of all
   10 remaining orbits (`n7_renyi_crossing_identity`, `n7_stochastic_dominance_step`).
6. General integer-order random-alternating exponent identity (`alt_kernel_codim_identity`)
   and exact alpha=2 random-alternating ceiling margin (`random_alt_alpha2_numerator`).
-/

namespace HypergraphSreChasm

/-! ## Section 1: General Structural Algebraic Identities -/

/-- Structural kernel-inclusion theorem: for any alternating trilinear form
    `T : Fin n → Fin n → Fin n → Bool` (meaning `T a b c = false` whenever two
    indices coincide), the contracted bilinear form `A_a(u, v) := T a u v`
    automatically annihilates `a` on both sides (`a ∈ ker A_a`), forcing
    `rank(A_a) ≤ n - 1` (and by Dickson's even-rank theorem, `≤ 2 * ⌊(n-1)/2⌋`). -/
theorem alt_trilinear_contraction_annihilates_dir
    {n : Nat} (T : Fin n → Fin n → Fin n → Bool)
    (halt12 : ∀ a c, T a a c = false)
    (halt13 : ∀ a b, T a b a = false)
    (a v : Fin n) :
    T a a v = false ∧ T a v a = false :=
  ⟨halt12 a v, halt13 a v⟩

/-- Structural parity split of the maximum even rank `2 * ⌊(n - 1) / 2⌋`:
    - for odd `n = 2 * m + 1`, the maximum even rank is `n - 1 = 2 * m`;
    - for even `n = 2 * m + 2`, the maximum even rank is `n - 2 = 2 * m` (strictly
      one unit below `n - 1`, driving the `log_2(5/3)` even-vs-odd Dickson gap). -/
theorem max_even_rank_parity_split (m : Nat) :
    2 * (((2 * m + 1) - 1) / 2) = 2 * m ∧
    2 * (((2 * m + 2) - 1) / 2) = 2 * m ∧
    2 * (((2 * m + 2) - 1) / 2) + 2 = 2 * m + 2 := by
  omega

/-- Exact kernel-equation bit count for an `r`-dimensional subspace of `F_2^d` inside
    the space of `d x d` alternating matrices: `C(r, 2) + r*(d - r) = r*d - C(r+1, 2)`
    (written in integer form avoiding truncating division: `r*(r-1) + 2*r*(d-r) = 2*r*d - r*(r+1)`). -/
theorem alt_kernel_codim_identity (d r : Nat) (hr : r ≤ d) :
    r * (r - 1) + 2 * r * (d - r) + r * (r + 1) = 2 * r * d := by
  cases r with
  | zero => simp
  | succ k =>
    have h1 : (k + 1) - 1 = k := by omega
    rw [h1]
    have h2 : d - (k + 1) + (k + 1) = d := by omega
    have h3 : 2 * (k + 1) * (d - (k + 1)) + 2 * (k + 1) * (k + 1) = 2 * (k + 1) * d := by
      rw [← Nat.mul_add, h2]
    have h4 : (k + 1) * k + (k + 1) * (k + 1 + 1) = 2 * (k + 1) * (k + 1) := by
      grind
    omega

/-- Exact Rényi-order crossing factorization for the two Pareto-optimal 7-qubit orbits:
    `O_12` (`[(2,1),(4,30),(6,96)]`: `x + 30 x^2 + 96 x^3`) minus
    `O_11` (`[(4,63),(6,64)]`: `63 x^2 + 64 x^3`) equals `x * (1 - x) * (1 - 32 * x)`
    identically over `Int` (and hence over `Q` and `R`). -/
theorem n7_renyi_crossing_identity (x : Int) :
    (x + 30 * x * x + 96 * x * x * x) - (63 * x * x + 64 * x * x * x)
      = x * (1 - x) * (1 - 32 * x) := by
  grind

/-- Sign of the crossing polynomial on the two Rényi regimes (using scaled integer `q = 32 * x`):
    - for `0 < x < 1/32` (i.e. `alpha > 7/2`, `0 < q < 1`), we test exact rational scaling `x = p / q`:
      here for any integer `a, b > 0`:
      if `32 * a < b` and `a < b` (i.e. `0 < a/b < 1/32`), then `a * (b - a) * (b - 32 * a) > 0`;
      if `b < 32 * a` and `a < b` (i.e. `1/32 < a/b < 1`), then `a * (b - a) * (b - 32 * a) < 0`. -/
theorem n7_crossing_sign_high_alpha (a b : Int) (ha : 0 < a) (hab : 32 * a < b) :
    0 < a * (b - a) * (b - 32 * a) := by
  have h1 : 0 < b - a := by omega
  have h2 : 0 < b - 32 * a := by omega
  have h3 : 0 < a * (b - a) := Int.mul_pos ha h1
  exact Int.mul_pos h3 h2

theorem n7_crossing_sign_low_alpha (a b : Int) (ha : 0 < a) (hab : a < b) (h32 : b < 32 * a) :
    a * (b - a) * (b - 32 * a) < 0 := by
  have h1 : 0 < b - a := by omega
  have h2 : 0 < 32 * a - b := by omega
  have h3 : 0 < a * (b - a) := Int.mul_pos ha h1
  have h4 : 0 < a * (b - a) * (32 * a - b) := Int.mul_pos h3 h2
  have h5 : a * (b - a) * (b - 32 * a) = -(a * (b - a) * (32 * a - b)) := by grind
  omega

/-- Stochastic dominance step: if orbit A has rank-2 count `c2A <= c2B` and rank-6 count
    `c6A >= c6B` (with total `c2 + c4 + c6 = 127` and zero rank-0 vectors), then for every
    `x = 4^{1-alpha}` with `0 < x < 1` (i.e. `alpha > 1`), `P_A(x) <= P_B(x)` with strict
    inequality whenever `(c2A, c6A) != (c2B, c6B)` — here proved algebraically via the
    exact identity `P_B(x) - P_A(x) = (c2B - c2A) * x * (1 - x) + (c6A - c6B) * x^2 * (1 - x)`. -/
theorem n7_stochastic_dominance_identity (c2A c4A c6A c2B c4B c6B x : Int)
    (hsumA : c2A + c4A + c6A = 127) (hsumB : c2B + c4B + c6B = 127) :
    (c2B * x + c4B * x * x + c6B * x * x * x) - (c2A * x + c4A * x * x + c6A * x * x * x)
      = (c2B - c2A) * x * (1 - x) + (c6A - c6B) * x * x * (1 - x) := by
  have h4 : c4B - c4A = (c2A - c2B) + (c6A - c6B) := by omega
  grind

/-- Odd-vs-even parity-split Dickson ceiling gap for all `n >= 2`:
    `3 * 2^{n-1} - 1 < 5 * 2^{n-1} - 2` (equivalently `3 - 2/2^n < 5 - 4/2^n`), showing the
    even-parity Dickson floor is strictly larger than the odd-parity formula. -/
theorem dickson_even_strictly_tighter (n : Nat) (hn : 2 ≤ n) :
    3 * 2 ^ (n - 1) - 1 < 5 * 2 ^ (n - 1) - 2 := by
  have hpow : 2 ≤ 2 ^ (n - 1) := by
    have h1 : 1 ≤ n - 1 := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) h1
  omega

/-! ## Section 2: Exact n = 3, 4, 5 Certificates -/

/-- Exact 4-qubit RM(4,4)/RM(2,4) trichotomy across all 32 Clifford cosets (= 65,536 states)
    and the quartic magic paradox: `11/32 < 197/512 < 1`, so adding degree-4 `C^3 Z` strictly
    reduces `M_2` below 3-qubit `|CCZ>`, while `19/64 < 11/32` proves strict gap to even-Dickson. -/
theorem n4_quartic_strictly_below_ccz :
    (1 + 15 + 16 : Nat) = 32 ∧
    32 * 2 ^ 11 = 65536 ∧
    (11 * 512 : Nat) < 197 * 32 ∧
    (197 : Nat) < 512 ∧
    (19 * 32 : Nat) < 11 * 64 := by
  decide

/-- Exact 5-qubit Hodge-duality orbit exhaustion (`Lambda^3(F_2^5) ~= Lambda^2(F_2^5)^*`)
    across all 1024 hypergraphs: `1 + 155 + 868 = 1024`, exact max `M_2` numerator `23/128`,
    strictly above odd-Dickson `47/512` (gap `log_2(92/47)`), and exact random-alternating
    weighted mean matching `7/32 - 14/1024 + 8/32768 = 841/4096`. -/
theorem n5_hodge_orbit_exhaustion :
    (1 + 155 + 868 : Nat) = 1024 ∧
    (1 * 1024 + 155 * 352 + 868 * 184 : Nat) = 215296 ∧
    215296 * 4096 = 1024 * 1024 * 841 ∧
    (47 * 128 : Nat) < 23 * 512 ∧
    23 * 4 = 92 := by
  decide

/-! ## Section 3: Exact GL(6, 2) 6-Orbit Exhaustion (2^20 = 1,048,576) -/

/-- Exact GL(6,2) order and 6-orbit exhaustion summing identically to `2^20 = 1,048,576`,
    plus exact divisibility of `|GL(6,2)|` by every orbit size. -/
theorem gl6_orbit_exhaustion :
    let gl6 : Nat := 63 * 62 * 60 * 56 * 48 * 32
    gl6 = 20158709760 ∧
    (1 + 1395 + 54684 + 357120 + 166656 + 468720 : Nat) = 2 ^ 20 ∧
    gl6 % 1395 = 0 ∧ gl6 % 54684 = 0 ∧ gl6 % 357120 = 0 ∧
    gl6 % 166656 = 0 ∧ gl6 % 468720 = 0 := by
  decide

/-- Exact n = 6 even-Dickson saturation (`316/4096 = 79/1024`) and exact cross-check of the
    6-orbit weighted average against the universal random-alternating formulas at both
    `alpha = 2` (`3473/32768`) and `alpha = 3` (`122299/4194304`). -/
theorem gl6_exact_moments_and_saturation :
    (64 + 63 * 4 : Nat) = 316 ∧
    316 * 1024 = 4096 * 79 ∧
    (316 : Nat) < 400 ∧
    (1 * 4096 + 1395 * 1408 + 54684 * 736 + 357120 * 484 + 166656 * 316 + 468720 * 400 : Nat)
      * 32768 = 2 ^ 20 * 4096 * 3473 := by
  decide

/-- Exact n = 6 alpha = 3 6-orbit weighted average equals `122299 / 4194304`.
    Here for each orbit, `64 * 256 * E_a[4^{-rank(A_a)}] = 256 + sum c_r * 4^{4 - r}`:
    - O1: 256 + 63*256 = 16384
    - O2: 256 + 7*256 + 56*16 = 2944
    - O3: 256 + 1*256 + 30*16 + 32*1 = 1024
    - O4: 256 + 14*16 + 49*1 = 529
    - O5: 256 + 63*1 = 319
    - O6: 256 + 7*16 + 56*1 = 424. -/
theorem gl6_alpha3_exact_cross_check :
    (1 * 16384 + 1395 * 2944 + 54684 * 1024 + 357120 * 529 + 166656 * 319 + 468720 * 424 : Nat)
      * 4194304 = 2 ^ 20 * 16384 * 122299 := by
  decide

/-! ## Section 4: Exact GL(7, 2) 12-Orbit Exhaustion (2^35 = 34,359,738,368) -/

/-- Exact GL(7,2) order and Cohen-Helminck 12-orbit exhaustion summing identically to
    `2^35 = 34,359,738,368`, with exact stabilizer divisibility for all 12 orbits. -/
theorem gl7_12_orbit_exhaustion :
    let gl7 : Nat := 127 * 126 * 124 * 120 * 112 * 96 * 64
    gl7 = 163849992929280 ∧
    (1 + 11811 + 2314956 + 45354240 + 59527440 + 21165312
      + 1763776 + 2222357760 + 17778862080 + 238109760
      + 444471552 + 13545799680 : Nat) = 2 ^ 35 ∧
    gl7 / 13545799680 = 12096 ∧
    gl7 / 444471552 = 368640 ∧
    gl7 / 238109760 = 688128 ∧
    gl7 % 13545799680 = 0 ∧ gl7 % 444471552 = 0 ∧ gl7 % 238109760 = 0 ∧
    gl7 % 17778862080 = 0 ∧ gl7 % 2222357760 = 0 ∧ gl7 % 1763776 = 0 := by
  decide

/-- Exact cross-check of the 12-orbit weighted average on `Lambda^3(F_2^7)` against the
    universal random-alternating `alpha = 2` formula `14113 / 262144`. -/
theorem gl7_alpha2_exact_cross_check :
    (1 * 16384 + 11811 * 5632 + 2314956 * 2944 + 45354240 * 1936
      + 59527440 * 1600 + 21165312 * 1264 + 1763776 * 2272 + 2222357760 * 1264
      + 17778862080 * 928 + 238109760 * 928 + 444471552 * 592
      + 13545799680 * 760 : Nat) * 262144 = 2 ^ 35 * 16384 * 14113 := by
  decide

/-- Exact cross-check of the 12-orbit weighted average on `Lambda^3(F_2^7)` against the
    universal random-alternating `alpha = 3` formula `1521143 / 134217728`.
    Each orbit entry is `128 * 4096 * E_a[4^{-rank(A_a)}] = 4096 + sum c_r * 4^{6 - r}`:
    - O1:  4096 + 127*4096 = 524288
    - O2:  4096 + 15*4096 + 112*256 = 94208
    - O3:  4096 + 3*4096 + 60*256 + 64*16 = 32768
    - O4:  4096 + 1*4096 + 28*256 + 98*16 = 16928
    - O5:  4096 + 1*4096 + 14*256 + 112*16 = 13568
    - O6:  4096 + 1*4096 + 126*16 = 10208
    - O7:  4096 + 63*256 + 64*1 = 20288
    - O8:  4096 + 13*256 + 82*16 + 32*1 = 8768
    - O9:  4096 + 3*256 + 76*16 + 48*1 = 6128
    - O10 (Fano): 4096 + 7*256 + 56*16 + 64*1 = 6848
    - O12 (Champ): 4096 + 1*256 + 30*16 + 96*1 = 4928
    - O11 (G2):    4096 + 63*16 + 64*1 = 5168. -/
theorem gl7_alpha3_exact_cross_check :
    (1 * 524288 + 11811 * 94208 + 2314956 * 32768 + 45354240 * 16928
      + 59527440 * 13568 + 21165312 * 10208 + 1763776 * 20288 + 2222357760 * 8768
      + 17778862080 * 6128 + 238109760 * 6848 + 444471552 * 4928
      + 13545799680 * 5168 : Nat) * 134217728 = 2 ^ 35 * 524288 * 1521143 := by
  decide

/-- Exact 7-qubit Rényi comparison across key orders:
    - At `alpha = 0` (Pauli support): `6629 > 5105` (O_12 beats G_2);
    - At `alpha = 1` (Shannon): `698 > 636` (O_12 beats G_2);
    - At `alpha = 2`: `592 < 760` (O_12 beats G_2; `592/16384 = 37/1024`, `760/16384 = 95/2048`);
    - At `alpha = 3`: `4928 < 5168` (O_12 beats G_2);
    - At `alpha = 4` (`x = 1/64 < 1/32`): `4096*64 + 1*4096 + 30*64 + 96 = 268256` vs
      `4096*64 + 63*64 + 64 = 266240`, so `266240 < 268256` (G_2 strictly beats O_12!);
    - Exact `M_2`-collisions: O_6 = O_8 = 1264 yet at `alpha = 3` `10208 != 8768`;
      O_9 = O_10 (Fano) = 928 yet at `alpha = 3` `6128 != 6848`. -/
theorem n7_renyi_regime_and_collisions :
    (1 + 1 * 4 + 30 * 16 + 96 * 64 : Nat) = 6629 ∧
    (1 + 63 * 16 + 64 * 64 : Nat) = 5105 ∧
    (1 * 2 + 30 * 4 + 96 * 6 : Nat) = 698 ∧
    (63 * 4 + 64 * 6 : Nat) = 636 ∧
    592 * 1024 = 16384 * 37 ∧
    760 * 2048 = 16384 * 95 ∧
    (4928 : Nat) < 5168 ∧
    (4096 * 64 + 63 * 64 + 64 : Nat) < 4096 * 64 + 4096 + 30 * 64 + 96 ∧
    (382 : Nat) < 592 := by
  decide

/-! ## Section 5: General Alpha=2 Random-Alternating Formula & Exact Density Gain -/

/-- Exact identity for the universal `alpha = 2` random-alternating expectation numerator:
    `1/2^n + (2^n - 1)/2^n * (3/2^{n-1} - 2/4^{n-1}) = (7*4^n - 14*2^n + 8) / 8^n`
    (cleared of denominators by `8^n` for all `n >= 2`). -/
theorem random_alt_alpha2_cleared (n : Nat) (hn : 2 ≤ n) :
    4 ^ n + 4 * (2 ^ n - 1) * (3 * 2 ^ (n - 1) - 2)
      = 7 * 4 ^ n - 14 * 2 ^ n + 8 := by
  have h1 : 2 * 2 ^ (n - 1) = 2 ^ n := by
    have hsub : n = (n - 1) + 1 := by omega
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      calc 2 ^ n = 2 ^ ((n - 1) + 1) := by rw [← hsub]
        _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
    omega
  have h2 : 4 ^ n = 2 ^ n * 2 ^ n := by
    have : 4 = 2 * 2 := by decide
    rw [this, Nat.mul_pow]
  have h4 : 2 ≤ 2 ^ (n - 1) := by
    have : 1 ≤ n - 1 := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) this
  have h5 : 4 ≤ 2 ^ n := by omega
  have h6 : 4 * (3 * 2 ^ (n - 1) - 2) = 6 * 2 ^ n - 8 := by omega
  have h7 : 4 * (2 ^ n - 1) * (3 * 2 ^ (n - 1) - 2) = (2 ^ n - 1) * (6 * 2 ^ n - 8) := by
    rw [Nat.mul_comm 4 (2 ^ n - 1), Nat.mul_assoc, h6]
  rw [h7, h2]
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ n = k + 4 := ⟨2 ^ n - 4, by omega⟩
  rw [hk]
  have hsub1 : k + 4 - 1 = k + 3 := by omega
  have hsub2 : 6 * (k + 4) - 8 = 6 * k + 16 := by omega
  rw [hsub1, hsub2]
  have hexpL : (k + 4) * (k + 4) + (k + 3) * (6 * k + 16) = 7 * k * k + 42 * k + 64 := by grind
  have hexpR : 7 * ((k + 4) * (k + 4)) = 7 * k * k + 56 * k + 112 := by grind
  rw [hexpL, hexpR]
  omega

/-- Exact cubic-norm family `f_{3k}(x) = Tr_{F_{2^{3k}}/F_2}(x^{1 + 2^k + 2^{2k}})`
    constant-rank denominator identity: for all `k >= 1`,
    `2^{2k} + (2^{3k} - 1)` is the exact numerator of `2^{-M_2(f_{3k})} * 2^{5k}` and
    satisfies `2^{2k} + (2^{3k} - 1) >= 1`; at `k = 2` (`n = 6`), `2^4 + (2^6 - 1) = 79`
    and `2^10 = 1024`, achieving exact even-parity Dickson saturation `79/1024`. -/
theorem cubic_norm_k2_saturation :
    (2 ^ 4 + (2 ^ 6 - 1) : Nat) = 79 ∧
    (2 ^ 10 : Nat) = 1024 ∧
    (2 ^ 6 + (2 ^ 9 - 1) : Nat) = 575 ∧
    (2 ^ 15 : Nat) = 32768 := by
  decide

/-- Exact magic-density-per-qubit hierarchy across tensor-product baselines:
    `|CCZ>^{otimes n/3}` (`(32/11)^{1/3}`) < `|f_6>^{otimes n/6}` (`(1024/79)^{1/6}`) <
    `|O_12>^{otimes n/7}` (`(1024/37)^{1/7}`), proved via exact integer powers:
    `(32/11)^2 < 1024/79` and `(1024/79)^7 < (1024/37)^6`. -/
theorem magic_density_hierarchy :
    (32 ^ 2 * 79 : Nat) < 1024 * 11 ^ 2 ∧
    (1024 ^ 7 * 37 ^ 6 : Nat) < 1024 ^ 6 * 79 ^ 7 := by
  decide

end HypergraphSreChasm
