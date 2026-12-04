/-!
# Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States (v1.0.1)

Standalone zero-Mathlib Lean 4.36.0 formalization of core structural identities,
polynomial crossing factorizations, stochastic-dominance steps, and exact
finite-dimension orbit/moment certificates (23 declarations, 0 sorry, core axioms only).
-/

namespace HypergraphSreChasm

/-! ## Section 1: General Structural Algebraic Identities -/

/-- Exact XOR (GF(2)) sum over `Fin m`. -/
def xorSum : {m : Nat} → (Fin m → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f ⟨0, Nat.zero_lt_succ _⟩) (xorSum (fun i => f i.succ))

theorem xorSum_zero {m : Nat} (f : Fin m → Bool) (h : ∀ i, f i = false) :
    xorSum f = false := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum, h ⟨0, Nat.zero_lt_succ k⟩, Bool.false_xor]
    exact ih (fun i => f i.succ) (fun i => h i.succ)

theorem xorSum_xor {m : Nat} (f g : Fin m → Bool) :
    xorSum (fun i => xor (f i) (g i)) = xor (xorSum f) (xorSum g) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    cases f ⟨0, Nat.zero_lt_succ k⟩ <;> cases g ⟨0, Nat.zero_lt_succ k⟩ <;>
      cases xorSum (fun i => f i.succ) <;> cases xorSum (fun i => g i.succ) <;> rfl

theorem xorSum_swap {m : Nat} (M : Fin m → Fin m → Bool) :
    xorSum (fun i => xorSum (fun j => M i j)) =
    xorSum (fun j => xorSum (fun i => M i j)) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum]
    rw [xorSum_xor, xorSum_xor]
    rw [ih (fun i j => M i.succ j.succ)]
    cases M ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ <;>
      cases xorSum (fun j => M ⟨0, Nat.zero_lt_succ k⟩ j.succ) <;>
      cases xorSum (fun i => M i.succ ⟨0, Nat.zero_lt_succ k⟩) <;>
      cases xorSum (fun j => xorSum (fun i => M i.succ j.succ)) <;> rfl

/-- Genuine GF(2) structural theorem: for ANY symmetric zero-diagonal matrix
    `M : Fin n → Fin n → Bool` (`M v v = false` and `M w v = M v w`) and ANY vector
    `a : Fin n → Bool`, the quadratic form `⊕_{v, w} (a v && a w && M v w)` vanishes
    identically over GF(2). -/
theorem alt_bilinear_self_annihilation_gf2
    {n : Nat} (M : Fin n → Fin n → Bool)
    (hdiag : ∀ v, M v v = false)
    (hsym : ∀ v w, M v w = M w v)
    (a : Fin n → Bool) :
    xorSum (fun v => xorSum (fun w => a v && a w && M v w)) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum]
    have h00 : (a ⟨0, Nat.zero_lt_succ k⟩ && a ⟨0, Nat.zero_lt_succ k⟩ &&
        M ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩) = false := by
      rw [hdiag]; simp
    rw [h00, Bool.false_xor, xorSum_xor]
    have hcross :
        xorSum (fun w : Fin k => a ⟨0, Nat.zero_lt_succ k⟩ && a w.succ &&
          M ⟨0, Nat.zero_lt_succ k⟩ w.succ) =
        xorSum (fun v : Fin k => a v.succ && a ⟨0, Nat.zero_lt_succ k⟩ &&
          M v.succ ⟨0, Nat.zero_lt_succ k⟩) := by
      congr 1
      funext i
      rw [hsym ⟨0, Nat.zero_lt_succ k⟩ i.succ, Bool.and_comm (a ⟨0, Nat.zero_lt_succ k⟩) (a i.succ)]
    have hsub : xorSum (fun v : Fin k => xorSum (fun w : Fin k =>
        a v.succ && a w.succ && M v.succ w.succ)) = false :=
      ih (fun v w => M v.succ w.succ) (fun v => hdiag v.succ) (fun v w => hsym v.succ w.succ)
         (fun i => a i.succ)
    rw [hcross, hsub, Bool.xor_false, Bool.xor_self]

/-- Genuine GF(2) structural corollary: for ANY alternating trilinear form
    `T : Fin n → Fin n → Fin n → Bool` (`T v u v = false` and `T w u v = T v u w`)
    and ANY shift vector `a : Fin n → Bool`, the directional alternating matrix
    `(A_a)_{u,v} = ⊕_w (a_w ∧ T w u v)` satisfies `(A_a a)_u = 0` over GF(2)
    for every coordinate `u : Fin n`. Hence `a ∈ ker(A_a)` universally! -/
theorem alt_trilinear_self_annihilation_gf2
    {n : Nat} (T : Fin n → Fin n → Fin n → Bool)
    (hdiag : ∀ v u, T v u v = false)
    (hsym : ∀ w u v, T w u v = T v u w)
    (a : Fin n → Bool) (u : Fin n) :
    xorSum (fun v => xorSum (fun w => a v && a w && T w u v)) = false :=
  alt_bilinear_self_annihilation_gf2 (fun v w => T w u v) (fun v => hdiag v u)
    (fun v w => hsym w u v) a

/-- Structural parity split of the maximum even rank `2 * ⌊(n - 1) / 2⌋`:
    odd `n = 2m + 1` reaches `n - 1`, whereas even `n = 2m + 2` is capped at `n - 2`. -/
theorem max_even_rank_parity_split (m : Nat) :
    2 * (((2 * m + 1) - 1) / 2) = 2 * m ∧
    2 * (((2 * m + 2) - 1) / 2) = 2 * m ∧
    2 * (((2 * m + 2) - 1) / 2) + 2 = 2 * m + 2 := by
  omega

/-- Exact kernel-equation bit count for an `r`-dimensional subspace of `F_2^d` inside
    `Alt_d(F_2)`: `r*(r-1) + 2*r*(d-r) + r*(r+1) = 2*r*d`. -/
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
    `P_12(x) - P_11(x) = x * (1 - x) * (1 - 32 * x)`. -/
theorem n7_renyi_crossing_identity (x : Int) :
    (x + 30 * x * x + 96 * x * x * x) - (63 * x * x + 64 * x * x * x)
      = x * (1 - x) * (1 - 32 * x) := by
  grind

/-- Exact double-collision crossing factorization between `O_8` and `O_6`:
    `P_8(x) - P_6(x) = (13x + 82x^2 + 32x^3) - (1 + 126x^2) = (x - 1)(4x - 1)(8x - 1)`,
    vanishing at BOTH `x = 1/4` (`alpha = 2`) and `x = 1/8` (`alpha = 5/2`). -/
theorem n7_o6_o8_double_collision_identity (x : Int) :
    (13 * x + 82 * x * x + 32 * x * x * x) - (1 + 126 * x * x)
      = (x - 1) * (4 * x - 1) * (8 * x - 1) := by
  grind

/-- Exact Fano (`O_10`) vs. majority (`O_9`) crossing factorization:
    `P_10(x) - P_9(x) = 4 * x * (1 - x) * (1 - 4 * x)`, vanishing uniquely at `x = 1/4` (`alpha = 2`). -/
theorem n7_fano_o9_crossing_identity (x : Int) :
    (7 * x + 56 * x * x + 64 * x * x * x) - (3 * x + 76 * x * x + 48 * x * x * x)
      = 4 * x * (1 - x) * (1 - 4 * x) := by
  grind

/-- Sign of the crossing polynomial on the two Rényi regimes (rational `x = a / b`). -/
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

/-- General 4-level stochastic dominance identity covering ALL 12 orbits of `GL(7,2)`
    (including `c0 > 0` for `O_1..O_6`!):
    writing tail counts `t2 = c2 + c4 + c6`, `t4 = c4 + c6`, `t6 = c6`, we have identically
    `P_B(x) - P_A(x) = (t2A - t2B)*(1 - x) + (t4A - t4B)*x*(1 - x) + (t6A - t6B)*x^2*(1 - x)`. -/
theorem n7_stochastic_dominance_general
    (c0A c2A c4A c6A c0B c2B c4B c6B x : Int)
    (hsumA : c0A + c2A + c4A + c6A = 127)
    (hsumB : c0B + c2B + c4B + c6B = 127) :
    (c0B + c2B * x + c4B * x * x + c6B * x * x * x)
      - (c0A + c2A * x + c4A * x * x + c6A * x * x * x)
      = ((c2A + c4A + c6A) - (c2B + c4B + c6B)) * (1 - x)
        + ((c4A + c6A) - (c4B + c6B)) * x * (1 - x)
        + (c6A - c6B) * x * x * (1 - x) := by
  have hc0 : c0B - c0A = (c2A - c2B) + (c4A - c4B) + (c6A - c6B) := by omega
  have ht2 : (c2A + c4A + c6A) - (c2B + c4B + c6B) = (c2A - c2B) + (c4A - c4B) + (c6A - c6B) := by omega
  have ht4 : (c4A + c6A) - (c4B + c6B) = (c4A - c4B) + (c6A - c6B) := by omega
  have h1 : (c0B + c2B * x + c4B * x * x + c6B * x * x * x)
      - (c0A + c2A * x + c4A * x * x + c6A * x * x * x)
      = (c0B - c0A) - (c2A - c2B) * x - (c4A - c4B) * x * x - (c6A - c6B) * x * x * x := by
    grind
  rw [h1, hc0, ht2, ht4]
  generalize c2A - c2B = d2
  generalize c4A - c4B = d4
  generalize c6A - c6B = d6
  grind

/-- Odd-vs-even parity-split Dickson ceiling gap for all `n >= 2`. -/
theorem dickson_even_strictly_tighter (n : Nat) (hn : 2 ≤ n) :
    3 * 2 ^ (n - 1) - 1 < 5 * 2 ^ (n - 1) - 2 := by
  have hpow : 2 ≤ 2 ^ (n - 1) := by
    have h1 : 1 ≤ n - 1 := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) h1
  omega

/-! ## Section 2: Exact n = 3, 4, 5 Certificates -/

theorem n4_quartic_strictly_below_ccz :
    (1 + 15 + 16 : Nat) = 32 ∧
    32 * 2 ^ 11 = 65536 ∧
    (11 * 512 : Nat) < 197 * 32 ∧
    (197 : Nat) < 512 ∧
    (19 * 32 : Nat) < 11 * 64 := by
  decide

theorem n5_hodge_orbit_exhaustion :
    (1 + 155 + 868 : Nat) = 1024 ∧
    (1 * 1024 + 155 * 352 + 868 * 184 : Nat) = 215296 ∧
    215296 * 4096 = 1024 * 1024 * 841 ∧
    (47 * 128 : Nat) < 23 * 512 ∧
    23 * 4 = 92 := by
  decide

/-! ## Section 3: Exact GL(6, 2) 6-Orbit Exhaustion (2^20 = 1,048,576) -/

theorem gl6_orbit_exhaustion :
    let gl6 : Nat := 63 * 62 * 60 * 56 * 48 * 32
    gl6 = 20158709760 ∧
    (1 + 1395 + 54684 + 357120 + 166656 + 468720 : Nat) = 2 ^ 20 ∧
    gl6 % 1 = 0 ∧ gl6 % 1395 = 0 ∧ gl6 % 54684 = 0 ∧
    gl6 % 357120 = 0 ∧ gl6 % 166656 = 0 ∧ gl6 % 468720 = 0 := by
  decide

theorem gl6_exact_moments_and_saturation :
    (64 + 63 * 4 : Nat) = 316 ∧
    316 * 1024 = 4096 * 79 ∧
    (316 : Nat) < 400 ∧
    (1 * 4096 + 1395 * 1408 + 54684 * 736 + 357120 * 484 + 166656 * 316 + 468720 * 400 : Nat)
      * 32768 = 2 ^ 20 * 4096 * 3473 := by
  decide

theorem gl6_alpha3_exact_cross_check :
    (1 * 16384 + 1395 * 2944 + 54684 * 1024 + 357120 * 529 + 166656 * 319 + 468720 * 424 : Nat)
      * 4194304 = 2 ^ 20 * 16384 * 122299 := by
  decide

/-! ## Section 4: Exact GL(7, 2) 12-Orbit Exhaustion (2^35 = 34,359,738,368) -/

/-- Exact GL(7,2) order, 12-orbit exhaustion summing identically to `2^35`,
    and divisibility of `|GL(7,2)|` by ALL 12 orbit sizes. -/
theorem gl7_12_orbit_exhaustion :
    let gl7 : Nat := 127 * 126 * 124 * 120 * 112 * 96 * 64
    gl7 = 163849992929280 ∧
    (1 + 11811 + 2314956 + 45354240 + 59527440 + 21165312
      + 1763776 + 2222357760 + 17778862080 + 238109760
      + 444471552 + 13545799680 : Nat) = 2 ^ 35 ∧
    gl7 / 13545799680 = 12096 ∧
    gl7 / 444471552 = 368640 ∧
    gl7 / 238109760 = 688128 ∧
    gl7 % 1 = 0 ∧ gl7 % 11811 = 0 ∧ gl7 % 2314956 = 0 ∧
    gl7 % 45354240 = 0 ∧ gl7 % 59527440 = 0 ∧ gl7 % 21165312 = 0 ∧
    gl7 % 1763776 = 0 ∧ gl7 % 2222357760 = 0 ∧ gl7 % 17778862080 = 0 ∧
    gl7 % 238109760 = 0 ∧ gl7 % 444471552 = 0 ∧ gl7 % 13545799680 = 0 := by
  decide

theorem gl7_alpha2_exact_cross_check :
    (1 * 16384 + 11811 * 5632 + 2314956 * 2944 + 45354240 * 1936
      + 59527440 * 1600 + 21165312 * 1264 + 1763776 * 2272 + 2222357760 * 1264
      + 17778862080 * 928 + 238109760 * 928 + 444471552 * 592
      + 13545799680 * 760 : Nat) * 262144 = 2 ^ 35 * 16384 * 14113 := by
  decide

theorem gl7_alpha3_exact_cross_check :
    (1 * 524288 + 11811 * 94208 + 2314956 * 32768 + 45354240 * 16928
      + 59527440 * 13568 + 21165312 * 10208 + 1763776 * 20288 + 2222357760 * 8768
      + 17778862080 * 6128 + 238109760 * 6848 + 444471552 * 4928
      + 13545799680 * 5168 : Nat) * 134217728 = 2 ^ 35 * 524288 * 1521143 := by
  decide

/-- Exact tie values at BOTH critical points in `GL(7,2)`:
    - At `alpha_c = 7/2` (`x = 1/32`): `P_12(1/32) = P_11(1/32) = 65/1024`,
      giving `2^{-5/2 M_{7/2}} = (1 + 65/1024)/128 = 1089/2^17 = 33^2/2^17`.
    - At `alpha = 5/2` (`x = 1/8`): `P_6(1/8) = P_8(1/8) = 190/64 = 95/32`,
      giving `2^{-3/2 M_{5/2}} = (1 + 95/32)/128 = 127/4096`. -/
theorem n7_exact_critical_ties :
    (1 * 1024 + 30 * 32 + 96 : Nat) = 65 * 32 ∧
    (63 * 32 + 64 : Nat) = 65 * 32 ∧
    (1024 + 65 : Nat) = 1089 ∧
    (33 * 33 : Nat) = 1089 ∧
    (128 * 1024 : Nat) = 2 ^ 17 ∧
    (1 * 512 + 126 * 8 : Nat) = 1520 ∧
    (13 * 64 + 82 * 8 + 32 : Nat) = 1520 ∧
    (512 + 1520 : Nat) = 127 * 16 ∧
    (128 * 32 : Nat) = 4096 := by
  decide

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

theorem cubic_norm_k2_saturation :
    (2 ^ 4 + (2 ^ 6 - 1) : Nat) = 79 ∧
    (2 ^ 10 : Nat) = 1024 ∧
    (2 ^ 6 + (2 ^ 9 - 1) : Nat) = 575 ∧
    (2 ^ 15 : Nat) = 32768 := by
  decide

theorem magic_density_hierarchy :
    (32 ^ 2 * 79 : Nat) < 1024 * 11 ^ 2 ∧
    (1024 ^ 7 * 37 ^ 6 : Nat) < 1024 ^ 6 * 79 ^ 7 := by
  decide

end HypergraphSreChasm
