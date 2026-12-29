/-
  Scheme22AdditiveConflict.lean
  ---------------------------------------------------------------------------
  Erdos Problem #287 (Project 522 / Scheme 22, Round 5 Direction R5-A)
  Exact additive 4-cycle equations and modular/GCD/rank-2 corollaries,
  adjacent and subsequence GCD telescoping bounds in exact AM-GM integer-power
  and logarithmic forms (rows, columns, suffixes, arbitrary subsequences),
  the exact quadratic 2H - G_X - G_Y identity bounding both ln L_gap and ln Z
  (closing homogeneous/zero-fluctuation dense pseudo-clusters), and basic
  sumset/divisor lower bounds on L_gap.
-/

import Erdos287.Scheme21RoughConflict

namespace Erdos287.Scheme22AdditiveConflict

open scoped BigOperators
open Erdos287.Scheme20Nonlinear
open Erdos287.Scheme20CrossScale
open Erdos287.Scheme21RoughConflict

/-! ## 1. Exact 4-Cycle Additive Equations, Non-degeneracy, GCD Law, and Rank-2 -/

/-- Exact 4-cycle additive identity: `h_{i,j} + h_{i',j'} = h_{i,j'} + h_{i',j}`. -/
theorem four_cycle_eq {m : ℕ} (C : CrossDivisibleCluster m) (i i' j j' : Fin m) :
    C.gap i j + C.gap i' j' = C.gap i j' + C.gap i' j := by
  dsimp [CrossDivisibleCluster.gap]
  have h1 : C.X i < C.Y j := C.sep i j
  have h2 : C.X i' < C.Y j' := C.sep i' j'
  have h3 : C.X i < C.Y j' := C.sep i j'
  have h4 : C.X i' < C.Y j := C.sep i' j
  omega

/-- Row-difference form of the 4-cycle identity: for `j ≤ j'`,
    `h_{i,j'} - h_{i,j} = h_{i',j'} - h_{i',j}` (both equal `Y_{j'} - Y_j`). -/
theorem four_cycle_row_diff_eq {m : ℕ} (C : CrossDivisibleCluster m)
    (i i' : Fin m) {j j' : Fin m} (_hj : j ≤ j') :
    C.gap i j' - C.gap i j = C.gap i' j' - C.gap i' j := by
  dsimp [CrossDivisibleCluster.gap]
  have h1 : C.X i < C.Y j := C.sep i j
  have h2 : C.X i < C.Y j' := C.sep i j'
  have h3 : C.X i' < C.Y j := C.sep i' j
  have h4 : C.X i' < C.Y j' := C.sep i' j'
  omega

/-- Column-difference form of the 4-cycle identity: for `i ≤ i'`,
    `h_{i,j} - h_{i',j} = h_{i,j'} - h_{i',j'}` (both equal `X_{i'} - X_i`). -/
theorem four_cycle_col_diff_eq {m : ℕ} (C : CrossDivisibleCluster m)
    {i i' : Fin m} (_hi : i ≤ i') (j j' : Fin m) :
    C.gap i j - C.gap i' j = C.gap i j' - C.gap i' j' := by
  dsimp [CrossDivisibleCluster.gap]
  have h1 : C.X i < C.Y j := C.sep i j
  have h2 : C.X i' < C.Y j := C.sep i' j
  have h3 : C.X i < C.Y j' := C.sep i j'
  have h4 : C.X i' < C.Y j' := C.sep i' j'
  omega

/-- Strict partial order of the 4-cycle entries for `i < i'` and `j < j'`. -/
theorem four_cycle_strict_order {m : ℕ} (C : CrossDivisibleCluster m)
    {i i' j j' : Fin m} (hi : i < i') (hj : j < j') :
    C.gap i' j < C.gap i j ∧
    C.gap i' j < C.gap i' j' ∧
    C.gap i j < C.gap i j' ∧
    C.gap i' j' < C.gap i j' :=
  ⟨gap_col_strictAnti C j hi,
   gap_row_strictMono C i' hj,
   gap_row_strictMono C i hj,
   gap_col_strictAnti C j' hi⟩

/-- All four gaps of a proper 4-cycle (`i < i'`, `j < j'`) are pairwise distinct. -/
theorem four_cycle_pairwise_ne {m : ℕ} (C : CrossDivisibleCluster m)
    {i i' j j' : Fin m} (hi : i < i') (hj : j < j') :
    C.gap i j ≠ C.gap i' j' ∧
    C.gap i j ≠ C.gap i j' ∧
    C.gap i j ≠ C.gap i' j ∧
    C.gap i' j' ≠ C.gap i j' ∧
    C.gap i' j' ≠ C.gap i' j ∧
    C.gap i j' ≠ C.gap i' j := by
  have hinj := C.gap_strict_injective
  have hni : i ≠ i' := ne_of_lt hi
  have hnj : j ≠ j' := ne_of_lt hj
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hp : (i, j) = (i', j') := hinj h; exact hni (congrArg Prod.fst hp)
  · have hp : (i, j) = (i, j') := hinj h; exact hnj (congrArg Prod.snd hp)
  · have hp : (i, j) = (i', j) := hinj h; exact hni (congrArg Prod.fst hp)
  · have hp : (i', j') = (i, j') := hinj h; exact hni (congrArg Prod.fst hp).symm
  · have hp : (i', j') = (i', j) := hinj h; exact hnj (congrArg Prod.snd hp).symm
  · have hp : (i, j') = (i', j) := hinj h; exact hni (congrArg Prod.fst hp)

/-- Non-degeneracy of every proper 4-cycle as a 4-term equation
    `h_{i,j} + h_{i',j'} - h_{i,j'} - h_{i',j} = 0` in `ℤ`:
    every nonempty proper subsum (size 1, 2, or 3) is strictly nonzero. -/
theorem four_cycle_nondegenerate {m : ℕ} (C : CrossDivisibleCluster m)
    {i i' j j' : Fin m} (hi : i < i') (hj : j < j') :
    let a : ℤ := C.gap i j
    let b : ℤ := C.gap i' j'
    let c : ℤ := C.gap i j'
    let d : ℤ := C.gap i' j
    a + b - c - d = 0 ∧
    (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) ∧
    (a + b ≠ 0 ∧ a - c ≠ 0 ∧ a - d ≠ 0 ∧ b - c ≠ 0 ∧ b - d ≠ 0 ∧ -c - d ≠ 0) ∧
    (a + b - c ≠ 0 ∧ a + b - d ≠ 0 ∧ a - c - d ≠ 0 ∧ b - c - d ≠ 0) := by
  intro a b c d
  have hpos_a : 0 < a := Int.natCast_pos.mpr (C.gap_pos i j)
  have hpos_b : 0 < b := Int.natCast_pos.mpr (C.gap_pos i' j')
  have hpos_c : 0 < c := Int.natCast_pos.mpr (C.gap_pos i j')
  have hpos_d : 0 < d := Int.natCast_pos.mpr (C.gap_pos i' j)
  have heq : a + b = c + d := by
    change ((C.gap i j : ℤ) + (C.gap i' j' : ℤ)) = (C.gap i j' : ℤ) + (C.gap i' j : ℤ)
    exact_mod_cast four_cycle_eq C i i' j j'
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_cycle_pairwise_ne C hi hj
  have hab' : a ≠ b := fun h => hab (Int.ofNat.inj h)
  have hac' : a ≠ c := fun h => hac (Int.ofNat.inj h)
  have had' : a ≠ d := fun h => had (Int.ofNat.inj h)
  have hbc' : b ≠ c := fun h => hbc (Int.ofNat.inj h)
  have hbd' : b ≠ d := fun h => hbd (Int.ofNat.inj h)
  refine ⟨by omega,
          ⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩⟩

/-- Opposite-diagonal divisibility equivalence from the bipartite rectangle law:
    `d ∣ h_{i,j} ∧ d ∣ h_{i',j'} ↔ d ∣ h_{i,j'} ∧ d ∣ h_{i',j}`. -/
theorem four_cycle_dvd_cross {m : ℕ} (C : CrossDivisibleCluster m) (d : ℕ)
    (i i' j j' : Fin m) :
    (d ∣ C.gap i j ∧ d ∣ C.gap i' j') ↔ (d ∣ C.gap i j' ∧ d ∣ C.gap i' j) := by
  simp only [C.dvd_gap_iff]
  tauto

/-- Exact 4-cycle GCD law:
    `gcd(h_{i,j}, h_{i',j'}) = gcd(h_{i,j'}, h_{i',j})`. -/
theorem four_cycle_gcd_eq {m : ℕ} (C : CrossDivisibleCluster m) (i i' j j' : Fin m) :
    Nat.gcd (C.gap i j) (C.gap i' j') = Nat.gcd (C.gap i j') (C.gap i' j) := by
  apply Nat.dvd_antisymm
  · have h1 : Nat.gcd (C.gap i j) (C.gap i' j') ∣ C.gap i j := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (C.gap i j) (C.gap i' j') ∣ C.gap i' j' := Nat.gcd_dvd_right _ _
    obtain ⟨hc1, hc2⟩ := (four_cycle_dvd_cross C _ i i' j j').mp ⟨h1, h2⟩
    exact Nat.dvd_gcd hc1 hc2
  · have h1 : Nat.gcd (C.gap i j') (C.gap i' j) ∣ C.gap i j' := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (C.gap i j') (C.gap i' j) ∣ C.gap i' j := Nat.gcd_dvd_right _ _
    obtain ⟨hc1, hc2⟩ := (four_cycle_dvd_cross C _ i i' j j').mpr ⟨h1, h2⟩
    exact Nat.dvd_gcd hc1 hc2

/-- Characterization of the common 4-cycle GCD as `gcd(gcd(X_i, X_{i'}), gcd(Y_j, Y_{j'}))`. -/
theorem four_cycle_gcd_eq_corners {m : ℕ} (C : CrossDivisibleCluster m) (i i' j j' : Fin m) :
    Nat.gcd (C.gap i j) (C.gap i' j') =
      Nat.gcd (Nat.gcd (C.X i) (C.X i')) (Nat.gcd (C.Y j) (C.Y j')) := by
  apply Nat.dvd_antisymm
  · set g := Nat.gcd (C.gap i j) (C.gap i' j')
    obtain ⟨hXi, hYj⟩ := (C.dvd_gap_iff g i j).mp (Nat.gcd_dvd_left _ _)
    obtain ⟨hXi', hYj'⟩ := (C.dvd_gap_iff g i' j').mp (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_gcd (Nat.dvd_gcd hXi hXi') (Nat.dvd_gcd hYj hYj')
  · set g := Nat.gcd (Nat.gcd (C.X i) (C.X i')) (Nat.gcd (C.Y j) (C.Y j'))
    have hX := Nat.gcd_dvd_left (Nat.gcd (C.X i) (C.X i')) (Nat.gcd (C.Y j) (C.Y j'))
    have hY := Nat.gcd_dvd_right (Nat.gcd (C.X i) (C.X i')) (Nat.gcd (C.Y j) (C.Y j'))
    have h1 : g ∣ C.gap i j :=
      (C.dvd_gap_iff g i j).mpr ⟨dvd_trans hX (Nat.gcd_dvd_left _ _),
                                 dvd_trans hY (Nat.gcd_dvd_left _ _)⟩
    have h2 : g ∣ C.gap i' j' :=
      (C.dvd_gap_iff g i' j').mpr ⟨dvd_trans hX (Nat.gcd_dvd_right _ _),
                                   dvd_trans hY (Nat.gcd_dvd_right _ _)⟩
    exact Nat.dvd_gcd h1 h2

/-- Dividing a 4-cycle by its common GCD produces a primitive 4-term equation with
    coprime left pair and coprime right pair. -/
theorem four_cycle_primitive_eq {m : ℕ} (C : CrossDivisibleCluster m) (i i' j j' : Fin m) :
    let g := Nat.gcd (C.gap i j) (C.gap i' j')
    C.gap i j / g + C.gap i' j' / g = C.gap i j' / g + C.gap i' j / g ∧
    Nat.Coprime (C.gap i j / g) (C.gap i' j' / g) ∧
    Nat.Coprime (C.gap i j' / g) (C.gap i' j / g) := by
  intro g
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.gap_pos i j)))
  have hg_eq : g = Nat.gcd (C.gap i j') (C.gap i' j) := four_cycle_gcd_eq C i i' j j'
  have hd1 : g ∣ C.gap i j := Nat.gcd_dvd_left _ _
  have hd2 : g ∣ C.gap i' j' := Nat.gcd_dvd_right _ _
  have hd3 : g ∣ C.gap i j' := by rw [hg_eq]; exact Nat.gcd_dvd_left _ _
  have hd4 : g ∣ C.gap i' j := by rw [hg_eq]; exact Nat.gcd_dvd_right _ _
  have hsum : C.gap i j / g + C.gap i' j' / g = C.gap i j' / g + C.gap i' j / g := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2,
        Nat.mul_div_cancel' hd3, Nat.mul_div_cancel' hd4]
    exact four_cycle_eq C i i' j j'
  have hcop1 : Nat.Coprime (C.gap i j / g) (C.gap i' j' / g) := by
    rw [Nat.Coprime]
    have hmul : g * Nat.gcd (C.gap i j / g) (C.gap i' j' / g) = g * 1 := by
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hcop2 : Nat.Coprime (C.gap i j' / g) (C.gap i' j / g) := by
    rw [Nat.Coprime]
    have hmul : g * Nat.gcd (C.gap i j' / g) (C.gap i' j / g) = g * 1 := by
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hd3, Nat.mul_div_cancel' hd4, mul_one, ← hg_eq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  exact ⟨hsum, hcop1, hcop2⟩

/-- Modular 4-cycle corollary: if `d ∣ h_{i,j}`, then `h_{i',j'} ≡ h_{i,j'} + h_{i',j} [MOD d]`. -/
theorem four_cycle_mod_sum {m : ℕ} (C : CrossDivisibleCluster m) {d : ℕ}
    (i i' j j' : Fin m) (hd : d ∣ C.gap i j) :
    C.gap i' j' ≡ C.gap i j' + C.gap i' j [MOD d] := by
  have heq := four_cycle_eq C i i' j j'
  have h0 : C.gap i j ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hd
  calc
    C.gap i' j' = 0 + C.gap i' j' := (zero_add _).symm
    _ ≡ C.gap i j + C.gap i' j' [MOD d] := Nat.ModEq.add_right _ h0.symm
    _ = C.gap i j' + C.gap i' j := heq

/-- Modular prime corollary: if `p ∣ h_{i,j}` and `p ∣ h_{i',j'}`, then `p ∣ h_{i,j'}` and
    `p ∣ h_{i',j}` (and in particular `p ∣ h_{i,j'} + h_{i',j}`). -/
theorem four_cycle_dvd_of_diag_dvd {m : ℕ} (C : CrossDivisibleCluster m) {d : ℕ}
    (i i' j j' : Fin m) (h1 : d ∣ C.gap i j) (h2 : d ∣ C.gap i' j') :
    d ∣ C.gap i j' ∧ d ∣ C.gap i' j ∧ d ∣ C.gap i j' + C.gap i' j := by
  obtain ⟨hc1, hc2⟩ := (four_cycle_dvd_cross C d i i' j j').mp ⟨h1, h2⟩
  exact ⟨hc1, hc2, dvd_add hc1 hc2⟩

/-- Every `3 × 3` minor of the gap matrix `(h_{ij})` over `ℤ` vanishes identically
    (reflecting `rank(h) ≤ 2` since `h_{ij} = Y_j - X_i`). -/
theorem four_cycle_det3_zero {m : ℕ} (C : CrossDivisibleCluster m)
    (i0 i1 i2 j0 j1 j2 : Fin m) :
    let h := fun i j => (C.gap i j : ℤ)
    h i0 j0 * (h i1 j1 * h i2 j2 - h i1 j2 * h i2 j1) -
    h i0 j1 * (h i1 j0 * h i2 j2 - h i1 j2 * h i2 j0) +
    h i0 j2 * (h i1 j0 * h i2 j1 - h i1 j1 * h i2 j0) = 0 := by
  intro h
  have hcast : ∀ i j, h i j = (C.Y j : ℤ) - (C.X i : ℤ) := fun i j => by
    dsimp [h, CrossDivisibleCluster.gap]
    exact_mod_cast Nat.cast_sub (le_of_lt (C.sep i j))
  simp only [hcast]
  ring

/-! ## 2. Adjacent & Subsequence GCD Telescoping and Exact AM-GM Bounds -/

/-- Elementary AM-GM in exact natural-number power form:
    `k^k * ∏_{t<k} f t ≤ (∑_{t<k} f t)^k` for all `k ≥ 1`. -/
theorem fin_amgm_pow {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℕ) :
    k ^ k * ∏ t : Fin k, f t ≤ (∑ t : Fin k, f t) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hk_nat_ne : k ≠ 0 := by omega
  let w : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  have hw_nn : ∀ t ∈ (Finset.univ : Finset (Fin k)), 0 ≤ w t :=
    fun _ _ => inv_nonneg.mpr (le_of_lt hk_pos)
  have hw_sum : ∑ t ∈ (Finset.univ : Finset (Fin k)), w t = 1 := by
    simp [w, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk_ne]
  have hf_nn : ∀ t ∈ (Finset.univ : Finset (Fin k)), 0 ≤ (f t : ℝ) :=
    fun _ _ => Nat.cast_nonneg _
  have hamgm : (∏ t : Fin k, (f t : ℝ) ^ (w t)) ≤ ∑ t : Fin k, w t * (f t : ℝ) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun t => (f t : ℝ)) hw_nn hw_sum hf_nn
  have hprod_nn : 0 ≤ ∏ t : Fin k, (f t : ℝ) ^ (w t) :=
    Finset.prod_nonneg fun t _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow : (∏ t : Fin k, (f t : ℝ) ^ (w t)) ^ k ≤ (∑ t : Fin k, w t * (f t : ℝ)) ^ k :=
    pow_le_pow_left₀ hprod_nn hamgm k
  have hlhs : (∏ t : Fin k, (f t : ℝ) ^ (w t)) ^ k = ∏ t : Fin k, (f t : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    simp [w, inv_mul_cancel₀ hk_ne]
  have hrhs : (∑ t : Fin k, w t * (f t : ℝ)) ^ k =
      ((k : ℝ) ^ k)⁻¹ * (∑ t : Fin k, (f t : ℝ)) ^ k := by
    rw [← Finset.mul_sum, mul_pow, inv_pow]
  rw [hlhs, hrhs] at hpow
  have hkk_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
  have hmul : (k : ℝ) ^ k * ∏ t : Fin k, (f t : ℝ) ≤ (∑ t : Fin k, (f t : ℝ)) ^ k := by
    calc
      (k : ℝ) ^ k * ∏ t : Fin k, (f t : ℝ)
          ≤ (k : ℝ) ^ k * (((k : ℝ) ^ k)⁻¹ * (∑ t : Fin k, (f t : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left hpow (le_of_lt hkk_pos)
      _ = (∑ t : Fin k, (f t : ℝ)) ^ k := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hkk_pos), one_mul]
  exact_mod_cast hmul

/-- Telescoping sum of adjacent differences of any monotone function `f : Fin (k + 1) → ℕ`. -/
lemma sum_adj_diff_telescope {k : ℕ} (f : Fin (k + 1) → ℕ) (hf : Monotone f) :
    ∑ t : Fin k, (f t.succ - f t.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hrec := ih (fun t => f t.castSucc) (fun a b hab => hf hab)
    have hle1 : f 0 ≤ f (Fin.last k).castSucc := hf (Fin.zero_le _)
    have hle2 : f (Fin.last k).castSucc ≤ f (Fin.last (k + 1)) :=
      hf (show (Fin.last k).castSucc ≤ Fin.last (k + 1) by exact Nat.le_succ k)
    have hlast_eq : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    have hrec' : ∑ t : Fin k, (f t.castSucc.succ - f t.castSucc.castSucc) =
        f (Fin.last k).castSucc - f 0 := by
      have heq_sum : ∑ t : Fin k, (f t.castSucc.succ - f t.castSucc.castSucc) =
          ∑ t : Fin k, (f t.succ.castSucc - f t.castSucc.castSucc) :=
        Finset.sum_congr rfl fun t _ => by
          have : t.castSucc.succ = t.succ.castSucc := by ext; simp
          rw [this]
      rw [heq_sum]
      exact hrec
    rw [hrec', hlast_eq]
    omega

/-- Any strictly increasing subsequence `idx : Fin (k + 1) → Fin m` (`k ≥ 1`) satisfies the
    exact AM-GM GCD product bound:
    `k^k * ∏_{t<k} gcd(X_{idx t}, X_{idx (t+1)}) ≤ (X_{idx k} - X_{idx 0})^k`. -/
theorem amgm_subseq_gcd_X_le {m k : ℕ} (hk : 1 ≤ k) (C : CrossDivisibleCluster m)
    (idx : Fin (k + 1) → Fin m) (hidx : StrictMono idx) :
    k ^ k * ∏ t : Fin k, Nat.gcd (C.X (idx t.castSucc)) (C.X (idx t.succ)) ≤
      (C.X (idx (Fin.last k)) - C.X (idx 0)) ^ k := by
  let g : Fin k → ℕ := fun t => Nat.gcd (C.X (idx t.castSucc)) (C.X (idx t.succ))
  have hle : ∀ t : Fin k, g t ≤ C.X (idx t.succ) - C.X (idx t.castSucc) := fun t => by
    have hlt : idx t.castSucc < idx t.succ := hidx t.castSucc_lt_succ
    have hdvd : g t ∣ C.X (idx t.succ) - C.X (idx t.castSucc) :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt (C.X_strictMono hlt)) hdvd
  have hsum_le : ∑ t : Fin k, g t ≤ C.X (idx (Fin.last k)) - C.X (idx 0) := by
    calc
      ∑ t : Fin k, g t
          ≤ ∑ t : Fin k, (C.X (idx t.succ) - C.X (idx t.castSucc)) :=
            Finset.sum_le_sum fun t _ => hle t
      _ = C.X (idx (Fin.last k)) - C.X (idx 0) :=
            sum_adj_diff_telescope (fun t => C.X (idx t)) (C.X_strictMono.comp hidx).monotone
  calc
    k ^ k * ∏ t : Fin k, g t ≤ (∑ t : Fin k, g t) ^ k := fin_amgm_pow hk g
    _ ≤ (C.X (idx (Fin.last k)) - C.X (idx 0)) ^ k := Nat.pow_le_pow_left hsum_le k

/-- Strict gap corollary for any strictly increasing row subsequence (`k ≥ 1`):
    `k^k * ∏_{t<k} gcd(X_{idx t}, X_{idx (t+1)}) < (h_{idx 0, 0})^k`. -/
theorem amgm_subseq_gcd_X_lt_gap {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    (C : CrossDivisibleCluster m) (idx : Fin (k + 1) → Fin m) (hidx : StrictMono idx) :
    k ^ k * ∏ t : Fin k, Nat.gcd (C.X (idx t.castSucc)) (C.X (idx t.succ)) <
      (C.gap (idx 0) ⟨0, hm⟩) ^ k := by
  have hspan_lt : C.X (idx (Fin.last k)) - C.X (idx 0) < C.gap (idx 0) ⟨0, hm⟩ := by
    dsimp [CrossDivisibleCluster.gap]
    have hsep : C.X (idx (Fin.last k)) < C.Y ⟨0, hm⟩ := C.sep _ _
    have hle : C.X (idx 0) ≤ C.X (idx (Fin.last k)) :=
      C.X_strictMono.monotone (hidx.monotone (Fin.zero_le _))
    omega
  exact lt_of_le_of_lt (amgm_subseq_gcd_X_le hk C idx hidx)
    (Nat.pow_lt_pow_left hspan_lt (by omega))

/-- Column dual subsequence AM-GM GCD product bound (`k ≥ 1`):
    `k^k * ∏_{t<k} gcd(Y_{idx t}, Y_{idx (t+1)}) ≤ (Y_{idx k} - Y_{idx 0})^k`. -/
theorem amgm_subseq_gcd_Y_le {m k : ℕ} (hk : 1 ≤ k) (C : CrossDivisibleCluster m)
    (idx : Fin (k + 1) → Fin m) (hidx : StrictMono idx) :
    k ^ k * ∏ t : Fin k, Nat.gcd (C.Y (idx t.castSucc)) (C.Y (idx t.succ)) ≤
      (C.Y (idx (Fin.last k)) - C.Y (idx 0)) ^ k := by
  let g : Fin k → ℕ := fun t => Nat.gcd (C.Y (idx t.castSucc)) (C.Y (idx t.succ))
  have hle : ∀ t : Fin k, g t ≤ C.Y (idx t.succ) - C.Y (idx t.castSucc) := fun t => by
    have hlt : idx t.castSucc < idx t.succ := hidx t.castSucc_lt_succ
    have hdvd : g t ∣ C.Y (idx t.succ) - C.Y (idx t.castSucc) :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt (C.Y_strictMono hlt)) hdvd
  have hsum_le : ∑ t : Fin k, g t ≤ C.Y (idx (Fin.last k)) - C.Y (idx 0) := by
    calc
      ∑ t : Fin k, g t
          ≤ ∑ t : Fin k, (C.Y (idx t.succ) - C.Y (idx t.castSucc)) :=
            Finset.sum_le_sum fun t _ => hle t
      _ = C.Y (idx (Fin.last k)) - C.Y (idx 0) :=
            sum_adj_diff_telescope (fun t => C.Y (idx t)) (C.Y_strictMono.comp hidx).monotone
  calc
    k ^ k * ∏ t : Fin k, g t ≤ (∑ t : Fin k, g t) ^ k := fin_amgm_pow hk g
    _ ≤ (C.Y (idx (Fin.last k)) - C.Y (idx 0)) ^ k := Nat.pow_le_pow_left hsum_le k

/-- Strict gap corollary for any strictly increasing column subsequence (`k ≥ 1`):
    `k^k * ∏_{t<k} gcd(Y_{idx t}, Y_{idx (t+1)}) < (h_{m-1, idx k})^k`. -/
theorem amgm_subseq_gcd_Y_lt_gap {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    (C : CrossDivisibleCluster m) (idx : Fin (k + 1) → Fin m) (hidx : StrictMono idx) :
    k ^ k * ∏ t : Fin k, Nat.gcd (C.Y (idx t.castSucc)) (C.Y (idx t.succ)) <
      (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ (idx (Fin.last k))) ^ k := by
  have hspan_lt : C.Y (idx (Fin.last k)) - C.Y (idx 0) <
      C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ (idx (Fin.last k)) := by
    dsimp [CrossDivisibleCluster.gap]
    have hsep : C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ < C.Y (idx 0) := C.sep _ _
    have hle : C.Y (idx 0) ≤ C.Y (idx (Fin.last k)) :=
      C.Y_strictMono.monotone (hidx.monotone (Fin.zero_le _))
    omega
  exact lt_of_le_of_lt (amgm_subseq_gcd_Y_le hk C idx hidx)
    (Nat.pow_lt_pow_left hspan_lt (by omega))

/-- Adjacent row GCD sum bound: `∑_{t<m-1} gcd(X_t, X_{t+1}) ≤ X_{m-1} - X_0 < h_{0,0}`. -/
theorem sum_adj_gcd_X_lt_gap00 {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    ∑ t : Fin (m - 1), Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩) <
      C.gap ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  let idx : Fin (m - 1 + 1) → Fin m := fun t => ⟨t.val, by omega⟩
  have hidx : StrictMono idx := fun a b hab => hab
  have hsum_le : ∑ t : Fin (m - 1), Nat.gcd (C.X (idx t.castSucc)) (C.X (idx t.succ)) ≤
      C.X (idx (Fin.last (m - 1))) - C.X (idx 0) := by
    calc
      ∑ t : Fin (m - 1), Nat.gcd (C.X (idx t.castSucc)) (C.X (idx t.succ))
          ≤ ∑ t : Fin (m - 1), (C.X (idx t.succ) - C.X (idx t.castSucc)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hlt : idx t.castSucc < idx t.succ := hidx t.castSucc_lt_succ
            exact Nat.le_of_dvd (Nat.sub_pos_of_lt (C.X_strictMono hlt))
              (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      _ = C.X (idx (Fin.last (m - 1))) - C.X (idx 0) :=
            sum_adj_diff_telescope (fun t => C.X (idx t)) (C.X_strictMono.comp hidx).monotone
  have hlast : idx (Fin.last (m - 1)) = ⟨m - 1, by omega⟩ := Fin.ext rfl
  have hzero : idx 0 = ⟨0, by omega⟩ := Fin.ext rfl
  rw [hlast, hzero] at hsum_le
  exact lt_of_le_of_lt hsum_le (Xspan_lt_gap00 (by omega) C)

/-- Adjacent column GCD sum bound: `∑_{t<m-1} gcd(Y_t, Y_{t+1}) ≤ Y_{m-1} - Y_0 < h_{m-1,m-1}`. -/
theorem sum_adj_gcd_Y_lt_gapmm {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    ∑ t : Fin (m - 1), Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩) <
      C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ := by
  let idx : Fin (m - 1 + 1) → Fin m := fun t => ⟨t.val, by omega⟩
  have hidx : StrictMono idx := fun a b hab => hab
  have hsum_le : ∑ t : Fin (m - 1), Nat.gcd (C.Y (idx t.castSucc)) (C.Y (idx t.succ)) ≤
      C.Y (idx (Fin.last (m - 1))) - C.Y (idx 0) := by
    calc
      ∑ t : Fin (m - 1), Nat.gcd (C.Y (idx t.castSucc)) (C.Y (idx t.succ))
          ≤ ∑ t : Fin (m - 1), (C.Y (idx t.succ) - C.Y (idx t.castSucc)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hlt : idx t.castSucc < idx t.succ := hidx t.castSucc_lt_succ
            exact Nat.le_of_dvd (Nat.sub_pos_of_lt (C.Y_strictMono hlt))
              (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      _ = C.Y (idx (Fin.last (m - 1))) - C.Y (idx 0) :=
            sum_adj_diff_telescope (fun t => C.Y (idx t)) (C.Y_strictMono.comp hidx).monotone
  have hlast : idx (Fin.last (m - 1)) = ⟨m - 1, by omega⟩ := Fin.ext rfl
  have hzero : idx 0 = ⟨0, by omega⟩ := Fin.ext rfl
  rw [hlast, hzero] at hsum_le
  exact lt_of_le_of_lt hsum_le (Yspan_lt_gapmm (by omega) C)

/-- Adjacent row GCD AM-GM bound (exact integer power form):
    `(m-1)^(m-1) * ∏_{t<m-1} gcd(X_t, X_{t+1}) ≤ (X_{m-1} - X_0)^(m-1)`. -/
theorem amgm_adj_gcd_X_le_Xspan {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    (m - 1) ^ (m - 1) *
      ∏ t : Fin (m - 1), Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩) ≤
      (C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩) ^ (m - 1) := by
  let idx : Fin (m - 1 + 1) → Fin m := fun t => ⟨t.val, by omega⟩
  have hidx : StrictMono idx := fun a b hab => hab
  have h := amgm_subseq_gcd_X_le (by omega) C idx hidx
  have hlast : idx (Fin.last (m - 1)) = ⟨m - 1, by omega⟩ := Fin.ext rfl
  have hzero : idx 0 = ⟨0, by omega⟩ := Fin.ext rfl
  simpa [idx, hlast, hzero] using h

/-- Strict adjacent row GCD AM-GM bound:
    `(m-1)^(m-1) * ∏_{t<m-1} gcd(X_t, X_{t+1}) < (h_{0,0})^(m-1)`. -/
theorem amgm_adj_gcd_X_lt_gap00 {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    (m - 1) ^ (m - 1) *
      ∏ t : Fin (m - 1), Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩) <
      (C.gap ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (m - 1) :=
  lt_of_le_of_lt (amgm_adj_gcd_X_le_Xspan hm C)
    (Nat.pow_lt_pow_left (Xspan_lt_gap00 (by omega) C) (by omega))

/-- Plain adjacent row GCD product bound:
    `∏_{t<m-1} gcd(X_t, X_{t+1}) ≤ (X_{m-1} - X_0)^(m-1)`. -/
theorem prod_adj_gcd_X_le_Xspan_pow {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    ∏ t : Fin (m - 1), Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩) ≤
      (C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩) ^ (m - 1) := by
  have hpow : 1 ≤ (m - 1) ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  calc
    ∏ t : Fin (m - 1), Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩)
        = 1 * ∏ t : Fin (m - 1), Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩) :=
          (one_mul _).symm
    _ ≤ (m - 1) ^ (m - 1) *
          ∏ t : Fin (m - 1), Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩) :=
          Nat.mul_le_mul_right _ hpow
    _ ≤ (C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩) ^ (m - 1) :=
          amgm_adj_gcd_X_le_Xspan hm C

/-- Adjacent column GCD AM-GM bound (exact integer power form):
    `(m-1)^(m-1) * ∏_{t<m-1} gcd(Y_t, Y_{t+1}) ≤ (Y_{m-1} - Y_0)^(m-1)`. -/
theorem amgm_adj_gcd_Y_le_Yspan {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    (m - 1) ^ (m - 1) *
      ∏ t : Fin (m - 1), Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩) ≤
      (C.Y ⟨m - 1, by omega⟩ - C.Y ⟨0, by omega⟩) ^ (m - 1) := by
  let idx : Fin (m - 1 + 1) → Fin m := fun t => ⟨t.val, by omega⟩
  have hidx : StrictMono idx := fun a b hab => hab
  have h := amgm_subseq_gcd_Y_le (by omega) C idx hidx
  have hlast : idx (Fin.last (m - 1)) = ⟨m - 1, by omega⟩ := Fin.ext rfl
  have hzero : idx 0 = ⟨0, by omega⟩ := Fin.ext rfl
  simpa [idx, hlast, hzero] using h

/-- Strict adjacent column GCD AM-GM bound:
    `(m-1)^(m-1) * ∏_{t<m-1} gcd(Y_t, Y_{t+1}) < (h_{m-1,m-1})^(m-1)`. -/
theorem amgm_adj_gcd_Y_lt_gapmm {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    (m - 1) ^ (m - 1) *
      ∏ t : Fin (m - 1), Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩) <
      (C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ (m - 1) :=
  lt_of_le_of_lt (amgm_adj_gcd_Y_le_Yspan hm C)
    (Nat.pow_lt_pow_left (Yspan_lt_gapmm (by omega) C) (by omega))

/-- Suffix AM-GM row bound for any start index `s` with `s + 1 < m`:
    `k^k * ∏_{t<k} gcd(X_{s+t}, X_{s+t+1}) < (h_{s,0})^k` where `k = m - 1 - s`. -/
theorem amgm_suffix_gcd_X_lt_gap {m s : ℕ} (hs : s + 1 < m) (C : CrossDivisibleCluster m) :
    let k := m - 1 - s
    k ^ k * ∏ t : Fin k, Nat.gcd (C.X ⟨s + t.val, by omega⟩) (C.X ⟨s + t.val + 1, by omega⟩) <
      (C.gap ⟨s, by omega⟩ ⟨0, by omega⟩) ^ k := by
  intro k
  let idx : Fin (k + 1) → Fin m := fun t => ⟨s + t.val, by omega⟩
  have hidx : StrictMono idx := fun a b hab => by
    show s + a.val < s + b.val
    exact Nat.add_lt_add_left hab s
  have h := amgm_subseq_gcd_X_lt_gap (by omega) (by omega) C idx hidx
  have h0 : idx 0 = ⟨s, by omega⟩ := Fin.ext (by show s + 0 = s; omega)
  rw [h0] at h
  simpa [idx, Nat.add_assoc] using h

/-- Suffix AM-GM column bound for any start index `s` with `s + 1 < m`:
    `k^k * ∏_{t<k} gcd(Y_{s+t}, Y_{s+t+1}) < (h_{m-1,m-1})^k` where `k = m - 1 - s`. -/
theorem amgm_suffix_gcd_Y_lt_gap {m s : ℕ} (hs : s + 1 < m) (C : CrossDivisibleCluster m) :
    let k := m - 1 - s
    k ^ k * ∏ t : Fin k, Nat.gcd (C.Y ⟨s + t.val, by omega⟩) (C.Y ⟨s + t.val + 1, by omega⟩) <
      (C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ k := by
  intro k
  let idx : Fin (k + 1) → Fin m := fun t => ⟨s + t.val, by omega⟩
  have hidx : StrictMono idx := fun a b hab => by
    show s + a.val < s + b.val
    exact Nat.add_lt_add_left hab s
  have h := amgm_subseq_gcd_Y_lt_gap (by omega) (by omega) C idx hidx
  have hl : idx (Fin.last k) = ⟨m - 1, by omega⟩ := Fin.ext (by show s + k = m - 1; omega)
  rw [hl] at h
  simpa [idx, Nat.add_assoc] using h

/-- Logarithmic form of the adjacent row GCD AM-GM inequality:
    `∑_{t<m-1} ln gcd(X_t, X_{t+1}) < (m - 1) * (ln h_{0,0} - ln (m - 1))`. -/
theorem amgm_adj_gcd_X_log_lt {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    (∑ t : Fin (m - 1),
      Real.log (Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩) : ℝ)) <
      ((m - 1 : ℕ) : ℝ) *
        (Real.log (C.gap ⟨0, by omega⟩ ⟨0, by omega⟩ : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) := by
  let g : Fin (m - 1) → ℕ := fun t => Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩)
  have hnat := amgm_adj_gcd_X_lt_gap00 hm C
  have hprod_pos : 0 < ∏ t : Fin (m - 1), g t :=
    Finset.prod_pos fun t _ => Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.X_pos _)))
  have hpow_pos : 0 < (m - 1) ^ (m - 1) := pow_pos (by omega) _
  have hreal_lt : (((m - 1) ^ (m - 1) * ∏ t : Fin (m - 1), g t : ℕ) : ℝ) <
      (((C.gap ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hlog_lt := Real.log_lt_log (by exact_mod_cast Nat.mul_pos hpow_pos hprod_pos) hreal_lt
  have hlhs : Real.log (((m - 1) ^ (m - 1) * ∏ t : Fin (m - 1), g t : ℕ) : ℝ) =
      ((m - 1 : ℕ) : ℝ) * Real.log ((m - 1 : ℕ) : ℝ) + ∑ t : Fin (m - 1), Real.log (g t : ℝ) := by
    push_cast
    rw [Real.log_mul (by exact_mod_cast ne_of_gt hpow_pos) (by exact_mod_cast ne_of_gt hprod_pos),
        Real.log_pow, Real.log_prod]
    intro t _
    have ht : 0 < g t := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.X_pos _)))
    exact_mod_cast ne_of_gt ht
  have hrhs : Real.log (((C.gap ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (m - 1) : ℕ) : ℝ) =
      ((m - 1 : ℕ) : ℝ) * Real.log (C.gap ⟨0, by omega⟩ ⟨0, by omega⟩ : ℝ) := by
    push_cast
    exact Real.log_pow _ _
  rw [hlhs, hrhs] at hlog_lt
  linarith

/-- Logarithmic form of the adjacent column GCD AM-GM inequality:
    `∑_{t<m-1} ln gcd(Y_t, Y_{t+1}) < (m - 1) * (ln h_{m-1,m-1} - ln (m - 1))`. -/
theorem amgm_adj_gcd_Y_log_lt {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    (∑ t : Fin (m - 1),
      Real.log (Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩) : ℝ)) <
      ((m - 1 : ℕ) : ℝ) *
        (Real.log (C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) := by
  let g : Fin (m - 1) → ℕ := fun t => Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩)
  have hYpos : ∀ j : Fin m, 0 < C.Y j := fun j => lt_trans (C.X_pos j) (C.sep j j)
  have hnat := amgm_adj_gcd_Y_lt_gapmm hm C
  have hprod_pos : 0 < ∏ t : Fin (m - 1), g t :=
    Finset.prod_pos fun t _ => Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (hYpos _)))
  have hpow_pos : 0 < (m - 1) ^ (m - 1) := pow_pos (by omega) _
  have hreal_lt : (((m - 1) ^ (m - 1) * ∏ t : Fin (m - 1), g t : ℕ) : ℝ) <
      (((C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hlog_lt := Real.log_lt_log (by exact_mod_cast Nat.mul_pos hpow_pos hprod_pos) hreal_lt
  have hlhs : Real.log (((m - 1) ^ (m - 1) * ∏ t : Fin (m - 1), g t : ℕ) : ℝ) =
      ((m - 1 : ℕ) : ℝ) * Real.log ((m - 1 : ℕ) : ℝ) + ∑ t : Fin (m - 1), Real.log (g t : ℝ) := by
    push_cast
    rw [Real.log_mul (by exact_mod_cast ne_of_gt hpow_pos) (by exact_mod_cast ne_of_gt hprod_pos),
        Real.log_pow, Real.log_prod]
    intro t _
    have ht : 0 < g t := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (hYpos _)))
    exact_mod_cast ne_of_gt ht
  have hrhs : Real.log (((C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ (m - 1) : ℕ) : ℝ) =
      ((m - 1 : ℕ) : ℝ) * Real.log (C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ : ℝ) := by
    push_cast
    exact Real.log_pow _ _
  rw [hlhs, hrhs] at hlog_lt
  linarith

/-! ## 3. Exact Quadratic `2H - G_X - G_Y` Identity Bounding `ln L_gap` and `ln Z` -/

/-- Exact integer quadratic identity underlying the `2H - G_X - G_Y` bound. -/
theorem quad_form_identity (m a b : ℤ) :
    2 * (m - 1) * a * b - m * (a * (a - 1) + b * (b - 1)) =
      m * (a + b) - 2 * a * b - m * (a - b) ^ 2 := by
  ring

/-- Budget bound: for `0 ≤ m` and `0 ≤ a, b`,
    `2(m-1)ab - m(a(a-1)+b(b-1)) ≤ m(a+b)`. -/
theorem quad_form_le_m_mul_add {m a b : ℤ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * (m - 1) * a * b - m * (a * (a - 1) + b * (b - 1)) ≤ m * (a + b) := by
  rw [quad_form_identity]
  nlinarith [sq_nonneg (a - b)]

/-- Sharp global maximum of the bipartite quadratic form: for all `1 ≤ m` and ALL `a, b : ℤ`,
    `2 * (2(m-1)ab - m(a(a-1)+b(b-1))) ≤ m^2` (with exact equality at `a = b = m/2`). -/
theorem quad_form_le_half_m_sq {m a b : ℤ} (hm : 1 ≤ m) :
    2 * (2 * (m - 1) * a * b - m * (a * (a - 1) + b * (b - 1))) ≤ m ^ 2 := by
  have hsq : 2 * (2 * (m - 1) * a * b - m * (a * (a - 1) + b * (b - 1))) =
      m ^ 2 - (a + b - m) ^ 2 - (2 * m - 1) * (a - b) ^ 2 := by
    ring
  rw [hsq]
  nlinarith [sq_nonneg (a + b - m), sq_nonneg (a - b)]

/-- Total log-sum of all `m^2` gaps. -/
noncomputable def gapLogSum {m : ℕ} (C : CrossDivisibleCluster m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, Real.log (C.gap i j : ℝ)

/-- Total log-sum of all strict-pair row GCDs `gcd(X_i, X_{i'})` (`i < i'`). -/
noncomputable def pairGcdXSum {m : ℕ} (C : CrossDivisibleCluster m) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
    Real.log (Nat.gcd (C.X p.1) (C.X p.2) : ℝ)

/-- Total log-sum of all strict-pair column GCDs `gcd(Y_j, Y_{j'})` (`j < j'`). -/
noncomputable def pairGcdYSum {m : ℕ} (C : CrossDivisibleCluster m) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
    Real.log (Nat.gcd (C.Y p.1) (C.Y p.2) : ℝ)

/-- The finite set of all prime-power pairs `(p, e)` with `p^e ∣ L_gap` (`e ≥ 1`). -/
noncomputable def lgapPP {m : ℕ} (C : CrossDivisibleCluster m) : Finset (ℕ × ℕ) :=
  C.L_gap.primeFactors.biUnion
    (fun p => (Finset.Icc 1 (C.L_gap.factorization p)).image (fun e => (p, e)))

lemma lgap_ne_zero {m : ℕ} (C : CrossDivisibleCluster m) : C.L_gap ≠ 0 := by
  dsimp [CrossDivisibleCluster.L_gap]
  have hne : ∀ s : Finset (Fin m × Fin m), s.lcm (fun p => C.gap p.1 p.2) ≠ 0 := by
    intro s
    refine Finset.induction_on s (by simp) fun a s _ ih => ?_
    rw [Finset.lcm_insert]
    exact Nat.lcm_ne_zero (Nat.ne_of_gt (C.gap_pos a.1 a.2)) ih
  exact hne Finset.univ

lemma lgapPP_spec {m : ℕ} (C : CrossDivisibleCluster m) :
    ∀ pe ∈ lgapPP C, Nat.Prime pe.1 ∧ 1 ≤ pe.2 := by
  intro pe hpe
  rcases Finset.mem_biUnion.mp hpe with ⟨p, hp, hmem⟩
  rcases Finset.mem_image.mp hmem with ⟨e, he, rfl⟩
  exact ⟨(Nat.mem_primeFactors.mp hp).1, (Finset.mem_Icc.mp he).1⟩

lemma sum_lgapPP_log_eq_log_Lgap {m : ℕ} (C : CrossDivisibleCluster m) :
    ∑ pe ∈ lgapPP C, Real.log (pe.1 : ℝ) = Real.log (C.L_gap : ℝ) := by
  have hL_ne : C.L_gap ≠ 0 := lgap_ne_zero C
  have hdisj : (C.L_gap.primeFactors : Set ℕ).PairwiseDisjoint
      (fun p => (Finset.Icc 1 (C.L_gap.factorization p)).image (fun e => (p, e))) := by
    intro p1 _ p2 _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h2⟩
    exact hne (congrArg Prod.fst h2).symm
  unfold lgapPP
  rw [Finset.sum_biUnion hdisj]
  have hlog : Real.log (C.L_gap : ℝ) =
      ∑ p ∈ C.L_gap.primeFactors, (C.L_gap.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hprod : (C.L_gap : ℝ) = ∏ p ∈ C.L_gap.primeFactors, ((p : ℝ) ^ (C.L_gap.factorization p)) := by
      exact_mod_cast (Nat.prod_factorization_pow_eq_self hL_ne).symm
    conv_lhs => rw [hprod]
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (C.L_gap.factorization p)
    · intro p hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)
  rw [hlog]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]

lemma sum_lgapPP_dvd_eq_log {m n : ℕ} (C : CrossDivisibleCluster m)
    (hn : 0 < n) (hdvd : n ∣ C.L_gap) :
    (∑ pe ∈ lgapPP C, if pe.1 ^ pe.2 ∣ n then Real.log (pe.1 : ℝ) else 0) = Real.log (n : ℝ) := by
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
  have hL_ne : C.L_gap ≠ 0 := lgap_ne_zero C
  have hdisj : (C.L_gap.primeFactors : Set ℕ).PairwiseDisjoint
      (fun p => (Finset.Icc 1 (C.L_gap.factorization p)).image (fun e => (p, e))) := by
    intro p1 _ p2 _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h2⟩
    exact hne (congrArg Prod.fst h2).symm
  unfold lgapPP
  rw [Finset.sum_biUnion hdisj]
  have hinner : ∀ p ∈ C.L_gap.primeFactors,
      (∑ pe ∈ (Finset.Icc 1 (C.L_gap.factorization p)).image (fun e => (p, e)),
        if pe.1 ^ pe.2 ∣ n then Real.log (pe.1 : ℝ) else 0) =
      (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hfle : n.factorization p ≤ C.L_gap.factorization p :=
      Nat.factorization_le_iff_dvd hn_ne hL_ne |>.mpr hdvd p
    rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
    have hfilt : (Finset.Icc 1 (C.L_gap.factorization p)).filter (fun e => p ^ e ∣ n) =
        Finset.Icc 1 (n.factorization p) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨he1, _⟩, hd⟩
        exact ⟨he1, (hpr.pow_dvd_iff_le_factorization hn_ne).mp hd⟩
      · rintro ⟨he1, hele⟩
        exact ⟨⟨he1, le_trans hele hfle⟩, (hpr.pow_dvd_iff_le_factorization hn_ne).mpr hele⟩
    rw [← Finset.sum_filter, hfilt]
    simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner]
  have hsub : n.primeFactors ⊆ C.L_gap.primeFactors := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hpd, _⟩
    exact Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans hpd hdvd, hL_ne⟩
  have hsum_eq : ∑ p ∈ C.L_gap.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    symm
    refine Finset.sum_subset hsub fun p _ hnot => ?_
    have hzero : n.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hmem
      exact hnot hmem
    simp [hzero]
  rw [hsum_eq]
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self hn_ne).symm
  conv_rhs => rw [hprod]
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => (Real.log_pow (p : ℝ) (n.factorization p)).symm
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)

lemma two_mul_card_strict_pairs {m : ℕ} (S : Finset (Fin m)) :
    2 * ((S ×ˢ S).filter (fun p => p.1 < p.2)).card = S.card * (S.card - 1) := by
  let ltSet := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let gtSet := (S ×ˢ S).filter (fun p => p.2 < p.1)
  let eqSet := (S ×ˢ S).filter (fun p => p.1 = p.2)
  have hgt_card : gtSet.card = ltSet.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p1 _ p2 _ h
      exact Prod.swap_injective h
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩,
             Prod.swap_swap p⟩
  have heq_card : eqSet.card = S.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p1 hp1 p2 hp2 h1
      have e1 : p1.1 = p1.2 := (Finset.mem_filter.mp hp1).2
      have e2 : p2.1 = p2.2 := (Finset.mem_filter.mp hp2).2
      exact Prod.ext h1 (e1.symm.trans (h1.trans e2))
    · intro x hx
      exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
  have hunion : S ×ˢ S = ltSet ∪ (gtSet ∪ eqSet) := by
    ext p
    simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inr ⟨hp, h⟩)
      · exact Or.inr (Or.inl ⟨hp, h⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint ltSet (gtSet ∪ eqSet) := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hg | he
    · exact lt_asymm hlt (Finset.mem_filter.mp hg).2
    · exact ne_of_lt hlt (Finset.mem_filter.mp he).2
  have hd2 : Disjoint gtSet eqSet := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    exact ne_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have htot : S.card * S.card = ltSet.card + gtSet.card + eqSet.card := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_product, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2, ← add_assoc] at hc
    exact hc
  rw [hgt_card, heq_card] at htot
  change 2 * ltSet.card = S.card * (S.card - 1)
  cases hc : S.card with
  | zero => rw [hc] at htot; omega
  | succ k =>
    rw [hc] at htot
    have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

lemma gapLogSum_eq_sum_lgapPP {m : ℕ} (C : CrossDivisibleCluster m) :
    gapLogSum C =
      ∑ pe ∈ lgapPP C,
        ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
        ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ) := by
  have hgap_dvd_L : ∀ i j : Fin m, C.gap i j ∣ C.L_gap := fun i j => by
    dsimp [CrossDivisibleCluster.L_gap]
    exact Finset.dvd_lcm (Finset.mem_univ (i, j))
  calc
    gapLogSum C
        = ∑ i : Fin m, ∑ j : Fin m,
            ∑ pe ∈ lgapPP C, (if pe.1 ^ pe.2 ∣ C.gap i j then Real.log (pe.1 : ℝ) else 0) := by
          unfold gapLogSum
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          exact (sum_lgapPP_dvd_eq_log C (C.gap_pos i j) (hgap_dvd_L i j)).symm
    _ = ∑ pe ∈ lgapPP C, ∑ i : Fin m, ∑ j : Fin m,
            (if pe.1 ^ pe.2 ∣ C.gap i j then Real.log (pe.1 : ℝ) else 0) := by
          calc
            ∑ i : Fin m, ∑ j : Fin m,
                ∑ pe ∈ lgapPP C, (if pe.1 ^ pe.2 ∣ C.gap i j then Real.log (pe.1 : ℝ) else 0)
                = ∑ i : Fin m, ∑ pe ∈ lgapPP C, ∑ j : Fin m,
                    (if pe.1 ^ pe.2 ∣ C.gap i j then Real.log (pe.1 : ℝ) else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ pe ∈ lgapPP C, ∑ i : Fin m, ∑ j : Fin m,
                    (if pe.1 ^ pe.2 ∣ C.gap i j then Real.log (pe.1 : ℝ) else 0) :=
                  Finset.sum_comm
    _ = ∑ pe ∈ lgapPP C,
          ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ) := by
          refine Finset.sum_congr rfl fun pe _ => ?_
          have hpair : ∑ i : Fin m, ∑ j : Fin m,
              (if pe.1 ^ pe.2 ∣ C.gap i j then Real.log (pe.1 : ℝ) else 0) =
              ∑ p : Fin m × Fin m,
                (if pe.1 ^ pe.2 ∣ C.gap p.1 p.2 then Real.log (pe.1 : ℝ) else 0) :=
            (Fintype.sum_prod_type
              (fun p : Fin m × Fin m =>
                if pe.1 ^ pe.2 ∣ C.gap p.1 p.2 then Real.log (pe.1 : ℝ) else 0)).symm
          rw [hpair, ← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun p : Fin m × Fin m => pe.1 ^ pe.2 ∣ C.gap p.1 p.2) =
              gapDivSet C (pe.1 ^ pe.2) := rfl
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_gapDivSet]
          push_cast
          ring

lemma sum_lgapPP_row_pairs_le {m : ℕ} (C : CrossDivisibleCluster m) :
    (∑ pe ∈ lgapPP C,
      ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
      (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) * Real.log (pe.1 : ℝ)) ≤
      2 * pairGcdXSum C := by
  let P := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  have hQ := lgapPP_spec C
  have hswap : (∑ pe ∈ lgapPP C,
      (2 * ((P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.X p.1) (C.X p.2))).card : ℝ)) *
        Real.log (pe.1 : ℝ)) ≤ 2 * pairGcdXSum C := by
    have hrhs : 2 * pairGcdXSum C =
        ∑ p ∈ P, 2 * Real.log (Nat.gcd (C.X p.1) (C.X p.2) : ℝ) := by
      unfold pairGcdXSum
      rw [Finset.mul_sum]
    rw [hrhs]
    have hlhs : (∑ pe ∈ lgapPP C,
        (2 * ((P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.X p.1) (C.X p.2))).card : ℝ)) *
          Real.log (pe.1 : ℝ)) =
        ∑ p ∈ P, 2 * (∑ pe ∈ lgapPP C,
          if pe.1 ^ pe.2 ∣ Nat.gcd (C.X p.1) (C.X p.2) then Real.log (pe.1 : ℝ) else 0) := by
      calc
        ∑ pe ∈ lgapPP C,
            (2 * ((P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.X p.1) (C.X p.2))).card : ℝ)) *
              Real.log (pe.1 : ℝ)
            = ∑ pe ∈ lgapPP C, ∑ p ∈ P,
                (if pe.1 ^ pe.2 ∣ Nat.gcd (C.X p.1) (C.X p.2) then 2 * Real.log (pe.1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun pe _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              ring
        _ = ∑ p ∈ P, ∑ pe ∈ lgapPP C,
                (if pe.1 ^ pe.2 ∣ Nat.gcd (C.X p.1) (C.X p.2) then 2 * Real.log (pe.1 : ℝ) else 0) :=
              Finset.sum_comm
        _ = ∑ p ∈ P, 2 * (∑ pe ∈ lgapPP C,
                if pe.1 ^ pe.2 ∣ Nat.gcd (C.X p.1) (C.X p.2) then Real.log (pe.1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun pe _ => by split_ifs <;> ring
    rw [hlhs]
    refine Finset.sum_le_sum fun p _ => ?_
    have hgpos : 0 < Nat.gcd (C.X p.1) (C.X p.2) :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.X_pos p.1)))
    exact mul_le_mul_of_nonneg_left (sum_log_prime_pow_dvd_le hgpos (lgapPP C) hQ) (by norm_num)
  have heq_card : ∀ pe ∈ lgapPP C,
      ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
        (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) =
      2 * ((P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.X p.1) (C.X p.2))).card : ℝ) := by
    intro pe _
    have hset : P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.X p.1) (C.X p.2)) =
        (rowDivSet C (pe.1 ^ pe.2) ×ˢ rowDivSet C (pe.1 ^ pe.2)).filter (fun p => p.1 < p.2) := by
      ext p
      simp only [P, rowDivSet, Finset.mem_filter, Finset.mem_univ, true_and,
                 Finset.mem_product, Nat.dvd_gcd_iff]
      tauto
    rw [hset]
    have hnat := (two_mul_card_strict_pairs (rowDivSet C (pe.1 ^ pe.2))).symm
    have hcast : (((rowDivSet C (pe.1 ^ pe.2)).card *
        ((rowDivSet C (pe.1 ^ pe.2)).card - 1) : ℕ) : ℝ) =
        ((2 * (((rowDivSet C (pe.1 ^ pe.2) ×ˢ rowDivSet C (pe.1 ^ pe.2)).filter
          (fun p => p.1 < p.2)).card) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    cases hc : (rowDivSet C (pe.1 ^ pe.2)).card with
    | zero =>
      rw [hc] at hcast
      simpa using hcast
    | succ k =>
      rw [hc] at hcast
      push_cast at hcast
      simpa using hcast
  have hlhs_eq : (∑ pe ∈ lgapPP C,
      ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
      (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) * Real.log (pe.1 : ℝ)) =
      ∑ pe ∈ lgapPP C,
        (2 * ((P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.X p.1) (C.X p.2))).card : ℝ)) *
          Real.log (pe.1 : ℝ) := by
    refine Finset.sum_congr rfl fun pe hpe => by rw [heq_card pe hpe]
  rw [hlhs_eq]
  exact hswap

lemma sum_lgapPP_col_pairs_le {m : ℕ} (C : CrossDivisibleCluster m) :
    (∑ pe ∈ lgapPP C,
      ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
      (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) * Real.log (pe.1 : ℝ)) ≤
      2 * pairGcdYSum C := by
  let P := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  have hQ := lgapPP_spec C
  have hYpos : ∀ j : Fin m, 0 < C.Y j := fun j => lt_trans (C.X_pos j) (C.sep j j)
  have hswap : (∑ pe ∈ lgapPP C,
      (2 * ((P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.Y p.1) (C.Y p.2))).card : ℝ)) *
        Real.log (pe.1 : ℝ)) ≤ 2 * pairGcdYSum C := by
    have hrhs : 2 * pairGcdYSum C =
        ∑ p ∈ P, 2 * Real.log (Nat.gcd (C.Y p.1) (C.Y p.2) : ℝ) := by
      unfold pairGcdYSum
      rw [Finset.mul_sum]
    rw [hrhs]
    have hlhs : (∑ pe ∈ lgapPP C,
        (2 * ((P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.Y p.1) (C.Y p.2))).card : ℝ)) *
          Real.log (pe.1 : ℝ)) =
        ∑ p ∈ P, 2 * (∑ pe ∈ lgapPP C,
          if pe.1 ^ pe.2 ∣ Nat.gcd (C.Y p.1) (C.Y p.2) then Real.log (pe.1 : ℝ) else 0) := by
      calc
        ∑ pe ∈ lgapPP C,
            (2 * ((P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.Y p.1) (C.Y p.2))).card : ℝ)) *
              Real.log (pe.1 : ℝ)
            = ∑ pe ∈ lgapPP C, ∑ p ∈ P,
                (if pe.1 ^ pe.2 ∣ Nat.gcd (C.Y p.1) (C.Y p.2) then 2 * Real.log (pe.1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun pe _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              ring
        _ = ∑ p ∈ P, ∑ pe ∈ lgapPP C,
                (if pe.1 ^ pe.2 ∣ Nat.gcd (C.Y p.1) (C.Y p.2) then 2 * Real.log (pe.1 : ℝ) else 0) :=
              Finset.sum_comm
        _ = ∑ p ∈ P, 2 * (∑ pe ∈ lgapPP C,
                if pe.1 ^ pe.2 ∣ Nat.gcd (C.Y p.1) (C.Y p.2) then Real.log (pe.1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun pe _ => by split_ifs <;> ring
    rw [hlhs]
    refine Finset.sum_le_sum fun p _ => ?_
    have hgpos : 0 < Nat.gcd (C.Y p.1) (C.Y p.2) :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (hYpos p.1)))
    exact mul_le_mul_of_nonneg_left (sum_log_prime_pow_dvd_le hgpos (lgapPP C) hQ) (by norm_num)
  have heq_card : ∀ pe ∈ lgapPP C,
      ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
        (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) =
      2 * ((P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.Y p.1) (C.Y p.2))).card : ℝ) := by
    intro pe _
    have hset : P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.Y p.1) (C.Y p.2)) =
        (colDivSet C (pe.1 ^ pe.2) ×ˢ colDivSet C (pe.1 ^ pe.2)).filter (fun p => p.1 < p.2) := by
      ext p
      simp only [P, colDivSet, Finset.mem_filter, Finset.mem_univ, true_and,
                 Finset.mem_product, Nat.dvd_gcd_iff]
      tauto
    rw [hset]
    have hnat := (two_mul_card_strict_pairs (colDivSet C (pe.1 ^ pe.2))).symm
    have hcast : (((colDivSet C (pe.1 ^ pe.2)).card *
        ((colDivSet C (pe.1 ^ pe.2)).card - 1) : ℕ) : ℝ) =
        ((2 * (((colDivSet C (pe.1 ^ pe.2) ×ˢ colDivSet C (pe.1 ^ pe.2)).filter
          (fun p => p.1 < p.2)).card) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    cases hc : (colDivSet C (pe.1 ^ pe.2)).card with
    | zero =>
      rw [hc] at hcast
      simpa using hcast
    | succ k =>
      rw [hc] at hcast
      push_cast at hcast
      simpa using hcast
  have hlhs_eq : (∑ pe ∈ lgapPP C,
      ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
      (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) * Real.log (pe.1 : ℝ)) =
      ∑ pe ∈ lgapPP C,
        (2 * ((P.filter (fun p => pe.1 ^ pe.2 ∣ Nat.gcd (C.Y p.1) (C.Y p.2))).card : ℝ)) *
          Real.log (pe.1 : ℝ) := by
    refine Finset.sum_congr rfl fun pe hpe => by rw [heq_card pe hpe]
  rw [hlhs_eq]
  exact hswap

/-- Exact unconditional quadratic `2H - G_X - G_Y` bound on `L_gap`:
    `4(m-1) * gapLogSum C - 4m * (pairGcdXSum C + pairGcdYSum C) ≤ m^2 * ln L_gap`. -/
theorem quad_Lgap_bound {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    4 * ((m : ℝ) - 1) * gapLogSum C -
      4 * (m : ℝ) * (pairGcdXSum C + pairGcdYSum C) ≤
      (m : ℝ) ^ 2 * Real.log (C.L_gap : ℝ) := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 := gapLogSum_eq_sum_lgapPP C
  have h2 := sum_lgapPP_row_pairs_le C
  have h3 := sum_lgapPP_col_pairs_le C
  have hstep : 4 * ((m : ℝ) - 1) * gapLogSum C -
      4 * (m : ℝ) * (pairGcdXSum C + pairGcdYSum C) ≤
      ∑ pe ∈ lgapPP C,
        (2 * (2 * ((m : ℝ) - 1) * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
              ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
              (m : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
                (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) +
                ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
                (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1)))) * Real.log (pe.1 : ℝ) := by
    rw [h1]
    have hrhs_expand : ∑ pe ∈ lgapPP C,
        (2 * (2 * ((m : ℝ) - 1) * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
              ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
              (m : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
                (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) +
                ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
                (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1)))) * Real.log (pe.1 : ℝ) =
        4 * ((m : ℝ) - 1) * (∑ pe ∈ lgapPP C,
          ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) -
        2 * (m : ℝ) * ((∑ pe ∈ lgapPP C,
          ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) * Real.log (pe.1 : ℝ)) +
          (∑ pe ∈ lgapPP C,
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) * Real.log (pe.1 : ℝ))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun pe _ => by ring
    rw [hrhs_expand]
    nlinarith
  have hpw : (∑ pe ∈ lgapPP C,
      (2 * (2 * ((m : ℝ) - 1) * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
            ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
            (m : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
              (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) +
              ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
              (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1)))) * Real.log (pe.1 : ℝ)) ≤
      (m : ℝ) ^ 2 * ∑ pe ∈ lgapPP C, Real.log (pe.1 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun pe hpe => ?_
    have hp : Nat.Prime pe.1 := (lgapPP_spec C pe hpe).1
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hq_int : 2 * (2 * ((m : ℤ) - 1) * (rowDivSet C (pe.1 ^ pe.2)).card *
        (colDivSet C (pe.1 ^ pe.2)).card -
        (m : ℤ) * ((rowDivSet C (pe.1 ^ pe.2)).card *
          ((rowDivSet C (pe.1 ^ pe.2)).card - 1) +
          (colDivSet C (pe.1 ^ pe.2)).card *
          ((colDivSet C (pe.1 ^ pe.2)).card - 1))) ≤ (m : ℤ) ^ 2 :=
      quad_form_le_half_m_sq (by omega)
    have hq_real : 2 * (2 * ((m : ℝ) - 1) * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
        ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
        (m : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) +
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1))) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast hq_int
    exact mul_le_mul_of_nonneg_right hq_real hlog_nn
  rw [sum_lgapPP_log_eq_log_Lgap] at hpw
  exact le_trans hstep hpw

/-- Exact unconditional quadratic `2H - G_X - G_Y` bound on cluster height `Z = Y_{m-1}`:
    `(m-1) * gapLogSum C - m * (pairGcdXSum C + pairGcdYSum C) ≤ m^2 * ln Y_{m-1}`. -/
theorem quad_Z_bound {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    ((m : ℝ) - 1) * gapLogSum C -
      (m : ℝ) * (pairGcdXSum C + pairGcdYSum C) ≤
      (m : ℝ) ^ 2 * Real.log (C.Y ⟨m - 1, by omega⟩ : ℝ) := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 := gapLogSum_eq_sum_lgapPP C
  have h2 := sum_lgapPP_row_pairs_le C
  have h3 := sum_lgapPP_col_pairs_le C
  have hstep : 2 * (((m : ℝ) - 1) * gapLogSum C -
      (m : ℝ) * (pairGcdXSum C + pairGcdYSum C)) ≤
      ∑ pe ∈ lgapPP C,
        (2 * ((m : ℝ) - 1) * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
          (m : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
            (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) +
            ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
            (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1))) * Real.log (pe.1 : ℝ) := by
    rw [h1]
    have hrhs_expand : ∑ pe ∈ lgapPP C,
        (2 * ((m : ℝ) - 1) * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
          (m : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
            (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) +
            ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
            (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1))) * Real.log (pe.1 : ℝ) =
        2 * ((m : ℝ) - 1) * (∑ pe ∈ lgapPP C,
          ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) -
        (m : ℝ) * ((∑ pe ∈ lgapPP C,
          ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) * Real.log (pe.1 : ℝ)) +
          (∑ pe ∈ lgapPP C,
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) * Real.log (pe.1 : ℝ))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun pe _ => by ring
    rw [hrhs_expand]
    nlinarith
  have hpw : (∑ pe ∈ lgapPP C,
      (2 * ((m : ℝ) - 1) * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
        ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
        (m : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) +
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1))) * Real.log (pe.1 : ℝ)) ≤
      (m : ℝ) * ∑ pe ∈ lgapPP C,
        (((rowDivSet C (pe.1 ^ pe.2)).card + (colDivSet C (pe.1 ^ pe.2)).card : ℕ) : ℝ) *
          Real.log (pe.1 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun pe hpe => ?_
    have hp : Nat.Prime pe.1 := (lgapPP_spec C pe hpe).1
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hq_int := quad_form_le_m_mul_add
      (m := (m : ℤ))
      (a := ((rowDivSet C (pe.1 ^ pe.2)).card : ℤ))
      (b := ((colDivSet C (pe.1 ^ pe.2)).card : ℤ))
      (by omega) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hq_real : 2 * ((m : ℝ) - 1) * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
        ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
        (m : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) +
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1)) ≤
        (m : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card +
          (colDivSet C (pe.1 ^ pe.2)).card : ℕ) : ℝ) := by
      exact_mod_cast hq_int
    have := mul_le_mul_of_nonneg_right hq_real hlog_nn
    linarith
  have hbud := sum_row_add_col_log_le (by omega) C (lgapPP C) (lgapPP_spec C)
  nlinarith

/-- Homogeneous/zero-fluctuation consequence: if the average log-gap exceeds the average
    log-pairwise-GCD by at least `Δ` (i.e., `2H - G_X - G_Y ≥ 2Δ`), then
    `ln L_gap ≥ 4(m-1)Δ` AND `ln Y_{m-1} ≥ (m-1)Δ`.
    In particular, `Δ = ln(m-1)` yields `ln L_gap ≥ 4(m-1) ln(m-1)` and `ln Z ≥ (m-1) ln(m-1)`. -/
theorem homogeneous_gap_forces_Lgap_and_Z {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m)
    {Δ : ℝ}
    (hΔ : 2 * Δ ≤
      2 * gapLogSum C / (m : ℝ) ^ 2 -
        2 * (pairGcdXSum C + pairGcdYSum C) / ((m : ℝ) * ((m : ℝ) - 1))) :
    4 * ((m : ℝ) - 1) * Δ ≤ Real.log (C.L_gap : ℝ) ∧
    ((m : ℝ) - 1) * Δ ≤ Real.log (C.Y ⟨m - 1, by omega⟩ : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hscale : 2 * ((m : ℝ) - 1) * (m : ℝ) ^ 2 * Δ ≤
      2 * ((m : ℝ) - 1) * gapLogSum C - 2 * (m : ℝ) * (pairGcdXSum C + pairGcdYSum C) := by
    have hmul := mul_le_mul_of_nonneg_left hΔ (le_of_lt (mul_pos (mul_pos hm_pos hm_pos) hm1_pos))
    have hlhs_eq : (m : ℝ) * (m : ℝ) * ((m : ℝ) - 1) *
        (2 * gapLogSum C / (m : ℝ) ^ 2 -
          2 * (pairGcdXSum C + pairGcdYSum C) / ((m : ℝ) * ((m : ℝ) - 1))) =
        2 * ((m : ℝ) - 1) * gapLogSum C - 2 * (m : ℝ) * (pairGcdXSum C + pairGcdYSum C) := by
      field_simp
    nlinarith
  have hL := quad_Lgap_bound hm C
  have hZ := quad_Z_bound hm C
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos hm_pos 2
  constructor <;> nlinarith

/-! ## 4. Elementary Divisor-Count and Sumset Size Lower Bounds on `L_gap` -/

/-- All `m^2` distinct gaps divide `L_gap`, so `m^2 ≤ τ(L_gap)`. -/
theorem m_sq_le_card_divisors_Lgap {m : ℕ} (C : CrossDivisibleCluster m) :
    m ^ 2 ≤ C.L_gap.divisors.card := by
  have hL_ne : C.L_gap ≠ 0 := lgap_ne_zero C
  have hsub : (Finset.univ.image (fun p : Fin m × Fin m => C.gap p.1 p.2)) ⊆ C.L_gap.divisors := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, _, rfl⟩
    refine Nat.mem_divisors.mpr ⟨?_, hL_ne⟩
    dsimp [CrossDivisibleCluster.L_gap]
    exact Finset.dvd_lcm (Finset.mem_univ p)
  have hcard : (Finset.univ.image (fun p : Fin m × Fin m => C.gap p.1 p.2)).card = m ^ 2 := by
    rw [Finset.card_image_of_injective _ C.gap_strict_injective,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  calc
    m ^ 2 = (Finset.univ.image (fun p : Fin m × Fin m => C.gap p.1 p.2)).card := hcard.symm
    _ ≤ C.L_gap.divisors.card := Finset.card_le_card hsub

/-- All `m^2` distinct positive gaps lie in `[1, h_{0,m-1}]`, so `m^2 ≤ h_{0,m-1}`. -/
theorem m_sq_le_max_gap {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    m ^ 2 ≤ C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  let hmax := C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hsub : (Finset.univ.image (fun p : Fin m × Fin m => C.gap p.1 p.2)) ⊆ Finset.Icc 1 hmax := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨p, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨C.gap_pos p.1 p.2, gap_le_max_gap hm C p.1 p.2⟩
  have hcard : (Finset.univ.image (fun p : Fin m × Fin m => C.gap p.1 p.2)).card = m ^ 2 := by
    rw [Finset.card_image_of_injective _ C.gap_strict_injective,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  calc
    m ^ 2 = (Finset.univ.image (fun p : Fin m × Fin m => C.gap p.1 p.2)).card := hcard.symm
    _ ≤ (Finset.Icc 1 hmax).card := Finset.card_le_card hsub
    _ = hmax := by simp [Nat.card_Icc]

/-- Elementary lower bound `m^2 ≤ L_gap`. -/
theorem m_sq_le_Lgap {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    m ^ 2 ≤ C.L_gap := by
  have hL_pos : 0 < C.L_gap := Nat.pos_of_ne_zero (lgap_ne_zero C)
  have hdvd : C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ∣ C.L_gap := by
    dsimp [CrossDivisibleCluster.L_gap]
    exact Finset.dvd_lcm (Finset.mem_univ ((⟨0, hm⟩, ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) : Fin m × Fin m))
  exact le_trans (m_sq_le_max_gap hm C) (Nat.le_of_dvd hL_pos hdvd)

end Erdos287.Scheme22AdditiveConflict
