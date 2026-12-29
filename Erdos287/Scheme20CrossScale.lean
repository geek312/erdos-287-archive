/-
  Scheme20CrossScale.lean
  ---------------------------------------------------------------------------
  Erdos Problem #287 (Project 522 / Scheme 20 -> Round 3, Direction MT3)
  Cross-scale structural theorems for nonlinear cross-divisible clusters,
  exact quotient Cauchy matrix monotonicity, same-class divisor LCM lower
  bounds, scale-invariance reduction, and the pointwise multi-level
  per-term Brun-Bonferroni sieve inequality (used to sharpen the
  unconditional upper bound constant from 7.8905 to 5.6915 m^3 ln m).
-/

import Erdos287.Scheme20NonlinearHeight

namespace Erdos287.Scheme20CrossScale

open scoped BigOperators
open Erdos287.Scheme20Nonlinear

/-! ## 1. Monotonicity and Interval Containment of Gaps -/

/-- For fixed column `j`, the gaps `i ↦ Y_j - X_i` are strictly decreasing. -/
theorem gap_col_strictAnti {m : ℕ} (C : CrossDivisibleCluster m) (j : Fin m) :
    StrictAnti (fun i => C.gap i j) := by
  intro i1 i2 hlt
  dsimp [CrossDivisibleCluster.gap]
  have hX : C.X i1 < C.X i2 := C.X_strictMono hlt
  have hsep : C.X i2 < C.Y j := C.sep i2 j
  omega

/-- For fixed row `i`, the gaps `j ↦ Y_j - X_i` are strictly increasing. -/
theorem gap_row_strictMono {m : ℕ} (C : CrossDivisibleCluster m) (i : Fin m) :
    StrictMono (fun j => C.gap i j) := by
  intro j1 j2 hlt
  dsimp [CrossDivisibleCluster.gap]
  have hY : C.Y j1 < C.Y j2 := C.Y_strictMono hlt
  have hsep : C.X i < C.Y j1 := C.sep i j1
  omega

/-- Every gap satisfies `Y_0 - X_{m-1} ≤ h_{ij}`. -/
theorem gap_ge_min_gap {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    (i j : Fin m) :
    C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ ≤ C.gap i j := by
  dsimp [CrossDivisibleCluster.gap]
  have hX : C.X i ≤ C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
    C.X_strictMono.monotone (Nat.le_sub_one_of_lt i.isLt)
  have hY : C.Y ⟨0, hm⟩ ≤ C.Y j :=
    C.Y_strictMono.monotone (Nat.zero_le j.val)
  omega

/-- Every gap satisfies `h_{ij} ≤ Y_{m-1} - X_0`. -/
theorem gap_le_max_gap {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    (i j : Fin m) :
    C.gap i j ≤ C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  dsimp [CrossDivisibleCluster.gap]
  have hX : C.X ⟨0, hm⟩ ≤ C.X i :=
    C.X_strictMono.monotone (Nat.zero_le i.val)
  have hY : C.Y j ≤ C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
    C.Y_strictMono.monotone (Nat.le_sub_one_of_lt j.isLt)
  omega

/-- For fixed `j`, each gap `h_{ij}` is a divisor of `Y_j` inside
    `[Y_j - X_{m-1}, Y_j - X_0]`. -/
theorem gap_col_mem_interval {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    (i j : Fin m) :
    C.gap i j ∣ C.Y j ∧
      C.Y j - C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ C.gap i j ∧
      C.gap i j ≤ C.Y j - C.X ⟨0, hm⟩ := by
  refine ⟨C.gap_dvd_Y i j, ?_, ?_⟩
  · dsimp [CrossDivisibleCluster.gap]
    have hX : C.X i ≤ C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
      C.X_strictMono.monotone (Nat.le_sub_one_of_lt i.isLt)
    omega
  · dsimp [CrossDivisibleCluster.gap]
    have hX : C.X ⟨0, hm⟩ ≤ C.X i :=
      C.X_strictMono.monotone (Nat.zero_le i.val)
    omega

/-- For fixed `i`, each gap `h_{ij}` is a divisor of `X_i` inside
    `[Y_0 - X_i, Y_{m-1} - X_i]`. -/
theorem gap_row_mem_interval {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    (i j : Fin m) :
    C.gap i j ∣ C.X i ∧
      C.Y ⟨0, hm⟩ - C.X i ≤ C.gap i j ∧
      C.gap i j ≤ C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.X i := by
  refine ⟨C.gap_dvd_X i j, ?_, ?_⟩
  · dsimp [CrossDivisibleCluster.gap]
    have hY : C.Y ⟨0, hm⟩ ≤ C.Y j :=
      C.Y_strictMono.monotone (Nat.zero_le j.val)
    omega
  · dsimp [CrossDivisibleCluster.gap]
    have hY : C.Y j ≤ C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
      C.Y_strictMono.monotone (Nat.le_sub_one_of_lt j.isLt)
    omega

/-- Every `Y_j` has at least `m` distinct divisors (namely the column gaps). -/
theorem card_divisors_Y_ge {m : ℕ} (C : CrossDivisibleCluster m) (j : Fin m) :
    m ≤ (C.Y j).divisors.card := by
  have hYpos : 0 < C.Y j := lt_trans (C.X_pos j) (C.sep j j)
  have hsub : (Finset.univ.image (fun i : Fin m => C.gap i j)) ⊆ (C.Y j).divisors := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    exact Nat.mem_divisors.mpr ⟨C.gap_dvd_Y i j, Nat.ne_of_gt hYpos⟩
  have hcard : (Finset.univ.image (fun i : Fin m => C.gap i j)).card = m := by
    rw [Finset.card_image_of_injective _ (gap_col_strictAnti C j).injective,
        Finset.card_univ, Fintype.card_fin]
  calc
    m = (Finset.univ.image (fun i : Fin m => C.gap i j)).card := hcard.symm
    _ ≤ (C.Y j).divisors.card := Finset.card_le_card hsub

/-- Every `X_i` has at least `m` distinct divisors (namely the row gaps). -/
theorem card_divisors_X_ge {m : ℕ} (C : CrossDivisibleCluster m) (i : Fin m) :
    m ≤ (C.X i).divisors.card := by
  have hsub : (Finset.univ.image (fun j : Fin m => C.gap i j)) ⊆ (C.X i).divisors := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
    exact Nat.mem_divisors.mpr ⟨C.gap_dvd_X i j, Nat.ne_of_gt (C.X_pos i)⟩
  have hcard : (Finset.univ.image (fun j : Fin m => C.gap i j)).card = m := by
    rw [Finset.card_image_of_injective _ (gap_row_strictMono C i).injective,
        Finset.card_univ, Fintype.card_fin]
  calc
    m = (Finset.univ.image (fun j : Fin m => C.gap i j)).card := hcard.symm
    _ ≤ (C.X i).divisors.card := Finset.card_le_card hsub

/-! ## 2. Exact Quotient Cauchy Matrix `K_{ij} = X_i / h_{ij}` -/

/-- Integer quotient matrix entry `K_{ij} = X_i / (Y_j - X_i)`. -/
def quotK {m : ℕ} (C : CrossDivisibleCluster m) (i j : Fin m) : ℕ :=
  C.X i / C.gap i j

lemma quotK_mul_gap {m : ℕ} (C : CrossDivisibleCluster m) (i j : Fin m) :
    quotK C i j * C.gap i j = C.X i :=
  Nat.div_mul_cancel (C.gap_dvd_X i j)

lemma quotK_succ_mul_gap {m : ℕ} (C : CrossDivisibleCluster m) (i j : Fin m) :
    (quotK C i j + 1) * C.gap i j = C.Y j := by
  rw [Nat.add_mul, one_mul, quotK_mul_gap]
  dsimp [CrossDivisibleCluster.gap]
  exact Nat.add_sub_cancel' (le_of_lt (C.sep i j))

lemma quotK_pos {m : ℕ} (C : CrossDivisibleCluster m) (i j : Fin m) :
    0 < quotK C i j := by
  by_contra h
  push Not at h
  have h0 : quotK C i j = 0 := Nat.eq_zero_of_le_zero h
  have hX0 : C.X i = 0 := by
    rw [← quotK_mul_gap C i j, h0, zero_mul]
  exact Nat.ne_of_gt (C.X_pos i) hX0

lemma quotK_dvd_X {m : ℕ} (C : CrossDivisibleCluster m) (i j : Fin m) :
    quotK C i j ∣ C.X i :=
  ⟨C.gap i j, (quotK_mul_gap C i j).symm⟩

lemma quotK_succ_dvd_Y {m : ℕ} (C : CrossDivisibleCluster m) (i j : Fin m) :
    (quotK C i j + 1) ∣ C.Y j :=
  ⟨C.gap i j, (quotK_succ_mul_gap C i j).symm⟩

/-- Exact GCD characterization: `gcd(X_i, Y_j) = h_{ij}` for all `i, j`. -/
theorem gcd_X_Y_eq_gap {m : ℕ} (C : CrossDivisibleCluster m) (i j : Fin m) :
    Nat.gcd (C.X i) (C.Y j) = C.gap i j := by
  rw [← quotK_mul_gap C i j, ← quotK_succ_mul_gap C i j, Nat.gcd_mul_right]
  have hcop : Nat.gcd (quotK C i j) (quotK C i j + 1) = 1 := by
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rw [hcop, one_mul]

/-- For fixed `i`, `j ↦ K_{ij}` is strictly decreasing. -/
theorem quotK_row_strictAnti {m : ℕ} (C : CrossDivisibleCluster m) (i : Fin m) :
    StrictAnti (fun j => quotK C i j) := by
  intro j1 j2 hlt
  have hgap : C.gap i j1 < C.gap i j2 := gap_row_strictMono C i hlt
  have h1 : quotK C i j1 * C.gap i j1 = C.X i := quotK_mul_gap C i j1
  have h2 : quotK C i j2 * C.gap i j2 = C.X i := quotK_mul_gap C i j2
  have hpos : 0 < quotK C i j2 := quotK_pos C i j2
  have hmul : quotK C i j2 * C.gap i j1 < quotK C i j1 * C.gap i j1 := by
    calc
      quotK C i j2 * C.gap i j1 < quotK C i j2 * C.gap i j2 :=
        Nat.mul_lt_mul_of_pos_left hgap hpos
      _ = C.X i := h2
      _ = quotK C i j1 * C.gap i j1 := h1.symm
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- For fixed `j`, `i ↦ K_{ij}` is strictly increasing. -/
theorem quotK_col_strictMono {m : ℕ} (C : CrossDivisibleCluster m) (j : Fin m) :
    StrictMono (fun i => quotK C i j) := by
  intro i1 i2 hlt
  have hgap : C.gap i2 j < C.gap i1 j := gap_col_strictAnti C j hlt
  have h1 : (quotK C i1 j + 1) * C.gap i1 j = C.Y j := quotK_succ_mul_gap C i1 j
  have h2 : (quotK C i2 j + 1) * C.gap i2 j = C.Y j := quotK_succ_mul_gap C i2 j
  have hpos : 0 < quotK C i1 j + 1 := Nat.succ_pos _
  have hmul : (quotK C i1 j + 1) * C.gap i2 j < (quotK C i2 j + 1) * C.gap i2 j := by
    calc
      (quotK C i1 j + 1) * C.gap i2 j < (quotK C i1 j + 1) * C.gap i1 j :=
        Nat.mul_lt_mul_of_pos_left hgap hpos
      _ = C.Y j := h1
      _ = (quotK C i2 j + 1) * C.gap i2 j := h2.symm
  have hsucc : quotK C i1 j + 1 < quotK C i2 j + 1 := Nat.lt_of_mul_lt_mul_right hmul
  exact Nat.lt_of_succ_lt_succ hsucc

/-- Index lower bound: `m + i - j ≤ K_{ij}` for all `i, j : Fin m`. -/
theorem quotK_ge_index_bound {m : ℕ} (C : CrossDivisibleCluster m) (i j : Fin m) :
    m + i.val - j.val ≤ quotK C i j := by
  have hcol : ∀ a b : ℕ, (ha : a < m) → (hb : b < m) → a + 1 ≤ quotK C ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb
    induction a with
    | zero => exact quotK_pos C ⟨0, ha⟩ ⟨b, hb⟩
    | succ a ih =>
      have hprev := ih (Nat.lt_of_succ_lt ha)
      have hstep : quotK C ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨b, hb⟩ < quotK C ⟨a + 1, ha⟩ ⟨b, hb⟩ :=
        quotK_col_strictMono C ⟨b, hb⟩ (show (⟨a, Nat.lt_of_succ_lt ha⟩ : Fin m) < ⟨a + 1, ha⟩ by
          exact Nat.lt_succ_self a)
      omega
  have hrow : ∀ (a d : ℕ), (ha : a < m) → (hd : d < m) →
      a + 1 + d ≤ quotK C ⟨a, ha⟩ ⟨m - 1 - d, by omega⟩ := by
    intro a d ha hd
    induction d with
    | zero =>
      simpa using hcol a (m - 1) ha (by omega)
    | succ d ih =>
      have hlt_d : (⟨m - 1 - (d + 1), by omega⟩ : Fin m) < ⟨m - 1 - d, by omega⟩ := by
        show m - 1 - (d + 1) < m - 1 - d
        omega
      have hstep : quotK C ⟨a, ha⟩ ⟨m - 1 - d, by omega⟩ <
          quotK C ⟨a, ha⟩ ⟨m - 1 - (d + 1), by omega⟩ :=
        quotK_row_strictAnti C ⟨a, ha⟩ hlt_d
      have hprev := ih (Nat.lt_of_succ_lt hd)
      omega
  have hres := hrow i.val (m - 1 - j.val) i.isLt (by omega)
  have hj_eq : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j :=
    Fin.ext (by show m - 1 - (m - 1 - j.val) = j.val; omega)
  rw [hj_eq] at hres
  have heq : m + i.val - j.val = i.val + 1 + (m - 1 - j.val) := by omega
  rw [heq]
  exact hres

/-- Sharp factor-`2m` bound on the smallest gap: `2m * (Y_0 - X_{m-1}) ≤ Y_0`. -/
theorem min_gap_mul_two_m_le_Y0 {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    2 * m * C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ ≤ C.Y ⟨0, hm⟩ := by
  let im : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  let j0 : Fin m := ⟨0, hm⟩
  have hK : 2 * m - 1 ≤ quotK C im j0 := by
    have hidx := quotK_ge_index_bound C im j0
    have hval : m + im.val - j0.val = 2 * m - 1 := by
      show m + (m - 1) - 0 = 2 * m - 1
      omega
    rwa [hval] at hidx
  have hK1 : 2 * m ≤ quotK C im j0 + 1 := by omega
  calc
    2 * m * C.gap im j0 ≤ (quotK C im j0 + 1) * C.gap im j0 := Nat.mul_le_mul_right _ hK1
    _ = C.Y j0 := quotK_succ_mul_gap C im j0

/-! ## 3. Pairwise Gap Product Inequalities -/

/-- For `i1 < i2` and fixed `j`, `h_{i1,j} * h_{i2,j} ≤ (X_{i2} - X_{i1}) * Y_j`. -/
theorem gap_pair_mul_le_Xdiff_mul_Y {m : ℕ} (C : CrossDivisibleCluster m)
    {i1 i2 : Fin m} (h : i1 < i2) (j : Fin m) :
    C.gap i1 j * C.gap i2 j ≤ (C.X i2 - C.X i1) * C.Y j := by
  have hg_dvd_diff : Nat.gcd (C.gap i1 j) (C.gap i2 j) ∣ (C.X i2 - C.X i1) := by
    have h1 : Nat.gcd (C.gap i1 j) (C.gap i2 j) ∣ C.gap i1 j := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (C.gap i1 j) (C.gap i2 j) ∣ C.gap i2 j := Nat.gcd_dvd_right _ _
    have hd : Nat.gcd (C.gap i1 j) (C.gap i2 j) ∣ C.gap i1 j - C.gap i2 j :=
      Nat.dvd_sub h1 h2
    have hsub_eq : C.gap i1 j - C.gap i2 j = C.X i2 - C.X i1 := by
      dsimp [CrossDivisibleCluster.gap]
      have hX : C.X i1 < C.X i2 := C.X_strictMono h
      have hsep : C.X i2 < C.Y j := C.sep i2 j
      omega
    rwa [hsub_eq] at hd
  have hXpos : 0 < C.X i2 - C.X i1 := Nat.sub_pos_of_lt (C.X_strictMono h)
  have hg_le : Nat.gcd (C.gap i1 j) (C.gap i2 j) ≤ C.X i2 - C.X i1 :=
    Nat.le_of_dvd hXpos hg_dvd_diff
  have hlcm_dvd : Nat.lcm (C.gap i1 j) (C.gap i2 j) ∣ C.Y j :=
    Nat.lcm_dvd (C.gap_dvd_Y i1 j) (C.gap_dvd_Y i2 j)
  have hYpos : 0 < C.Y j := lt_trans (C.X_pos j) (C.sep j j)
  have hlcm_le : Nat.lcm (C.gap i1 j) (C.gap i2 j) ≤ C.Y j :=
    Nat.le_of_dvd hYpos hlcm_dvd
  calc
    C.gap i1 j * C.gap i2 j
        = Nat.gcd (C.gap i1 j) (C.gap i2 j) * Nat.lcm (C.gap i1 j) (C.gap i2 j) :=
          (Nat.gcd_mul_lcm _ _).symm
    _ ≤ (C.X i2 - C.X i1) * C.Y j := Nat.mul_le_mul hg_le hlcm_le

/-- For `j1 < j2` and fixed `i`, `h_{i,j1} * h_{i,j2} ≤ (Y_{j2} - Y_{j1}) * X_i`. -/
theorem gap_pair_mul_le_Ydiff_mul_X {m : ℕ} (C : CrossDivisibleCluster m)
    (i : Fin m) {j1 j2 : Fin m} (h : j1 < j2) :
    C.gap i j1 * C.gap i j2 ≤ (C.Y j2 - C.Y j1) * C.X i := by
  have hg_dvd_diff : Nat.gcd (C.gap i j1) (C.gap i j2) ∣ (C.Y j2 - C.Y j1) := by
    have h1 : Nat.gcd (C.gap i j1) (C.gap i j2) ∣ C.gap i j1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (C.gap i j1) (C.gap i j2) ∣ C.gap i j2 := Nat.gcd_dvd_right _ _
    have hd : Nat.gcd (C.gap i j1) (C.gap i j2) ∣ C.gap i j2 - C.gap i j1 :=
      Nat.dvd_sub h2 h1
    have hsub_eq : C.gap i j2 - C.gap i j1 = C.Y j2 - C.Y j1 := by
      dsimp [CrossDivisibleCluster.gap]
      have hY : C.Y j1 < C.Y j2 := C.Y_strictMono h
      have hsep : C.X i < C.Y j1 := C.sep i j1
      omega
    rwa [hsub_eq] at hd
  have hYpos : 0 < C.Y j2 - C.Y j1 := Nat.sub_pos_of_lt (C.Y_strictMono h)
  have hg_le : Nat.gcd (C.gap i j1) (C.gap i j2) ≤ C.Y j2 - C.Y j1 :=
    Nat.le_of_dvd hYpos hg_dvd_diff
  have hlcm_dvd : Nat.lcm (C.gap i j1) (C.gap i j2) ∣ C.X i :=
    Nat.lcm_dvd (C.gap_dvd_X i j1) (C.gap_dvd_X i j2)
  have hlcm_le : Nat.lcm (C.gap i j1) (C.gap i j2) ≤ C.X i :=
    Nat.le_of_dvd (C.X_pos i) hlcm_dvd
  calc
    C.gap i j1 * C.gap i j2
        = Nat.gcd (C.gap i j1) (C.gap i j2) * Nat.lcm (C.gap i j1) (C.gap i j2) :=
          (Nat.gcd_mul_lcm _ _).symm
    _ ≤ (C.Y j2 - C.Y j1) * C.X i := Nat.mul_le_mul hg_le hlcm_le

/-! ## 4. Same-Class Divisor LCM Bound (Cross-Scale Lower Bound Tool) -/

/-- Same-class pair LCM bound:
    If `0 < d1 < d2` divide `R > 0`, `d1 ≡ d2 [MOD Q]`, and `gcd(d1, Q) = 1`,
    then `Q * d1 < R`. -/
theorem same_class_pair_lcm_gt {R Q d1 d2 : ℕ}
    (hR : 0 < R) (_hQ : 0 < Q) (hd1 : 0 < d1) (hlt : d1 < d2)
    (h1 : d1 ∣ R) (h2 : d2 ∣ R)
    (hmod : d1 ≡ d2 [MOD Q]) (hcop : Nat.Coprime d1 Q) :
    Q * d1 < R := by
  set g := Nat.gcd d1 d2
  have hg_d1 : g ∣ d1 := Nat.gcd_dvd_left d1 d2
  have hg_d2 : g ∣ d2 := Nat.gcd_dvd_right d1 d2
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt hd1))
  have hg_cop : Nat.Coprime g Q := hcop.coprime_dvd_left hg_d1
  have hQ_sub : Q ∣ d2 - d1 := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod
  have hg_sub : g ∣ d2 - d1 := Nat.dvd_sub hg_d2 hg_d1
  have hQg_sub : Q * g ∣ d2 - d1 := hg_cop.symm.mul_dvd_of_dvd_of_dvd hQ_sub hg_sub
  have hQg_lt : Q * g < d2 := by
    have hle : Q * g ≤ d2 - d1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hQg_sub
    omega
  have hlcm_le : Nat.lcm d1 d2 ≤ R := Nat.le_of_dvd hR (Nat.lcm_dvd h1 h2)
  have hmul_lt : Q * g * d1 < g * Nat.lcm d1 d2 := by
    calc
      Q * g * d1 < d2 * d1 := Nat.mul_lt_mul_of_pos_right hQg_lt hd1
      _ = d1 * d2 := mul_comm _ _
      _ = g * Nat.lcm d1 d2 := (Nat.gcd_mul_lcm d1 d2).symm
  have hmul_lt' : g * (Q * d1) < g * Nat.lcm d1 d2 := by
    have heq : g * (Q * d1) = Q * g * d1 := by ring
    rwa [heq]
  have hQd1_lt_lcm : Q * d1 < Nat.lcm d1 d2 := Nat.lt_of_mul_lt_mul_left hmul_lt'
  exact lt_of_lt_of_le hQd1_lt_lcm hlcm_le

/-- If `d1 < d2 < d3` are three positive divisors of `R` in the same residue class mod `Q`
    coprime to `Q`, then `Q * (Q + 1) < R`. -/
theorem same_class_triple_gt_sq {R Q d1 d2 d3 : ℕ}
    (hR : 0 < R) (hQ : 0 < Q) (hd1 : 0 < d1) (h12 : d1 < d2) (h23 : d2 < d3)
    (hdvd2 : d2 ∣ R) (hdvd3 : d3 ∣ R)
    (hmod12 : d1 ≡ d2 [MOD Q]) (hmod23 : d2 ≡ d3 [MOD Q])
    (hcop1 : Nat.Coprime d1 Q) :
    Q * (Q + 1) < R := by
  have hQ_sub : Q ∣ d2 - d1 := (Nat.modEq_iff_dvd' (le_of_lt h12)).mp hmod12
  have hQ_le : Q ≤ d2 - d1 := Nat.le_of_dvd (Nat.sub_pos_of_lt h12) hQ_sub
  have hd2_ge : Q + 1 ≤ d2 := by omega
  have hcop2 : Nat.Coprime d2 Q := by
    rw [Nat.Coprime]
    calc
      Nat.gcd d2 Q = Nat.gcd Q d2 := Nat.gcd_comm _ _
      _ = Nat.gcd Q d1 := by
        rw [Nat.gcd_rec Q d2, Nat.gcd_rec Q d1, show d2 % Q = d1 % Q from hmod12.symm]
      _ = Nat.gcd d1 Q := Nat.gcd_comm _ _
      _ = 1 := hcop1
  have hstep : Q * d2 < R :=
    same_class_pair_lcm_gt hR hQ (by omega) h23 hdvd2 hdvd3 hmod23 hcop2
  exact lt_of_le_of_lt (Nat.mul_le_mul_left Q hd2_ge) hstep

/-- Cross-scale row pair bound:
    For any `i`, `j1 < j2`, and any `Q > 0` dividing both `Y_{j1}` and `Y_{j2}`
    with `gcd(X_i, Q) = 1`, we have `Q * h_{i,j1} < X_i` and `Q < K_{i,j1}`. -/
theorem cross_scale_row_pair_bound {m : ℕ} (C : CrossDivisibleCluster m)
    (i : Fin m) {j1 j2 : Fin m} (hlt : j1 < j2)
    {Q : ℕ} (hQ : 0 < Q) (hY1 : Q ∣ C.Y j1) (hY2 : Q ∣ C.Y j2)
    (hcopX : Nat.Coprime (C.X i) Q) :
    Q * C.gap i j1 < C.X i ∧ Q < quotK C i j1 := by
  have hd_lt : C.gap i j1 < C.gap i j2 := gap_row_strictMono C i hlt
  have hQ_sub : Q ∣ C.gap i j2 - C.gap i j1 := by
    have heq : C.gap i j2 - C.gap i j1 = C.Y j2 - C.Y j1 := by
      dsimp [CrossDivisibleCluster.gap]
      have hY : C.Y j1 < C.Y j2 := C.Y_strictMono hlt
      have hsep : C.X i < C.Y j1 := C.sep i j1
      omega
    rw [heq]
    exact Nat.dvd_sub hY2 hY1
  have hmod : C.gap i j1 ≡ C.gap i j2 [MOD Q] :=
    (Nat.modEq_iff_dvd' (le_of_lt hd_lt)).mpr hQ_sub
  have hcop_g1 : Nat.Coprime (C.gap i j1) Q := hcopX.coprime_dvd_left (C.gap_dvd_X i j1)
  have hbound : Q * C.gap i j1 < C.X i :=
    same_class_pair_lcm_gt (C.X_pos i) hQ (C.gap_pos i j1) hd_lt
      (C.gap_dvd_X i j1) (C.gap_dvd_X i j2) hmod hcop_g1
  refine ⟨hbound, ?_⟩
  rw [← quotK_mul_gap C i j1] at hbound
  exact Nat.lt_of_mul_lt_mul_right hbound

/-- Cross-scale row triple bound:
    For any `i`, `j1 < j2 < j3`, and any `Q > 0` dividing `Y_{j1}, Y_{j2}, Y_{j3}`
    with `gcd(X_i, Q) = 1`, we have `Q * (Q + 1) < X_i`. -/
theorem cross_scale_row_triple_bound {m : ℕ} (C : CrossDivisibleCluster m)
    (i : Fin m) {j1 j2 j3 : Fin m} (h12 : j1 < j2) (h23 : j2 < j3)
    {Q : ℕ} (hQ : 0 < Q) (hY1 : Q ∣ C.Y j1) (hY2 : Q ∣ C.Y j2) (hY3 : Q ∣ C.Y j3)
    (hcopX : Nat.Coprime (C.X i) Q) :
    Q * (Q + 1) < C.X i := by
  have hd12 : C.gap i j1 < C.gap i j2 := gap_row_strictMono C i h12
  have hd23 : C.gap i j2 < C.gap i j3 := gap_row_strictMono C i h23
  have hmod : ∀ {a b : Fin m}, a < b → Q ∣ C.Y a → Q ∣ C.Y b →
      C.gap i a ≡ C.gap i b [MOD Q] := by
    intro a b hab hYa hYb
    have hg : C.gap i a < C.gap i b := gap_row_strictMono C i hab
    have hsub : Q ∣ C.gap i b - C.gap i a := by
      have heq : C.gap i b - C.gap i a = C.Y b - C.Y a := by
        dsimp [CrossDivisibleCluster.gap]
        have hY : C.Y a < C.Y b := C.Y_strictMono hab
        have hsep : C.X i < C.Y a := C.sep i a
        omega
      rw [heq]
      exact Nat.dvd_sub hYb hYa
    exact (Nat.modEq_iff_dvd' (le_of_lt hg)).mpr hsub
  have hcop_g1 : Nat.Coprime (C.gap i j1) Q := hcopX.coprime_dvd_left (C.gap_dvd_X i j1)
  exact same_class_triple_gt_sq (C.X_pos i) hQ (C.gap_pos i j1) hd12 hd23
    (C.gap_dvd_X i j2) (C.gap_dvd_X i j3) (hmod h12 hY1 hY2) (hmod h23 hY2 hY3) hcop_g1

/-- Cross-scale column triple bound (dual):
    For any `j`, `i1 < i2 < i3`, and any `Q > 0` dividing `X_{i1}, X_{i2}, X_{i3}`
    with `gcd(Y_j, Q) = 1`, we have `Q * (Q + 1) < Y_j`. -/
theorem cross_scale_col_triple_bound {m : ℕ} (C : CrossDivisibleCluster m)
    (j : Fin m) {i1 i2 i3 : Fin m} (h12 : i1 < i2) (h23 : i2 < i3)
    {Q : ℕ} (hQ : 0 < Q) (hX1 : Q ∣ C.X i1) (hX2 : Q ∣ C.X i2) (hX3 : Q ∣ C.X i3)
    (hcopY : Nat.Coprime (C.Y j) Q) :
    Q * (Q + 1) < C.Y j := by
  have hd32 : C.gap i3 j < C.gap i2 j := gap_col_strictAnti C j h23
  have hd21 : C.gap i2 j < C.gap i1 j := gap_col_strictAnti C j h12
  have hmod : ∀ {a b : Fin m}, a < b → Q ∣ C.X a → Q ∣ C.X b →
      C.gap b j ≡ C.gap a j [MOD Q] := by
    intro a b hab hXa hXb
    have hg : C.gap b j < C.gap a j := gap_col_strictAnti C j hab
    have hsub : Q ∣ C.gap a j - C.gap b j := by
      have heq : C.gap a j - C.gap b j = C.X b - C.X a := by
        dsimp [CrossDivisibleCluster.gap]
        have hX : C.X a < C.X b := C.X_strictMono hab
        have hsep : C.X b < C.Y j := C.sep b j
        omega
      rw [heq]
      exact Nat.dvd_sub hXb hXa
    exact (Nat.modEq_iff_dvd' (le_of_lt hg)).mpr hsub
  have hYpos : 0 < C.Y j := lt_trans (C.X_pos j) (C.sep j j)
  have hcop_g3 : Nat.Coprime (C.gap i3 j) Q := hcopY.coprime_dvd_left (C.gap_dvd_Y i3 j)
  exact same_class_triple_gt_sq hYpos hQ (C.gap_pos i3 j) hd32 hd21
    (C.gap_dvd_Y i2 j) (C.gap_dvd_Y i1 j) (hmod h23 hX2 hX3) (hmod h12 hX1 hX2) hcop_g3

/-! ## 5. Scale-Invariance / Primitivity Reduction -/

/-- Dividing all elements of a cluster by any common divisor `g > 0` yields a
    smaller `CrossDivisibleCluster m` (witnessing the scale-invariance
    obstruction to ignoring primitivity for primes `q ≤ 2m`). -/
def scaleDiv {m : ℕ} (C : CrossDivisibleCluster m) (g : ℕ) (hg : 0 < g)
    (hX : ∀ i, g ∣ C.X i) (hY : ∀ j, g ∣ C.Y j) :
    CrossDivisibleCluster m where
  X := fun i => C.X i / g
  Y := fun j => C.Y j / g
  X_pos := fun i => by
    have heq : C.X i / g * g = C.X i := Nat.div_mul_cancel (hX i)
    by_contra h
    push Not at h
    have h0 : C.X i / g = 0 := Nat.eq_zero_of_le_zero h
    rw [h0, zero_mul] at heq
    exact Nat.ne_of_gt (C.X_pos i) heq.symm
  X_strictMono := fun i1 i2 hlt => by
    have h1 : C.X i1 / g * g = C.X i1 := Nat.div_mul_cancel (hX i1)
    have h2 : C.X i2 / g * g = C.X i2 := Nat.div_mul_cancel (hX i2)
    have hmul : C.X i1 / g * g < C.X i2 / g * g := by
      rw [h1, h2]; exact C.X_strictMono hlt
    exact Nat.lt_of_mul_lt_mul_right hmul
  Y_strictMono := fun j1 j2 hlt => by
    have h1 : C.Y j1 / g * g = C.Y j1 := Nat.div_mul_cancel (hY j1)
    have h2 : C.Y j2 / g * g = C.Y j2 := Nat.div_mul_cancel (hY j2)
    have hmul : C.Y j1 / g * g < C.Y j2 / g * g := by
      rw [h1, h2]; exact C.Y_strictMono hlt
    exact Nat.lt_of_mul_lt_mul_right hmul
  sep := fun i j => by
    have h1 : C.X i / g * g = C.X i := Nat.div_mul_cancel (hX i)
    have h2 : C.Y j / g * g = C.Y j := Nat.div_mul_cancel (hY j)
    have hmul : C.X i / g * g < C.Y j / g * g := by
      rw [h1, h2]; exact C.sep i j
    exact Nat.lt_of_mul_lt_mul_right hmul
  cross_dvd := fun i j => by
    obtain ⟨a, ha⟩ := hX i
    obtain ⟨b, hb⟩ := hY j
    have hXi : C.X i / g = a := by rw [ha, Nat.mul_div_cancel_left _ hg]
    have hYj : C.Y j / g = b := by rw [hb, Nat.mul_div_cancel_left _ hg]
    rw [hXi, hYj]
    have hsub : C.Y j - C.X i = g * (b - a) := by
      rw [hb, ha, Nat.mul_sub_left_distrib]
    obtain ⟨k, hk⟩ := C.cross_dvd i j
    rw [hsub, ha] at hk
    refine ⟨k, ?_⟩
    have hcancel : g * a = g * ((b - a) * k) := by
      calc
        g * a = g * (b - a) * k := hk
        _ = g * ((b - a) * k) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg hcancel

theorem scaleDiv_height_lt {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    {g : ℕ} (hg : 2 ≤ g) (hX : ∀ i, g ∣ C.X i) (hY : ∀ j, g ∣ C.Y j) :
    (scaleDiv C g (by omega) hX hY).Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ <
      C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  dsimp [scaleDiv]
  let im : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hYpos : 0 < C.Y im := lt_trans (C.X_pos im) (C.sep im im)
  exact Nat.div_lt_self hYpos (by omega)

/-! ## 6. Multi-Level Per-Term Brun-Bonferroni Pointwise Inequality -/

/-- Odd-truncated Bonferroni lower bound `∑_{t=0}^{2r-1} (-1)^t C(n, t)`. -/
def Bminus (n r : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (2 * r), (-1 : ℤ) ^ t * (Nat.choose n t : ℤ)

/-- Even-truncated Bonferroni upper bound `∑_{t=0}^{2r} (-1)^t C(n, t)`. -/
def Bplus (n r : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ t * (Nat.choose n t : ℤ)

lemma Bminus_zero (r : ℕ) (hr : 1 ≤ r) : Bminus 0 r = 1 := by
  unfold Bminus
  have hsplit : 2 * r = 1 + (2 * r - 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hrest : ∑ x ∈ Finset.range (2 * r - 1),
      (-1 : ℤ) ^ (1 + x) * (Nat.choose 0 (1 + x) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hc : Nat.choose 0 (1 + x) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hc]
  simp [hrest]

lemma Bplus_zero (r : ℕ) : Bplus 0 r = 1 := by
  unfold Bplus
  have hsplit : 2 * r + 1 = 1 + 2 * r := by omega
  rw [hsplit, Finset.sum_range_add]
  have hrest : ∑ x ∈ Finset.range (2 * r),
      (-1 : ℤ) ^ (1 + x) * (Nat.choose 0 (1 + x) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hc : Nat.choose 0 (1 + x) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hc]
  simp [hrest]

lemma Bplus_succ (n r : ℕ) : Bplus (n + 1) r = (Nat.choose n (2 * r) : ℤ) := by
  unfold Bplus
  rw [alt_choose_sum_succ]
  have hev : Even (2 * r) := ⟨r, by omega⟩
  rw [hev.neg_one_pow, one_mul]

lemma Bplus_nonneg (n r : ℕ) : 0 ≤ Bplus n r := by
  cases n with
  | zero => rw [Bplus_zero]; norm_num
  | succ k => rw [Bplus_succ]; exact Nat.cast_nonneg _

lemma Bminus_le_ind (n r : ℕ) (hr : 1 ≤ r) :
    Bminus n r ≤ (if n = 0 then (1 : ℤ) else 0) :=
  bonferroni_odd_ineq n r hr

lemma one_sub_Bminus_nonneg (n r : ℕ) (hr : 1 ≤ r) :
    0 ≤ 1 - Bminus n r := by
  have h := Bminus_le_ind n r hr
  split_ifs at h with hz
  · linarith
  · linarith

/-- Pointwise multi-level per-term Brun-Bonferroni inequality:
    For any `L : ℕ`, counts `ns : Fin (L + 1) → ℕ`, and positive orders
    `r : Fin (L + 1) → Fin (L + 1) → ℕ`,
    `Bminus (ns 0) (r 0 0) - ∑_{j > 0} (∏_{i < j} Bplus (ns i) (r i j)) * (1 - Bminus (ns j) (r j j))
      ≤ 1_{∀ i, ns i = 0}`.
    This is the exact combinatorial core behind our improved unconditional
    upper bound constant `5.6915 m^3 ln m` (down from `7.8905 m^3 ln m`). -/
theorem per_term_brun_bonferroni_ineq (L : ℕ)
    (ns : Fin (L + 1) → ℕ)
    (r : Fin (L + 1) → Fin (L + 1) → ℕ)
    (hr : ∀ i j, 1 ≤ r i j) :
    Bminus (ns ⟨0, Nat.succ_pos L⟩) (r ⟨0, Nat.succ_pos L⟩ ⟨0, Nat.succ_pos L⟩) -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) => 0 < j.val),
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L + 1) => i < j),
          Bplus (ns i) (r i j)) * (1 - Bminus (ns j) (r j j))
      ≤ (if ∀ i : Fin (L + 1), ns i = 0 then (1 : ℤ) else 0) := by
  let i0 : Fin (L + 1) := ⟨0, Nat.succ_pos L⟩
  have hterm_nonneg : ∀ j : Fin (L + 1),
      0 ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin (L + 1) => i < j),
            Bplus (ns i) (r i j)) * (1 - Bminus (ns j) (r j j)) := by
    intro j
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i _ => Bplus_nonneg (ns i) (r i j))
    · exact one_sub_Bminus_nonneg (ns j) (r j j) (hr j j)
  by_cases hall : ∀ i : Fin (L + 1), ns i = 0
  · rw [if_pos hall]
    have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) => 0 < j.val),
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L + 1) => i < j),
          Bplus (ns i) (r i j)) * (1 - Bminus (ns j) (r j j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hall j, Bminus_zero (r j j) (hr j j)]
      ring
    rw [hsum0, sub_zero, hall i0, Bminus_zero (r i0 i0) (hr i0 i0)]
  · rw [if_neg hall]
    have hex : ∃ i : Fin (L + 1), ns i ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hall hnone
    let bad : Finset (Fin (L + 1)) := Finset.univ.filter (fun i : Fin (L + 1) => ns i ≠ 0)
    have hbad_ne : bad.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let jstar : Fin (L + 1) := bad.min' hbad_ne
    have hjstar_ne : ns jstar ≠ 0 := (Finset.mem_filter.mp (bad.min'_mem hbad_ne)).2
    have hmin : ∀ i : Fin (L + 1), i < jstar → ns i = 0 := by
      intro i hilt
      by_contra hni
      have hmem : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
      exact not_lt_of_ge (bad.min'_le i hmem) hilt
    by_cases h0 : jstar.val = 0
    · have hj0 : jstar = i0 := Fin.ext h0
      have hB0 : Bminus (ns i0) (r i0 i0) ≤ 0 := by
        have hb := Bminus_le_ind (ns i0) (r i0 i0) (hr i0 i0)
        have hni0 : ns i0 ≠ 0 := by rwa [← hj0]
        rwa [if_neg hni0] at hb
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) => 0 < j.val),
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L + 1) => i < j),
            Bplus (ns i) (r i j)) * (1 - Bminus (ns j) (r j j)) :=
        Finset.sum_nonneg (fun j _ => hterm_nonneg j)
      linarith
    · have hpos : 0 < jstar.val := Nat.pos_of_ne_zero h0
      have hjstar_mem : jstar ∈ Finset.univ.filter (fun j : Fin (L + 1) => 0 < j.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ jstar, hpos⟩
      have hprod1 : (∏ i ∈ Finset.univ.filter (fun i : Fin (L + 1) => i < jstar),
          Bplus (ns i) (r i jstar)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hilt : i < jstar := (Finset.mem_filter.mp hi).2
        rw [hmin i hilt, Bplus_zero]
      have hfactor_ge : 1 ≤ 1 - Bminus (ns jstar) (r jstar jstar) := by
        have hb := Bminus_le_ind (ns jstar) (r jstar jstar) (hr jstar jstar)
        have hb0 : Bminus (ns jstar) (r jstar jstar) ≤ 0 := by simpa [hjstar_ne] using hb
        linarith
      have hsingle : (∏ i ∈ Finset.univ.filter (fun i : Fin (L + 1) => i < jstar),
            Bplus (ns i) (r i jstar)) * (1 - Bminus (ns jstar) (r jstar jstar))
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) => 0 < j.val),
            (∏ i ∈ Finset.univ.filter (fun i : Fin (L + 1) => i < j),
              Bplus (ns i) (r i j)) * (1 - Bminus (ns j) (r j j)) :=
        Finset.single_le_sum
          (f := fun j => (∏ i ∈ Finset.univ.filter (fun i : Fin (L + 1) => i < j),
            Bplus (ns i) (r i j)) * (1 - Bminus (ns j) (r j j)))
          (fun j _ => hterm_nonneg j) hjstar_mem
      have hB0_le : Bminus (ns i0) (r i0 i0) ≤ 1 := by
        have hb := Bminus_le_ind (ns i0) (r i0 i0) (hr i0 i0)
        split_ifs at hb <;> linarith
      rw [hprod1, one_mul] at hsingle
      linarith

end Erdos287.Scheme20CrossScale
