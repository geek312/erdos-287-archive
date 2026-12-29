import ChenTheorem.Lemma9.LinearSieve.Rosser
import ChenTheorem.Erdos287Inputs.RosserProduct

/-! The prime density input supplied by the Erdős 287 interval Mertens theorem. -/

open Finset Filter
open scoped Classical
namespace Chen.LinearSieve
noncomputable section

def primeDensity : ArithmeticFunction ℝ :=
  ⟨fun d => (Nat.totient d : ℝ)⁻¹, by simp⟩

@[simp] theorem primeDensity_apply (d : ℕ) :
    primeDensity d = (Nat.totient d : ℝ)⁻¹ := rfl

private theorem prime_value {p : ℕ} (hp : p.Prime) :
    primeDensity p = 1 / ((p : ℝ) - 1) := by
  simp [Nat.totient_prime hp, Nat.cast_sub hp.one_le, one_div]

theorem primeDensity_bounds {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    0 ≤ primeDensity p ∧ primeDensity p < 1 := by
  rw [prime_value hp]
  have h : (2 : ℝ) < p := by exact_mod_cast hodd
  exact ⟨div_nonneg (by norm_num) (by linarith), (div_lt_one₀ (by linarith)).mpr (by linarith)⟩

def sieveIntervalProduct (P : Finset ℕ) (w z : ℕ) : ℝ :=
  ∏ p ∈ P with w < p ∧ p ≤ z, (1 - primeDensity p)⁻¹

private theorem interval_le_inverse (w z : ℕ) (hw : 2 ≤ w) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    sieveIntervalProduct P w z ≤ (Erdos287RosserProduct.euler w z)⁻¹ := by
  let S := P.filter (fun p => w < p ∧ p ≤ z)
  let T := (Ioc w z).filter Nat.Prime
  have sub : S ⊆ T := by
    intro p hp
    obtain ⟨hpP, hpw, hpz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpw, hpz⟩, hP p hpP⟩
  have bounds (p : ℕ) (hp : p ∈ T) :
      0 ≤ primeDensity p ∧ primeDensity p < 1 := by
    obtain ⟨hI, hprime⟩ := mem_filter.mp hp
    exact primeDensity_bounds hprime (hw.trans_lt (mem_Ioc.mp hI).1)
  have hprod : (∏ p ∈ S, (1 - primeDensity p)⁻¹) ≤ ∏ p ∈ T, (1 - primeDensity p)⁻¹ :=
    prod_le_prod_of_subset_of_one_le sub
      (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (bounds p (sub hp)).2.le))
      (fun p hp _ => (one_le_inv₀ (sub_pos.mpr (bounds p hp).2)).mpr (by linarith [(bounds p hp).1]))
  apply hprod.trans_eq
  rw [prod_inv_distrib]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [prime_value (mem_filter.mp hp).2]

theorem sieveIntervalProduct_dimension_one :
    ∃ K : ℝ, 0 < K ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        sieveIntervalProduct P w z ≤ (1 + K / Real.log w) * (Real.log z / Real.log w) := by
  obtain ⟨C, hC, hbox⟩ := Erdos287RosserProduct.dimension_one
  let L := C + 4
  have hL : 0 < L := by dsimp [L]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨L * Real.exp (L / Real.log 2), mul_pos hL (Real.exp_pos _), ?_⟩
  intro w z hw hwz P hP _
  have hwr : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hzr : (2 : ℝ) ≤ z := by exact_mod_cast hw.trans hwz
  have lw : 0 < Real.log (w : ℝ) := Real.log_pos (by linarith)
  have lz : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
  have V : 0 < Erdos287RosserProduct.euler w z := by
    apply prod_pos
    intro p hp
    have hpr : (2 : ℝ) < p := by exact_mod_cast hw.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact sub_pos.mpr ((div_lt_one₀ (by linarith)).mpr (by linarith))
  have hsmall := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) lw
    (Real.log_le_self (Nat.cast_nonneg w))
  have logbox := (abs_le.mp (hbox w z hw hwz)).2
  have hlog : - Real.log (Erdos287RosserProduct.euler w z) ≤
      Real.log (Real.log z / Real.log w) + L / Real.log w := by
    dsimp [L]
    rw [add_div]
    linarith
  have h : (Erdos287RosserProduct.euler w z)⁻¹ ≤
      Real.log z / Real.log w * Real.exp (L / Real.log w) := by
    simpa [Real.exp_neg, Real.exp_add, Real.exp_log V, Real.exp_log (div_pos lz lw)] using
      Real.exp_le_exp.mpr hlog
  have x0 := div_nonneg hL.le lw.le
  have xle := div_le_div_of_nonneg_left hL.le hl2
    (Real.log_le_log (by norm_num) hwr)
  have ht := Real.add_one_le_exp (-(L / Real.log w))
  rw [Real.exp_neg] at ht
  have hstep := (le_div_iff₀ (Real.exp_pos (L / Real.log w))).mp
    (show -(L / Real.log w) + 1 ≤ 1 / Real.exp (L / Real.log w) by simpa [one_div] using ht)
  have hu := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr xle) x0
  have major : Real.exp (L / Real.log w) ≤ 1 + L * Real.exp (L / Real.log 2) / Real.log w := by
    rw [mul_div_right_comm]
    nlinarith only [hstep, hu]
  exact ((interval_le_inverse w z hw P hP).trans h).trans
    ((mul_le_mul_of_nonneg_left major (div_nonneg lz.le lw.le)).trans_eq (mul_comm _ _))

theorem eventually_sieveIntervalProduct_le (ε : ℝ) (hε : 0 < ε) :
    ∃ W : ℕ, 2 ≤ W ∧ ∀ w z : ℕ, W ≤ w → w ≤ z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        sieveIntervalProduct P w z ≤ (1 + ε) * (Real.log z / Real.log w) := by
  obtain ⟨K, hK, h⟩ := sieveIntervalProduct_dimension_one
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (K / ε)
  obtain ⟨W, hW⟩ := eventually_atTop.mp ht
  refine ⟨max W 2, le_max_right _ _, ?_⟩
  intro w z hw hwz P hP hodd
  have hw₂ : 2 ≤ w := (le_max_right _ _).trans hw
  have hwr : (2 : ℝ) ≤ w := by exact_mod_cast hw₂
  have hzr : (2 : ℝ) ≤ z := by exact_mod_cast hw₂.trans hwz
  have lw : 0 < Real.log (w : ℝ) := Real.log_pos (by linarith)
  have hk := (div_le_iff₀ hε).mp (hW w ((le_max_left _ _).trans hw))
  change K ≤ Real.log (w : ℝ) * ε at hk
  apply (h w z hw₂ hwz P hP hodd).trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Real.log_nonneg (by linarith)) lw.le)
  linarith [(div_le_iff₀ lw).mpr (show K ≤ ε * Real.log w by linarith)]

end
end Chen.LinearSieve
