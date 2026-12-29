import ChenTheorem.Lemma8.PrimePairAbel

/-! Reciprocal-prime Abel summation on intervals of logarithmic exponents. -/
open Finset Filter Real Set MeasureTheory
open scoped Classical Topology Interval

namespace Erdos287PrimeTheory.Pure47
noncomputable section

def exponent (X t : ℝ) := log t / log X

def primesBetween (X u v : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊X^u⌋₊ ⌊X^v⌋₊).filter Nat.Prime

theorem exponent_rpow {X : ℝ} (hX : 1 < X) (u : ℝ) : exponent X (X^u) = u := by
  rw [exponent,log_rpow (by linarith : 0<X)]
  field_simp [(log_pos hX).ne']

theorem exponent_mono {X : ℝ} (hX : 1 < X) {t s : ℝ} (ht : 0<t) (h : t ≤ s) :
    exponent X t ≤ exponent X s :=
  div_le_div_of_nonneg_right (log_le_log ht h) (log_pos hX).le

theorem mem_primesBetween {X u v : ℝ} (hX : 0 < X) {p : ℕ} :
    p ∈ primesBetween X u v ↔ X^u < p ∧ (p:ℝ) ≤ X^v ∧ p.Prime := by
  simp only [primesBetween,mem_filter,Finset.mem_Ioc,
    Nat.floor_lt (rpow_nonneg hX.le u),Nat.le_floor_iff (rpow_nonneg hX.le v)]
  tauto

/-- The Mertens error is uniform in both endpoints and in the weight. -/
theorem abel_log_weight {X u v ε C : ℝ}
    (hX : 1 < X) (hu : 0<u) (huv : u≤v) (hε : 0≤ε)
    (f d : ℝ → ℝ) (hd : ∀ t ∈ Set.Icc u v, HasDerivAt f (d t) t)
    (hc : ContinuousOn d (Set.Icc u v))
    (hsgn : (∀ t ∈ Set.Icc u v, 0≤d t) ∨ (∀ t ∈ Set.Icc u v, d t≤0))
    (hb : ∀ t ∈ Set.Icc u v, 0 ≤ f t ∧ f t ≤ C)
    (hE : ∀ t ∈ Set.Icc (X^u) (X^v), |Chen.primeReciprocalError t| ≤ ε) :
    (∑ p ∈ primesBetween X u v, f (exponent X p)*(p:ℝ)⁻¹) ≤
      (∫ t in u..v, f t / t) + 2 * ε * C := by
  let a := X^u
  let b := X^v
  let T := exponent X
  have hx : 0<X := by linarith
  have hL := log_pos hX
  have ha : 1<a := one_lt_rpow hX hu
  have hab : a≤b := rpow_le_rpow_of_exponent_le hX.le huv
  have hTa : T a = u := exponent_rpow hX u
  have hTb : T b = v := exponent_rpow hX v
  have hmap : MapsTo T (Set.Icc a b) (Set.Icc u v) := by
    intro x hx'
    exact ⟨hTa ▸ exponent_mono hX (by linarith : 0<a) hx'.1,
      hTb ▸ exponent_mono hX (by linarith [hx'.1] : 0<x) hx'.2⟩
  let D := fun t : ℝ => t⁻¹ / log X
  have hD : ∀ t ∈ Set.Icc a b, HasDerivAt T (D t) t := by
    intro t ht
    exact (hasDerivAt_log (by linarith [ht.1] : t≠0)).div_const _
  have hDc : ContinuousOn D (Set.Icc a b) :=
    (continuousOn_id (s:=Set.Icc a b) |>.inv₀ fun t ht => (by linarith [ht.1] : t≠0)).div_const _
  have hTc : ContinuousOn T (Set.Icc a b) := fun t ht => (hD t ht).continuousAt.continuousWithinAt
  let F := f ∘ T
  have hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (d (T t)*D t) t :=
    fun t ht => (hd _ (hmap ht)).comp t (hD t ht)
  have hc' : ContinuousOn (deriv F) (Set.Icc a b) :=
    ((hc.comp hTc hmap).mul hDc).congr fun t ht => (hF t ht).deriv
  have hI : IntegrableOn (deriv F) (Set.Icc a b) := hc'.integrableOn_Icc
  have hI' : IntegrableOn (deriv F) (Set.Ioc a b) := hI.mono_set Set.Ioc_subset_Icc_self
  have hP := Chen.integrableOn_deriv_mul_primeReciprocalError ha F hI
  have hFTC : (∫ t in Set.Ioc a b, deriv F t) = F b - F a := by
    rw [← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [Set.uIcc_of_le hab]
      intro t ht
      rw [(hF t ht).deriv]
      exact hF t ht
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hI
  have hFa := hb _ (hmap ⟨le_rfl,hab⟩)
  have hFb := hb _ (hmap ⟨hab,le_rfl⟩)
  have Dpos (t : ℝ) (ht : t ∈ Set.Ioc a b) : 0≤D t :=
    div_nonneg (inv_nonneg.mpr (by linarith [ht.1])) hL.le
  have herror : F b * Chen.primeReciprocalError b - F a * Chen.primeReciprocalError a -
      (∫ t in Set.Ioc a b, deriv F t * Chen.primeReciprocalError t) ≤ 2*ε*C := by
    rcases hsgn with H|H
    · have hs (t : ℝ) (ht : t ∈ Set.Ioc a b) : 0≤deriv F t := by
        have h := Set.Ioc_subset_Icc_self ht
        rw [(hF t h).deriv]
        exact mul_nonneg (H _ (hmap h)) (Dpos t ht)
      exact (Chen.abel_error_le_of_nonneg_deriv (f:=F) hab hε hE hFa.1 hFb.1 hs hI' hP hFTC).trans
        (mul_le_mul_of_nonneg_left hFb.2 (by positivity))
    · have hs (t : ℝ) (ht : t ∈ Set.Ioc a b) : deriv F t ≤ 0 := by
        have h := Set.Ioc_subset_Icc_self ht
        rw [(hF t h).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (H _ (hmap h)) (Dpos t ht)
      exact (Chen.abel_error_le_of_nonpos_deriv (f:=F) hab hε hE hFa.1 hFb.1 hs hI' hP hFTC).trans
        (mul_le_mul_of_nonneg_left hFa.2 (by positivity))
  have hf : ContinuousOn f (Set.Icc u v) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hkernel : ContinuousOn (fun t => f t/t) (Set.Icc u v) :=
    hf.div continuousOn_id
      (fun t ht => (hu.trans_le ht.1).ne')
  have hmain : (∫ t in Set.Ioc a b, F t/(t*log t)) = ∫ t in u..v, f t/t := by
    rw [← intervalIntegral.integral_of_le hab,← hTa,← hTb]
    have hsub := intervalIntegral.integral_comp_mul_deriv' (f:=T) (f':=D)
      (g:=fun t => f t/t) (Set.uIcc_of_le hab ▸ hD) (Set.uIcc_of_le hab ▸ hDc)
      (hkernel.mono (Set.uIcc_of_le hab ▸ hmap.image_subset))
    rw [← hsub]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : 0<t := by linarith [ht.1]
    have hlt := log_pos (ha.trans_le ht.1)
    dsimp [F,T,D,exponent,Function.comp_def]
    field_simp [hlt.ne',ht0.ne',hL.ne']
  have h := Chen.primeReciprocal_abel_decomposition_auto ha hab F
    (fun t ht => (hF t ht).differentiableAt) hI
  change (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, F p*(p:ℝ)⁻¹) ≤ _
  rw [h,hmain]
  linarith

end
end Erdos287PrimeTheory.Pure47
