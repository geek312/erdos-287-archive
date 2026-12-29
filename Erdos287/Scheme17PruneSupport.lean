import Erdos287.Scheme17PrePoissonPruning

namespace Erdos287.Scheme17Prune
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}

theorem hb_rough {i j : ℕ} (u : i < X)
    (keep : i ∉ cutSites X (roughCut X) (meshCut X j)) (on : hb X (i+1) ≠ 0) :
    ∀ p : ℕ, p.Prime → p ∣ i+1 → roughCut X < p := by
  rw [hb_eq u] at on
  obtain ⟨q,b,hq,hb,eq⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp on
  intro p hp hd
  have h := Nat.prime_iff.mpr hq
  have qp : p = q := (Nat.prime_dvd_prime_iff_eq hp h).mp
    (hp.dvd_of_dvd_pow (show p ∣ q^b by rw [eq];exact hd))
  subst p
  by_contra! hw
  apply keep
  refine mem_filter.mpr ⟨mem_range.mpr u,Or.inl (mem_image.mpr ⟨(q,b),
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h.pos,hw⟩,h⟩,
      mem_Icc.mpr ⟨hb,?_⟩⟩,eq⟩)⟩
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left h.two_le b).trans (eq.le.trans u))

/-- The coprimality condition is needed only on the actually retained indices. -/
theorem square_sites (a d : ℤ) {J D T : ℕ} (pos : 0 < D) (lt : D ≤ T)
    (A : Finset ℕ) (sub : A ⊆ range J)
    (forced : ∀ i ∈ A, ∃ l r s : ℕ, D < l ∧ l ≤ T ∧ l.Coprime d.natAbs ∧
        l ∣ r ∧ l ∣ s ∧ r*s ∣ (a+d*i).natAbs) :
    (A.card:ℝ) ≤ (J:ℝ)/D + T := by
  let U := (Ico D T).filter fun i => (i+1).Coprime d.natAbs
  let B := fun i => hits J ((i+1)^2) a d
  have cover : A ⊆ U.biUnion B := by
    intro i hi
    obtain ⟨l,r,s,x,y,c,hr,hs,h⟩ := forced i hi
    have t : l-1+1 = l := by omega
    exact mem_biUnion.mpr ⟨l-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by simpa [t]⟩,
      mem_filter.mpr ⟨sub hi,by rw [t];exact square_forced hr hs h⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  let f (i : ℕ) := (J:ℝ)*(1/((i:ℝ)+1)^2)+1
  apply le_trans (b:=∑ i ∈ U, f i)
  · apply sum_le_sum
    intro i hi
    apply (hits_le (by positivity) ((mem_filter.mp hi).2.pow_left 2)).trans
    unfold f;push_cast;rw [mul_one_div]
  apply (sum_le_sum_of_subset_of_nonneg (show U ⊆ Ico D T from filter_subset _ _)
    (fun _ _ _ => by unfold f;positivity)).trans
  unfold f
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
  have b : ((T-D:ℕ):ℝ) ≤ T := by exact_mod_cast Nat.sub_le _ _
  rw [← mul_one_div (J:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (inverse_tail pos lt) (by positivity)) b

theorem square_weighted (a d : ℤ) {J D T : ℕ} (pos : 0 < D) (lt : D ≤ T)
    (A : Finset ℕ) (sub : A ⊆ range J)
    (forced : ∀ i ∈ A, ∃ l r s : ℕ, D < l ∧ l ≤ T ∧ l.Coprime d.natAbs ∧
        l ∣ r ∧ l ∣ s ∧ r*s ∣ (a+d*i).natAbs)
    (w : ℕ → ℂ) :
    ‖∑ i ∈ A, w i‖^2 ≤ ((J:ℝ)/D + T) * ∑ i ∈ A, ‖w i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun i => ‖w i‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (square_sites a d pos lt A sub forced)
    (sum_nonneg fun _ _ => sq_nonneg _))


end
end Erdos287.Scheme17Prune

