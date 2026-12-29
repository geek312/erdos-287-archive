import Erdos287GapTheory.ProductTransfer
import Erdos287GapTheory.LocalModelBridge

namespace Erdos287GapTheory.AffineSieve.Transfer
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def atomBox (ι : Type*) [Fintype ι] [DecidableEq ι] (P : ℕ) (R : ℝ) :=
  Fintype.piFinset fun _ : ι => sieveAtoms P R

def logPoint (R : ℝ) (r : ι→ℕ) : Point ι := fun i => Real.log (r i)/Real.log R

theorem support_box {P : ℕ} {R : ℝ} {r : ι→ℕ} :
    r∈support ⌊R⌋₊ P ↔ r∈atomBox ι P R ∧
      Pairwise (fun i j => (r i).Coprime (r j)) ∧ (∏ i,r i)≤⌊R⌋₊ := by
  constructor
  · intro h
    obtain ⟨hr,hT,hc,hs⟩ := mem_filter.mp h
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_),supported_pairwise h,hT⟩
    have hi := dvd_prod_of_mem r (mem_univ i)
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hr i,hs.squarefree_of_dvd hi,hc.symm.of_dvd_right hi⟩
  · rintro ⟨h,hc,ht⟩
    have hi (i) := mem_filter.mp (Fintype.mem_piFinset.mp h i)
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (hi i).1),ht,
      (Nat.coprime_prod_right_iff.mpr (fun i _ => (hi i).2.2)).symm,
      squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij => Nat.coprime_iff_isRelPrime.mp (hc hij))
        (fun i _ => (hi i).2.1)⟩

theorem witness_cutoff {P : ℕ} {R : ℝ} (hR : 1<R) {r : ι→ℕ} (h : r∈atomBox ι P R)
    (hout : ¬(∏ i,r i)≤⌊R⌋₊) : testF (logPoint R r)=0 := by
  apply testF_outside
  have hn (i : ι) : 0<r i := (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp h i)).1).1
  have hpos : 0<R := zero_lt_one.trans hR
  have hl : Real.log R≤Real.log (∏ i,(r i:ℝ)) := by
    apply Real.log_le_log hpos
    have H : R < ((∏ i,r i : ℕ):ℝ) := lt_of_not_ge (fun he => hout ((Nat.le_floor_iff hpos.le).mpr he))
    simpa using H.le
  rw [Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hn i).ne')] at hl
  unfold slack logPoint
  rw [← sum_div]
  exact sub_nonpos.mpr ((one_le_div (Real.log_pos hR)).mpr hl)

/-- Extending the ordinary diagonal from the simplex to the atom box costs
only the probability of a collision. The product cutoff costs exactly zero. -/
theorem ordinary_diagonal_removal {k W d : ℕ} (hW : W≠0) (hd : 0<d) {R : ℝ} (hR : 1<R)
    {B : ℝ} (hB : 0≤B)
    (bounded : ∀ r∈atomBox (Fin k) (preMod W (d+1)) R, |phiI (logPoint R r)|≤B) :
    let P := preMod W (d+1)
    let term := fun r : Fin k→ℕ => phiI (logPoint R r)*(∏ i,atomProb P R (r i))
    |(∑ r∈atomBox (Fin k) P R,term r) - ∑ r∈support ⌊R⌋₊ P,term r| ≤
      B*((k*(k-1)/2:ℕ):ℝ)/d := by
  intro P term
  let S := (atomBox (Fin k) P R).filter fun r => Pairwise (fun i j => (r i).Coprime (r j))
  have sub : support (ι:=Fin k) ⌊R⌋₊ P ⊆ S := by
    intro r h
    obtain ⟨ha,hc,_⟩ := support_box.mp h
    exact mem_filter.mpr ⟨ha,hc⟩
  have eq : (∑ r∈support ⌊R⌋₊ P,term r)=∑ r∈S,term r := by
    apply sum_subset sub
    intro r hr hn
    obtain ⟨ha,hc⟩ := mem_filter.mp hr
    have hz := witness_cutoff hR ha (fun ht => hn (support_box.mpr ⟨ha,hc,ht⟩))
    simp [term,phiI,hz]
  rw [eq]
  have H := remove_pairwise hW hd hR.le (fun r : Fin k→ℕ => phiI (logPoint R r)) hB bounded
  rw [coordinate_pair_count] at H
  simpa only [mul_div_assoc,S,P,term,atomBox,Finset.sum_filter] using H

theorem secondSlot_injective (m : ι) : Function.Injective (secondSlot m) := by
  intro i j h
  by_cases hi : i=m <;> by_cases hj : j=m <;> simp_all [secondSlot]

/-- Both simplex cutoffs in a marginal product are free. Any remaining loss
from imposing the two tuple supports is contained in a single collision
event on the enlarged box. In particular the two free entries may agree. -/
theorem marginal_support_removal {κ : Type*} [Fintype κ] [LinearOrder κ]
    (e₁ e₂ : ι→κ) (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    {W d : ℕ} (hW : W≠0) (hd : 0<d) {R : ℝ} (hR : 1<R) {B : ℝ} (hB : 0≤B)
    (bounded : ∀ r∈atomBox κ (preMod W (d+1)) R,|phiJ e₁ e₂ (logPoint R r)|≤B) :
    let P := preMod W (d+1)
    let box := atomBox κ P R
    let good := fun r : κ→ℕ => (r ∘ e₁)∈support ⌊R⌋₊ P ∧ (r ∘ e₂)∈support ⌊R⌋₊ P
    let M := fun r : κ→ℕ => ∏ i,atomProb P R (r i)
    let term := fun r => phiJ e₁ e₂ (logPoint R r)*M r
    |(∑ r∈box,term r)-∑ r∈box.filter good,term r| ≤
       B*((((univ : Finset (κ×κ)).filter (fun v => v.1<v.2)).card:ℝ)/d) := by
  intro P box good M term
  have pos (r : κ→ℕ) : 0≤M r := prod_nonneg fun _ _ =>
    div_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  have vanish {r : κ→ℕ} (hr : r∈box) (hc : Pairwise (fun i j => (r i).Coprime (r j))) (hg : ¬good r) :
      phiJ e₁ e₂ (logPoint R r)=0 := by
    have factor (e : ι→κ) (he : Function.Injective e) (hs : r ∘ e ∉ support ⌊R⌋₊ P) :
        testF (pulled e (logPoint R r))=0 := by
      have ha : r ∘ e ∈ atomBox ι P R := Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hr (e i)
      apply witness_cutoff hR ha
      exact fun ht => hs (support_box.mpr ⟨ha,fun _ _ hij => hc (he.ne hij),ht⟩)
    by_cases h : (r ∘ e₁)∈support ⌊R⌋₊ P
    · exact mul_eq_zero_of_right _ (factor e₂ h₂ (fun hh => hg ⟨h,hh⟩))
    · exact mul_eq_zero_of_left (factor e₁ h₁ h) _
  have err : (∑ r∈box,term r)-∑ r∈box.filter good,term r =
      ∑ r∈box,if good r then 0 else term r := by
    rw [sum_filter,← sum_sub_distrib]
    apply sum_congr rfl; intro r _
    change term r - (if good r then term r else 0) = if good r then 0 else term r
    by_cases h : good r <;> simp [h]
  rw [err]
  apply (abs_sum_le_sum_abs _ _).trans
  have H := shared_prime_bound (ι:=κ) P hR.le hd (fun p hp hs => prime_dvd_preMod hp hW (Or.inr hs))
  apply le_trans _ (mul_le_mul_of_nonneg_left H hB)
  rw [mul_sum]
  apply sum_le_sum; intro r hr
  by_cases hc : Pairwise (fun i j => (r i).Coprime (r j))
  · rw [if_neg (not_not.mpr hc),mul_zero]
    by_cases hg : good r <;> simp [hg,term,vanish hr hc]
  · rw [if_pos hc]
    by_cases hg : good r
    · simpa [hg] using mul_nonneg hB (pos r)
    · rw [if_neg hg,abs_mul,abs_of_nonneg (pos r)]
      exact mul_le_mul_of_nonneg_right (bounded r hr) (pos r)

end
end Erdos287GapTheory.AffineSieve.Transfer
