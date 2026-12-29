import Erdos287.Scheme18MassTax
import Erdos287.Scheme15BandConflict

namespace Erdos287.Scheme18Global
open Finset Scheme14Cycles Scheme15Pin Scheme4
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

open Scheme15Band Scheme13Subpower Scheme13EntropyTheta
variable {L M q : ℕ} {A B Q : Finset ℕ} {pins : ℕ → Finset ℕ}
    {a : ℕ → Finset (Finset ℕ)}

theorem entropy_endpoint {E : Type*} (rows : E → Finset ℕ) (site : E → ℕ → ℕ)
    (D : Finset E) (a : ℕ → Finset (Finset ℕ)) (L M q : ℕ) :
    maxScore rows site (fun _ => 0) D L M 1 a q = -minCost L M a q := by
  unfold maxScore minCost
  split
  next h =>
    simp only [sum_const_zero,one_mul,zero_sub]
    apply le_antisymm
    · exact sup'_le _ _ (fun U u => neg_le_neg (inf'_le _ u))
    obtain ⟨U,u,eq⟩ := exists_mem_eq_inf' h (cost L M q)
    rw [eq]
    exact le_sup' (fun V => -cost L M q V) u
  next => simp

/-- A low omission certificate must avoid all rows already charged. -/
theorem low_mass_witness (high : HighPrimes Q M)
    (missed : B ⊆ Ioc L M \ A) (disjoint : ∀ n ∈ B, ∀ p ∈ Q, ¬p ∣ n) :
    reciprocalMass B ≤ reciprocalMass (lowSites L M A Q) := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro n hn
  refine mem_sdiff.mpr ⟨missed hn,?_⟩
  intro h
  obtain ⟨p,ph,hp⟩ := mem_biUnion.mp h
  exact disjoint n hn p ph ((missing_iff (high p ph).1.pos).mp hp).2

theorem entropy_mass_budget (high : HighPrimes Q M)
    (ok : IsExceptionalSet A) (hm : A.max' ok.nonempty = M) (hl : L < A.min' ok.nonempty)
    (admissible : ∀ q ∈ Q, cofactorSet A q ∈ a q)
    {Rlow : ℝ} (budget : Rlow ≤ reciprocalMass (lowSites L M A Q)) :
    1 + Rlow + (∑ q ∈ Q, minCost L M a q) ≤ reciprocalMass (Ioc L M) := by
  have h := sum_le_sum (s:=Q) (fun p hp => minCost_le L M (admissible p hp))
  rw [mass_split_exceptional high ok hm hl] at h
  linarith

def pinnedBand (L M : ℕ) (pins : ℕ → Finset ℕ) (Q : Finset ℕ) :=
  Q.filter fun p : ℕ => (M:ℝ)/F₀ M < p ∧ (p:ℝ) ≤ (M:ℝ)/threshold M ∧
    (pins p).Nonempty ∧ fullResidue L M p ≠ 0

/-- Two bounds in one. The first is exact up to the row minima. The second
counts a second charge if a single omission could not correct the residue. -/
theorem aggregate_pinned_mass (high : HighPrimes Q M) (ok : IsExceptionalSet A)
    (hm : A.max' ok.nonempty = M) (hl : L < A.min' ok.nonempty)
    (forced : ∀ q ∈ Q, pins q ⊆ cofactorSet A q)
    {Rlow : ℝ} (budget : Rlow ≤ reciprocalMass (lowSites L M A Q)) :
    let F := pinnedBand L M pins Q
    let a := prune (arithOptions L M) pins
    (1 + Rlow + (∑ q ∈ Q, minCost L M a q) ≤ reciprocalMass (Ioc L M)) ∧
    (F.card:ℝ)/M ≤ (∑ q ∈ F, (mandatoryCount L M pins q:ℝ))/M ∧
    (∑ q ∈ F, (mandatoryCount L M pins q:ℝ))/M ≤ ∑ q ∈ Q, minCost L M a q := by
  intro F a
  have ha : ∀ q ∈ Q, cofactorSet A q ∈ a q :=
    fun q u => mem_filter.mpr ⟨arith_selected ok hm hl (high q u).1,forced q u⟩
  refine ⟨entropy_mass_budget high ok hm hl ha budget,?_,?_⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have n := sum_le_sum (s:=F) fun q _ => (mandatory_count_bounds L M pins q).1
    exact_mod_cast (show F.card ≤ ∑ q ∈ F, mandatoryCount L M pins q by simpa using n)
  rw [sum_div]
  apply le_trans (b := ∑ q ∈ F, minCost L M a q)
  · apply sum_le_sum
    intro q u
    obtain ⟨z,_,_,b,c⟩ := mem_filter.mp u
    exact (pinned_row_mass_tax (high q z).1 (high q z).2 c b ⟨_,ha q z⟩).2.2.2
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro q u _
  have ne : (a q).Nonempty := ⟨_,ha q u⟩
  rw [minCost,dif_pos ne]
  exact le_inf' _ _ (fun U _ => cost_nonneg _ _ _ U)

theorem aggregate_entropy_pins (high : HighPrimes Q M) (ok : IsExceptionalSet A)
    (hm : A.max' ok.nonempty = M) (hl : L < A.min' ok.nonempty)
    {t : ℕ} (ht : 0 < t) (small : t^2 < M)
    (forced : ∀ p ∈ Q, ∀ j ∈ pins p, EntropyPin M t p j)
    (missed : B ⊆ Ioc L M \ A) (disjoint : ∀ n ∈ B, ∀ p ∈ Q, ¬p ∣ n) :
    1 + reciprocalMass B + ((pinnedBand L M pins Q).card:ℝ)/M ≤
      reciprocalMass (Ioc L M) := by
  have subset : ∀ q ∈ Q, pins q ⊆ cofactorSet A q := fun q u _ v =>
    entropy_pin ok hm ht small (high q u).1.pos (forced q u _ v)
  obtain ⟨x,y,z⟩ := aggregate_pinned_mass high ok hm hl subset
    (low_mass_witness high missed disjoint)
  exact (add_le_add_right (y.trans z) _).trans x

end
end Erdos287.Scheme18Global

