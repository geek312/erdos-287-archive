import Erdos287.Scheme14EntropyBudget

/-!
A sufficient entropy cutoff for passing from a finite count of adjacent
multiples to uniformly missing pairs. No distinctness of primes across
the different starts is required.
-/
namespace Erdos287.Scheme14Entropy
open Finset Real Filter Scheme14 Scheme13PairObstruction Scheme13UnitSets Scheme9Paths
open private excluded from Erdos287.Scheme12LongBands
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {M U K p n : ℕ} {c : ℝ} {S : Finset ℕ}

/-- Both endpoints have prime factors with small cofactors. -/
def Hit (U M z : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ z ∧ q ∣ z+1 ∧ M < 3*U*p ∧ M < 3*U*q

/-- The input count, before deleting the exceptional prime list. -/
def Witness (U K : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∃ Z : Finset ℕ, Size K c M Z.card ∧ Separated Z ∧
    ∀ z ∈ Z, (M:ℝ)/exp 1 < z ∧ z < M ∧ Hit U M z

private theorem charged_member (bound : ∀ n ∈ S, 0 < n ∧ n ≤ M)
    (hm : Scheme14.mass S = 1) (sm : (3*U)^2 < M) (up : 0 < U)
    (hn : n ∈ S) (hp : p.Prime) (hd : p ∣ n) (hl : M < 3*U*p) :
    n ∈ excluded M U := by
  have hsum : (∑ a ∈ S, (1:ℚ)/a) = 1 := by simpa [Scheme14.mass,one_div] using hm
  have t : 0 < 3*U := by positivity
  have hmp : M < p*(3*U) := by rw [mul_comm]; exact hl
  have lp : M/(3*U) < p := (Nat.div_lt_iff_lt_mul t).mpr hmp
  have he := entropy_of_hit bound hsum t sm hp lp hn hd
  have jlo : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (bound n hn).1 hd) hp.pos
  have jhi : n/p < 3*U := by
    rw [Nat.div_lt_iff_lt_mul hp.pos,mul_comm]
    exact (bound n hn).2.trans_lt hmp
  exact mem_image.mpr ⟨(p,n/p),mem_product.mpr ⟨he,mem_Icc.mpr ⟨jlo,jhi.le⟩⟩,
    Nat.div_mul_cancel hd⟩

/-- Additive form, retaining the actual logarithmic cost of the dimension. -/
theorem entropy_budget_replacement (hu : 2 ≤ U) (hc : 0 < c)
    (sm : (3*U)^2 < M) (ok : 12584120 * width U + overhead K c M ≤ log M)
    (w : Witness U K c M) : Pack K (c/2) M := by
  obtain ⟨Z,sz,sep,hit⟩ := w
  refine ⟨Z \ charge M U,?_,?_,?_⟩
  · have h := charge_cost hu (by omega) hc ok
    have a := (Nat.cast_le (α:=ℝ)).mpr
      (card_le_card_sdiff_add_card (s:=Z) (t:=charge M U))
    rw [Nat.cast_add] at a
    have b := mul_le_mul_of_nonneg_right a (pow_pos (loss_pos M) (17*K)).le
    unfold Size at sz ⊢
    linarith only [h,b,sz]
  · exact fun z hz ha => sep z (mem_sdiff.mp hz).1 (mem_sdiff.mp ha).1
  · intro z hz
    obtain ⟨hz,out⟩ := mem_sdiff.mp hz
    obtain ⟨l,u,p,q,pp,qp,d,e,f,g⟩ := hit z hz
    refine ⟨l,u,?_⟩
    intro S b hsum
    constructor
    · intro he
      exact out (mem_union_left _ (charged_member b hsum sm (by omega) he pp d f))
    · intro he
      have t := charged_member b hsum sm (by omega) he qp e g
      exact out (mem_union_right _ (mem_image.mpr ⟨z+1,t,by omega⟩))

/-- A closed sufficient threshold for the logarithm of the maximum. -/
theorem entropy_cutoff_replacement (hu : 2 ≤ U) (hc : 0 < c)
    (h : cutoff U K c ≤ log M) (w : Witness U K c M) : Pack K (c/2) M :=
  entropy_budget_replacement hu hc (budget hu h).1 (budget hu h).2 w

/-- Even one of the missing pairs falls within the required span. -/
theorem pack_excludes (hc : 0 < c) (mp : 0 < M) (pack : Pack K c M) :
    ¬ ExceptionalMax M := by
  obtain ⟨Z,sz,_,avoid⟩ := pack
  have pos : 0 < Z.card := by
    by_contra! le
    unfold Size at sz
    rw [Nat.eq_zero_of_le_zero le,Nat.cast_zero,zero_mul] at sz
    exact (mul_pos hc (Nat.cast_pos.mpr mp)).not_ge sz
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨l,u,absent⟩ := avoid z hz
  rintro ⟨A,ha,hm⟩
  have hr := of_exceptional ha
  have lower := hr.start hm
  rw [Real.exp_neg,inv_mul_eq_div] at lower
  have cast : (A.min' hr.nonempty:ℝ) < (z:ℝ)+1 := by linarith only [lower,l]
  have idx : A.min' hr.nonempty < z+1 := by exact_mod_cast cast
  have lo := Nat.le_of_lt_succ idx
  have bad := absent A (hr.bounds hm) (by simpa [Scheme14.mass,one_div] using hr.sum_inv_eq_one)
  exact (ha.gap_le_two z lo (u.trans_eq hm.symm)).elim bad.1 bad.2

theorem entropy_excludes (hu : 2 ≤ U) (hc : 0 < c)
    (h : cutoff U K c ≤ log M) (w : Witness U K c M) : ¬ ExceptionalMax M :=
  pack_excludes (half_pos hc) (Nat.zero_le _ |>.trans_lt (budget hu h).1)
    (entropy_cutoff_replacement hu hc h w)

end
end Erdos287.Scheme14Entropy
