import Erdos287.Scheme16MultiThreshold
import Erdos287.Scheme15BandOptions

/-! Simultaneous control for all lower endpoints up to the midpoint.
Required labels may occur at the upper endpoint. Auxiliary labels lie
strictly between the midpoint and the upper endpoint. -/
namespace Erdos287.Scheme16Multi
open Filter Real Finset Scheme15Band Scheme15Pin Scheme4 Scheme9Paths
noncomputable section
set_option maxHeartbeats 1700000

variable {M p a j : ℕ} {S : Finset ℕ}

theorem variable_site_iff (hp : p.Prime) :
    j ∈ Icc (a/p+1) (M/p) ↔ a < p*j ∧ p*j ≤ M := by
  rw [mem_Icc,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hp.pos,
    Nat.le_div_iff_mul_le hp.pos,mul_comm j p]

theorem variable_option_of_sum (hp : p.Prime)
    (ok : ∀ j ∈ S, a < p*j ∧ p*j ≤ M ∧ ¬p ∣ j)
    (zero : ∑ j ∈ S, (j:ZMod p)⁻¹ = 0) : S ∈ arithOptions a M p := by
  have : Fact p.Prime := ⟨hp⟩
  have sub : S ⊆ Icc (a/p+1) (M/p) := fun j hj =>
    (variable_site_iff hp).mpr ⟨(ok j hj).1,(ok j hj).2.1⟩
  refine arith_mem.mpr ⟨sub,?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  calc
    _ = (lcmUpTo (M/p) : ZMod p) * ∑ j ∈ S, (j:ZMod p)⁻¹ := by
      rw [cofactorNumerator,Nat.cast_sum,mul_sum]
      apply sum_congr rfl
      intro j hj
      have a := mem_Icc.mp (sub hj)
      have dv := (dvd_lcmUpTo ((Nat.succ_pos _).trans_le a.1) a.2).1
      have nz : (j:ZMod p) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff];exact (ok _ hj).2.2
      rw [← div_eq_mul_inv,eq_div_iff nz,← Nat.cast_mul,Nat.div_mul_cancel dv]
    _ = _ := by rw [zero,mul_zero]

def RowExtension (k a M p : ℕ) : Prop :=
  ∀ P Q : Finset ℕ, (P∪Q).card ≤ k → Disjoint P Q →
    (∀ j ∈ P, a < p*j ∧ p*j ≤ M) →
    ∃ S ∈ arithOptions a M p, P ⊆ S ∧ Disjoint S Q ∧
      (∀ j ∈ S \ P, M < 2*p*j ∧ p*j < M) ∧
      (∀ j ∈ S, a < p*j ∧ p*j ≤ M ∧ ¬p ∣ j) ∧ ∑ j ∈ S, (j:ZMod p)⁻¹ = 0

/-- For fixed k the onset may depend on k. The leading coefficient 1/4
is independent of the number and locations of the prescribed labels. -/
theorem unconditional_k_pin_top_half_cutoff (k : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ p : ℕ, p.Prime → M<p^2 → F₀ p/4 ≤ (M:ℝ)/p →
      ∀ a : ℕ, 2*a ≤ M → RowExtension k a M p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (free_fourth_cutoff (k:=k))
  filter_upwards [eventually_ge_atTop (N^2)] with M big p hp mp long a am P Q small disj inside
  have np : N ≤ p := by
    by_contra! h
    exact mp.not_ge ((Nat.pow_le_pow_left h.le 2).trans big)
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have wu : (M:ℝ)/p < p := by
    apply (div_lt_iff₀ pp).mpr
    exact_mod_cast (show M < p*p by simpa [sq] using mp)
  obtain ⟨R,loc,sum,out⟩ := hN p np hp _ long wu (P ∪ Q) small (-(∑ j ∈ P, (j:ZMod p)⁻¹))
  obtain ⟨dr,dq⟩ := disjoint_union_right.mp out
  have top (j) (hj : j ∈ R) : M < 2*p*j ∧ p*j < M := by
    obtain ⟨jl,ju⟩ := loc _ hj
    have lt := (div_lt_iff₀ pp).mp jl
    have hi := (lt_div_iff₀ pp).mp ju
    rw [mul_right_comm] at lt
    rw [mul_comm] at hi
    exact ⟨by exact_mod_cast lt,by exact_mod_cast hi⟩
  have ok (j) (hj : j ∈ P ∪ R) : a < p*j ∧ p*j ≤ M ∧ ¬p ∣ j := by
    have bounds : a < p*j ∧ p*j ≤ M := by
      rcases mem_union.mp hj with u|u
      · exact inside _ u
      obtain ⟨lo,hi⟩ := top _ u
      rw [mul_assoc] at lo
      exact ⟨by omega,hi.le⟩
    refine ⟨bounds.1,bounds.2,?_⟩
    intro dvd
    have jp : 0 < j := by by_contra! h; simp [show j=0 by omega] at bounds
    have h := (Nat.mul_le_mul_left p (Nat.le_of_dvd jp dvd)).trans bounds.2
    exact mp.not_ge (by simpa [sq] using h)
  have zero : ∑ j ∈ P ∪ R, (j:ZMod p)⁻¹ = 0 := by
    rw [sum_union dr.symm,sum,add_neg_cancel]
  refine ⟨P ∪ R,variable_option_of_sum hp ok zero,subset_union_left,
    disjoint_union_left.mpr ⟨disj,dq⟩,?_,ok,zero⟩
  intro j hj
  obtain ⟨h,hp'⟩ := mem_sdiff.mp hj
  exact top _ ((mem_union.mp h).resolve_left hp')

theorem simultaneous_three_endpoints (k : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ p : ℕ, p.Prime → M<p^2 → F₀ p/4 ≤ (M:ℝ)/p →
      RowExtension k (M/2) M p ∧ RowExtension k ⌊(M:ℝ)/exp 1⌋₊ M p ∧
      RowExtension k (M/3) M p := by
  filter_upwards [unconditional_k_pin_top_half_cutoff k] with M ok p hp mp long
  have t := ok p hp mp long
  refine ⟨t _ (by omega),t _ ?_,t _ (by omega)⟩
  have b : (M:ℝ)/exp 1 ≤ (M:ℝ)/2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [exp_one_gt_d9])
  have u := (Nat.floor_le (by positivity : 0 ≤ (M:ℝ)/exp 1)).trans b
  exact_mod_cast (show (2:ℝ)*↑⌊(M:ℝ)/exp 1⌋₊ ≤ M by linarith)

end
end Erdos287.Scheme16Multi
