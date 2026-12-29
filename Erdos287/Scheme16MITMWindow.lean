import Erdos287.Scheme16MITMSound

/-! Five-prime certificates using sorted half-rows. -/
namespace Erdos287.Scheme16MITM
open Finset Scheme4 Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 48000

abbrev Verified (a : Witness) : Prop :=
  NoPair a ∧
  (∀ p ∈ labels a, 1<p ∧ p < (a.root+1)^2 ∧ Nat.gcd p (Nat.factorial a.root)=1) ∧
  a.z+1 ≤ a.L ∧ External a.U a.z a.q ∧ External a.U (a.z+1) a.r ∧
  External a.U a.y a.s ∧ External a.U a.w a.t ∧
  Edge a.L a.U (a.i*a.p) a.y ∧ Edge a.L a.U (a.j*a.p) a.w ∧
  a.i ≠ a.j ∧ mitm a.p a.i a.j (a.z/a.p+1) (a.U/a.p) = true

/-- A positive upper-endpoint pattern for exactly one of two marks. -/
abbrev Individual (a : Witness) (i j : ℕ) (S : Finset ℕ) : Prop :=
  i ∈ S ∧ j ∉ S ∧ S ⊆ Icc (a.z/a.p+1) (a.U/a.p) ∧
    a.p ∣ cofactorNumerator (a.U/a.p) S

def Genuine (a : Witness) : Prop :=
  NoPair a ∧ (∃ S, Individual a a.i a.j S) ∧ (∃ S, Individual a a.j a.i S)

theorem rule_out (a : Witness) (r : Verified a) {M : ℕ} (lo : a.L ≤ M) (hi : M ≤ a.U) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,h,rfl⟩
  obtain ⟨_,g,b,q,r,s,t,i,j,ij,dp⟩ := r
  have pr (p : ℕ) (hp : p ∈ labels a) : p.Prime :=
    prime_check (g p hp).1 (g p hp).2.1 (g p hp).2.2
  have u := outside h hi (pr a.q (by simp [labels])) q
  have v := outside h hi (pr a.r (by simp [labels])) r
  have first : a.z < A.min' h.nonempty := by
    by_contra! f
    exact (h.gap_le_two a.z f (by omega)).elim u v
  have x := force h lo hi i (outside h hi (pr a.s (by simp [labels])) s)
  have y := force h lo hi j (outside h hi (pr a.t (by simp [labels])) t)
  have hp := pr a.p (by simp [labels])
  have sub : cofactorSet A a.p ⊆ Icc (a.z/a.p+1) (a.U/a.p) := by
    intro k hk
    have z := (mem_cofactorSet hp.pos).mp hk
    exact mem_Icc.mpr ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr (first.trans_le (A.min'_le _ z)),
      (Nat.le_div_iff_mul_le hp.pos).mpr ((A.le_max' _ z).trans hi)⟩
  refine mitm_sound hp.pos ij dp _ ((mem_cofactorSet hp.pos).mpr x) ((mem_cofactorSet hp.pos).mpr y)
    sub (prime_dvd_cofactorNumerator ?_ h.sum_inv_eq_one hp ?_)
  · exact fun n hn => lt_of_lt_of_le (by decide) (h.two_le n hn)
  · exact sub.trans (Icc_subset_Icc_left (Nat.succ_pos _))

end Erdos287.Scheme16MITM
