import Erdos287.Scheme15A3Bits

/-! One certificate per window. The four exterior exclusions use only
the cofactor numerator threshold. The middle row uses the residual bit set. -/
namespace Erdos287.Scheme15A3
open Finset Scheme4
set_option maxHeartbeats 400000
set_option maxRecDepth 24000

structure Witness where
  L : ℕ
  U : ℕ
  p : ℕ
  i : ℕ
  j : ℕ
  z : ℕ
  q : ℕ
  r : ℕ
  y : ℕ
  s : ℕ
  w : ℕ
  t : ℕ
  root : ℕ

def labels (a : Witness) := [a.p,a.q,a.r,a.s,a.t]

abbrev NoPair (a : Witness) : Prop :=
  (labels a).Nodup ∧ ∀ p ∈ labels a, ∀ q ∈ labels a, p ≠ 2*q-1

abbrev External (U y p : ℕ) : Prop :=
  p ∣ y ∧ 1 ≤ U/p ∧ BThreshold (U/p) < p

abbrev Edge (L U x y : ℕ) : Prop :=
  (x+1=y ∨ y+1=x) ∧ max x y ≤ L ∧ 1000*U ≤ 2718*(min x y-1)

abbrev Ready (a : Witness) : Prop :=
  NoPair a ∧
  (∀ p ∈ labels a, 1<p ∧ p < (a.root+1)^2 ∧ Nat.gcd p (Nat.factorial a.root)=1) ∧
  a.z+1 ≤ a.L ∧ External a.U a.z a.q ∧ External a.U (a.z+1) a.r ∧
  External a.U a.y a.s ∧ External a.U a.w a.t ∧
  Edge a.L a.U (a.i*a.p) a.y ∧ Edge a.L a.U (a.j*a.p) a.w ∧
  a.i ≠ a.j ∧ check a.p a.i a.j (a.z/a.p+1) (a.U/a.p) = true

variable {L U p x y : ℕ} {A : Finset ℕ}

theorem outside (h : IsExceptionalSet A) (hi : A.max' h.nonempty ≤ U)
    (hp : p.Prime) (e : External U y p) : y ∉ A := by
  have lim : U < (U/p+1)*p := by
    rw [mul_comm];exact Nat.lt_mul_div_succ U hp.pos
  exact fun g => prime_multiple_excluded h hp e.2.1 (hi.trans_lt lim) e.2.2 _ g e.1

theorem force (h : IsExceptionalSet A) (lo : L ≤ A.max' h.nonempty)
    (hi : A.max' h.nonempty ≤ U) (e : Edge L U x y) (n : y ∉ A) : x ∈ A := by
  obtain ⟨adj,r,lb⟩ := e
  have ml := (lt_div_iff₀' (Real.exp_pos 1)).mpr (Scheme3.min_transcendental_sandwich h).2
  have u : (A.max' h.nonempty:ℝ) ≤ U := by exact_mod_cast hi
  have l : 1000*(U:ℝ) ≤ 2718*↑(min x y - 1) := by exact_mod_cast lb
  have ep := Real.exp_pos 1
  have w : (A.max' h.nonempty:ℝ) / Real.exp 1 ≤ ↑(min x y - 1) := by
    rw [div_le_iff₀ ep]
    nlinarith only [u,l,mul_le_mul_of_nonneg_right
      (show 2718/1000 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (Nat.cast_nonneg (α:=ℝ) (min x y - 1))]
  have b : A.min' h.nonempty ≤ min x y := by
    have z := h.two_le _ (A.min'_mem h.nonempty)
    have t : (A.min' h.nonempty:ℝ) < ↑(min x y - 1) + (1:ℝ) := by linarith
    have k : A.min' h.nonempty < min x y - 1 + 1 := by exact_mod_cast t
    omega
  rcases adj with f | f
  · exact (h.gap_le_two x (by omega) (by omega)).resolve_right (by rwa [f])
  · rw [← f]
    exact (h.gap_le_two y (by omega) (by omega)).resolve_left n

theorem exclude (a : Witness) (r : Ready a) {M : ℕ} (lo : a.L ≤ M) (hi : M ≤ a.U) :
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
  refine sound hp.pos ij dp _ ((mem_cofactorSet hp.pos).mpr x) ((mem_cofactorSet hp.pos).mpr y)
    sub (prime_dvd_cofactorNumerator ?_ h.sum_inv_eq_one hp ?_)
  · exact fun n hn => lt_of_lt_of_le (by decide) (h.two_le n hn)
  · exact sub.trans (Icc_subset_Icc_left (Nat.succ_pos _))

end Erdos287.Scheme15A3
