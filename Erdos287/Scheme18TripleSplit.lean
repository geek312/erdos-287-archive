import Erdos287.Scheme17HBHybrid

namespace Erdos287.Scheme18Triple
open Finset Real Scheme17HB
noncomputable section
set_option maxHeartbeats 1100000

theorem subproduct_band (s : Finset ℕ) {T Z : ℝ} (tl : 1 ≤ T) (zl : 1 ≤ Z)
    (cap : ∀ p ∈ s, (p:ℝ) ≤ Z) (big : T ≤ ((∏ p ∈ s, p : ℕ):ℝ)) :
    ∃ u ⊆ s, T ≤ ((∏ p ∈ u, p : ℕ):ℝ) ∧ ((∏ p ∈ u, p : ℕ):ℝ) ≤ T*Z := by
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨∅,Subset.rfl,big,by simpa using one_le_mul_of_one_le_of_one_le tl zl⟩
  | @insert p s hp ih =>
      rw [prod_insert hp,Nat.cast_mul] at big
      by_cases b : T ≤ ((∏ i ∈ s, i : ℕ):ℝ)
      · obtain ⟨u,h,c,d⟩ := ih (fun i hi => cap i (mem_insert_of_mem hi)) b
        exact ⟨u,h.trans (subset_insert _ _),c,d⟩
      refine ⟨_,Subset.rfl,?_,?_⟩
      · rwa [prod_insert hp,Nat.cast_mul]
      rw [prod_insert hp,Nat.cast_mul,mul_comm (p:ℝ)]
      exact mul_le_mul (not_le.mp b).le (cap p (mem_insert_self _ _)) (by positivity) (by linarith)

def smooth (z n : ℕ) := n.primeFactors.filter fun p => ¬ z < p

theorem hybrid_smooth_band {x θ η ε : ℝ} {z m n : ℕ} (hx : 1 < x)
    (ht : 1/2 ≤ θ) (tu : θ ≤ 3/5) (ep : 0 ≤ ε) (ηp : 0 ≤ η) (hz : (z:ℝ) ≤ x^η)
    (a : Hybrid x θ (10/27) ε z m) (b : Hybrid x θ (10/27) ε z n)
    (sq : Squarefree (m.lcm n)) (lg : x^((1:ℝ)/2) < (m.lcm n:ℝ)) :
    ∃ u ⊆ smooth z (m.lcm n), ∃ v : ℕ, m.lcm n = (∏ p ∈ u, p)*v ∧
      x^(θ-1/2) ≤ ((∏ p ∈ u, p : ℕ):ℝ) ∧
      ((∏ p ∈ u, p : ℕ):ℝ) ≤ x^(θ-1/2+η) ∧ (v:ℝ) ≤ x^((1:ℝ)/2) := by
  have xp : 0 < x := by linarith
  let q := m.lcm n
  rcases hybrid_lcm hx.le ht (by norm_num) ep a b with h|⟨h,r⟩
  · exact (not_lt.mpr (h.trans (rpow_le_rpow_of_exponent_le hx.le (by linarith))) lg).elim
  have fac : rough z q * (∏ p ∈ smooth z q, p) = q :=
    (prod_filter_mul_prod_filter_not q.primeFactors (z < ·) (fun p => p)).trans
      (Nat.prod_primeFactors_of_squarefree sq)
  have lb : x^(θ-1/2) ≤ ((∏ p ∈ smooth z q, p : ℕ):ℝ) := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos xp ((10:ℝ)/27))
    rw [←rpow_add xp]
    apply (rpow_le_rpow_of_exponent_le hx.le (by linarith : (10:ℝ)/27+(θ-1/2) ≤ 1/2)).trans
    apply lg.le.trans
    conv_lhs => change (q:ℝ); rw [←fac,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right r (by positivity)
  have cap (p : ℕ) (hp : p ∈ smooth z q) : (p:ℝ) ≤ x^η :=
    (Nat.cast_le.mpr (le_of_not_gt (mem_filter.mp hp).2)).trans hz
  obtain ⟨u,s,l,y⟩ := subproduct_band _ (one_le_rpow hx.le (sub_nonneg.mpr ht))
    (one_le_rpow hx.le ηp) cap lb
  have dvd : (∏ p ∈ u, p) ∣ q :=
    (prod_dvd_prod_of_subset _ _ _ s).trans (Dvd.intro_left _ fac)
  obtain ⟨v,hv⟩ := dvd
  refine ⟨u,s,v,hv,l,by rwa [rpow_add xp],?_⟩
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos xp (θ-1/2))
  rw [←rpow_add xp,sub_add_cancel]
  apply le_trans (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg v))
  rw [←Nat.cast_mul,←hv]
  exact h

end
end Erdos287.Scheme18Triple
