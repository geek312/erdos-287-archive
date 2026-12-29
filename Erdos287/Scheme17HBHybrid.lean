import Erdos287.Scheme17SemiSmooth3Block

namespace Erdos287.Scheme17HB
open Finset Real
noncomputable section

def rough (z n : ℕ) := ∏ p ∈ n.primeFactors with z < p, p

theorem rough_mono {m n : ℕ} (z : ℕ) (d : m ∣ n) (hn : 0 < n) :
    rough z m ≤ rough z n := by
  unfold rough
  exact prod_le_prod_of_subset_of_one_le
    (filter_subset_filter _ (Nat.primeFactors_mono d hn.ne')) (by intros;omega)
    (fun i hi _ => by have := (mem_filter.mp hi).2;omega)

theorem rough_le {n : ℕ} (z : ℕ) (hn : 0 < n) : rough z n ≤ n :=
  Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd n))

theorem rough_lcm {m n : ℕ} (z : ℕ) (hm : 0 < m) (hn : 0 < n) :
    rough z (m.lcm n) ≤ rough z m * rough z n := by
  apply (rough_mono z (Nat.lcm_dvd_mul m n) (Nat.mul_pos hm hn)).trans
  let a := m.primeFactors.filter (z < ·)
  let b := n.primeFactors.filter (z < ·)
  have pos : 0 < ∏ p ∈ a ∩ b, p := prod_pos fun p hp => by
    have := (mem_filter.mp (mem_inter.mp hp).1).2; omega
  unfold rough
  rw [Nat.primeFactors_mul hm.ne' hn.ne', filter_union]
  exact (Nat.le_mul_of_pos_right _ pos).trans_eq prod_union_inter

def Hybrid (x θ r ε : ℝ) (z n : ℕ) : Prop :=
  0 < n ∧ ((n:ℝ) ≤ x^(1/4-ε) ∨
    ((n:ℝ) ≤ x^(θ/2) ∧ (rough z n:ℝ) ≤ x^(r-1/4)))

theorem hybrid_divisor {x θ r ε : ℝ} {z m n : ℕ} (h : Hybrid x θ r ε z n)
    (d : m ∣ n) : Hybrid x θ r ε z m := by
  have le : (m:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd h.1 d
  have rg : (rough z m:ℝ) ≤ rough z n := by exact_mod_cast rough_mono z d h.1
  refine ⟨Nat.pos_of_dvd_of_pos d h.1,?_⟩
  exact h.2.imp (le.trans ·) (fun a => ⟨le.trans a.1,rg.trans a.2⟩)

/-- Pairwise least common multiples land in the distribution support. -/
theorem hybrid_lcm {x θ r ε : ℝ} {z m n : ℕ} (hx : 1 ≤ x) (ht : 1/2 ≤ θ)
    (hr : r ≤ 1/2) (he : 0 ≤ ε)
    (a : Hybrid x θ r ε z m) (b : Hybrid x θ r ε z n) :
    (m.lcm n:ℝ) ≤ x^(1/2-2*ε) ∨
    ((m.lcm n:ℝ) ≤ x^θ ∧ (rough z (m.lcm n):ℝ) ≤ x^r) := by
  have lp : (m.lcm n:ℝ) ≤ (m:ℝ)*n := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos a.1 b.1) (Nat.lcm_dvd_mul m n)
  have rp : (rough z (m.lcm n):ℝ) ≤ (rough z m:ℝ)*rough z n := by
    exact_mod_cast rough_lcm z a.1 b.1
  have ar : (rough z m:ℝ) ≤ m := by exact_mod_cast rough_le z a.1
  have br : (rough z n:ℝ) ≤ n := by exact_mod_cast rough_le z b.1
  have prod {A B : ℝ} {u v y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
      (c : A ≤ x^u) (d : B ≤ x^v) (l : u+v ≤ y) : A*B ≤ x^y := by
    apply (mul_le_mul c d hb (ha.trans c)).trans
    rw [← rpow_add (by linarith : 0 < x)]
    exact rpow_le_rpow_of_exponent_le hx l
  rcases a.2 with h|⟨h,g⟩ <;> rcases b.2 with k|⟨k,j⟩
  · left; exact lp.trans (prod (by positivity) (by positivity) h k (by linarith))
  · right; exact ⟨lp.trans (prod (by positivity) (by positivity) h k (by linarith)),
      rp.trans (prod (by positivity) (by positivity) (ar.trans h) j (by linarith))⟩
  · right; exact ⟨lp.trans (prod (by positivity) (by positivity) h k (by linarith)),
      rp.trans (prod (by positivity) (by positivity) g (br.trans k) (by linarith))⟩
  · right; exact ⟨lp.trans (prod (by positivity) (by positivity) h k (by linarith)),
      rp.trans (prod (by positivity) (by positivity) g j (by linarith))⟩

end
end Erdos287.Scheme17HB
