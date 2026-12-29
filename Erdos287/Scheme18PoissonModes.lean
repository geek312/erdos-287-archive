import Erdos287.Scheme18PoissonDecay

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000

def modes (f : ℤ → ℂ) (H : ℕ) := ∑ n ∈ range H, (f (n+1) + f (-(n+1)))

theorem truncate_nat (f : ℕ → ℂ) {C : ℝ} {k H : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ H)
    (cp : 0 ≤ C) (bound : ∀ i : ℕ, ((i:ℝ)+1)^(k+1)*‖f i‖ ≤ C) :
    Summable f ∧ ‖(∑' i, f i) - ∑ i ∈ range H, f i‖ ≤ C/(H:ℝ)^k := by
  have u := tail_nat (f:=fun i => ‖f (i+H)‖) hk hp cp (fun _ => norm_nonneg _)
    (fun i => by simpa using bound (i+H))
  have v := (summable_nat_add_iff (f:=f) H).mp u.1.of_norm
  refine ⟨v,?_⟩
  rw [← v.sum_add_tsum_nat_add H, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm u.1).trans u.2

theorem truncate_int (f : ℤ → ℂ) {C : ℝ} {k H : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ H)
    (cp : 0 ≤ C) (bound : ∀ i : ℤ, |(i:ℝ)|^(k+1)*‖f i‖ ≤ C) :
    Summable f ∧ ‖(∑' i, f i) - f 0 - modes f H‖ ≤ 2*C/(H:ℝ)^k := by
  let p (i : ℕ) := f (i+1)
  let n (i : ℕ) := f (-(i+1))
  have bp := truncate_nat p hk hp cp (fun i => by
    simpa [p,abs_of_pos (show (0:ℝ) < i+1 by positivity)] using bound (i+1))
  have bn := truncate_nat n hk hp cp (fun i => by
    simpa only [n,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,abs_neg,abs_of_pos (show (0:ℝ) < i+1 by positivity)] using bound (-(i+1)))
  have u : Summable (fun i : ℕ => f i) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.cast_add,Nat.cast_one] using bp.1
  have v : Summable (fun i : ℕ => f (-i)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.cast_add,Nat.cast_one] using bn.1
  have s := summable_int_iff_summable_nat_and_neg.mpr ⟨u,v⟩
  refine ⟨s,?_⟩
  have eq : (∑' i : ℤ, f i) = f 0 + (∑' i, p i) + (∑' i, n i) := by
    rw [← tsum_nat_add_neg_add_one s,u.tsum_add bn.1,u.tsum_eq_zero_add]
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,p]
  rw [eq,modes,sum_add_distrib]
  change ‖f 0 + (∑' i, p i) + (∑' i, n i) - f 0 -
    ((∑ i ∈ range H, p i) + (∑ i ∈ range H, n i))‖ ≤ _
  rw [show ∀ a b c d e : ℂ, a+b+c-a-(d+e) = (b-d)+(c-e) by intros;ring]
  apply (norm_add_le _ _).trans
  rw [two_mul,add_div]
  exact add_le_add bp.2 bn.2

end
end Erdos287.Scheme18Poisson

