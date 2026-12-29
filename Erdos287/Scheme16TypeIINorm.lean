import Erdos287.Scheme16TypeIISame
namespace Erdos287.Scheme16TypeII
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 500000

/-- Type II squared coefficient norm on one block of fixed sign and
orientation. All extra restrictions may be imposed by thinning S. -/
theorem typeII_discrete_L2_norm {A r V H T : ℕ} {C : ℝ} {S : Finset Entry}
    (P : Packet) (ha : 0 < A) (hr : 0 < r) (vp : 0 < V) (hp : 0 < H) (tp : 0 < T)
    (th : T*H ≤ V) (rows : ∀ x ∈ S, Off V H T x) (lower : ∀ x ∈ S, H ≤ 2*x.n)
    (dom : Dominates P S A r C) :
    normSq P ≤ 16 * C^2 * (V:ℝ)^2 * (H:ℝ)^2 * (1 + Real.log V)^38 := by
  refine (squared P hr rows dom).trans ?_
  have a := same_sum ha hr vp hp tp th rows
  have b := (diff_sum ha hr vp rows lower).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (log_ge vp) (by decide : 32 ≤ 38))
      (by positivity))
  have c := add_le_add a b
  have split := sum_filter_add_sum_filter_not S (fun x => x.n = x.m) (charge A r S)
  have c := split.symm.trans_le c
  exact (mul_le_mul_of_nonneg_left c (sq_nonneg C)).trans_eq (by ring)

end
end Erdos287.Scheme16TypeII
