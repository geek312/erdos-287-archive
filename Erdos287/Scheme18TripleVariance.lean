import Erdos287.Scheme18TripleCorrelation

namespace Erdos287.Scheme18Triple
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1450000
variable {p : ℕ} [Fact p.Prime]

theorem kl_zero_arg (a : ZMod p) :
    kl a 0 = (if a = 0 then (p:ℂ) else 0) - 1 := by
  calc
    _ = ∑ x ∈ (univ : Finset (ZMod p)).erase 0, ZMod.stdAddChar (x*a) := by
      unfold kl
      refine sum_bij (fun x _ => (x:ZMod p)) (fun x _ => mem_erase.mpr ⟨x.ne_zero,mem_univ _⟩)
        (fun _ _ _ _ h => Units.ext h) ?_ (fun x _ => by rw [zero_mul,add_zero,mul_comm])
      exact fun b hb => ⟨Units.mk0 b (mem_erase.mp hb).1,mem_univ _,rfl⟩
    _ = _ := by rw [sum_erase_eq_sub (mem_univ _),orthogonal];simp

theorem kl_gram (a c : ZMod p) :
    ∑ b, kl a b * conj (kl c b) = (if a = c then (p:ℂ)^2 else 0) - p := by
  have h := kl_correlation a c 0 1
  simp only [Units.val_one,one_mul,add_zero,mul_one,neg_zero,zero_mul,kl_zero_arg,sub_eq_zero] at h
  rw [h]
  split <;> ring

def mixture (W : ZMod p → ℂ) (b : ZMod p) := ∑ a, W a * kl a b

theorem kl_variance_complex (W : ZMod p → ℂ) :
    ∑ b, mixture W b * conj (mixture W b) =
      (p:ℂ)^2 * (∑ a, W a * conj (W a)) - (p:ℂ)*(∑ a, W a)*conj (∑ a, W a) := by
  unfold mixture
  simp_rw [map_sum,map_mul,sum_mul,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  have e (c b : ZMod p) : W a * kl a b * (conj (W c)*conj (kl c b)) =
      W a * conj (W c) * (kl a b * conj (kl c b)) := by ring
  simp_rw [e,←mul_sum,kl_gram,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq,if_pos (mem_univ _)]
  have t (i : ZMod p) : W a * conj (W i) * (p:ℂ) = (p:ℂ)*W a * conj (W i) := by ring
  simp_rw [t,←mul_sum]
  ring

theorem kl_variance (W : ZMod p → ℂ) :
    (∑ b, ‖mixture W b‖^2) + (p:ℝ)*‖∑ a, W a‖^2 = (p:ℝ)^2 * ∑ a, ‖W a‖^2 := by
  have e := kl_variance_complex W
  have t (x : ℂ) : x * conj x = ((‖x‖^2:ℝ):ℂ) := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [mul_assoc (p:ℂ) (∑ a, W a)] at e
  simp_rw [t] at e
  apply Complex.ofReal_injective
  push_cast at e ⊢
  exact eq_sub_iff_add_eq.mp e

end
end Erdos287.Scheme18Triple
