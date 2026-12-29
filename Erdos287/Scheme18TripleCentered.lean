import Erdos287.Scheme18TripleVariance

namespace Erdos287.Scheme18Triple
open Finset
noncomputable section
set_option maxHeartbeats 1400000
variable {p : ℕ} [Fact p.Prime]

theorem kl_scale (a b t : ZMod p) (ht : t ≠ 0) : kl a (t*b) = kl (a*t) b := by
  let d := Units.mk0 t ht
  symm
  unfold kl
  refine sum_bij (fun x _ => d*x) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => mul_left_cancel h)
    (fun y _ => ⟨d⁻¹*y,mem_univ _,by group⟩) ?_
  intro x _
  rw [mul_inv_rev,Units.val_mul,Units.val_mul]
  have e : t * (↑(d⁻¹):ZMod p) = 1 := d.mul_inv
  have f : (d:ZMod p) = t := rfl
  rw [f,←mul_assoc a]
  congr 2
  calc
    _ = (t*(↑(d⁻¹):ZMod p)) * (b * (↑(x⁻¹):ZMod p)) := by rw [e,one_mul]
    _ = _ := by ring

def coefficients (f g h : ZMod p → ℂ) (w : ZMod p) :=
  ∑ u : (ZMod p)ˣ, ∑ r, ∑ s : ZMod p,
    if w = r*(s*(↑(u⁻¹):ZMod p)) ∧ s ≠ 0 then f u * (hat g r * hat h s) else 0

def constantMode (f g h : ZMod p → ℂ) :=
  ∑ u : (ZMod p)ˣ, ∑ r, ∑ s : ZMod p,
    if s = 0 then f u * (hat g r * hat h s * kl r 0) else 0

theorem triple_centered (f g h : ZMod p → ℂ) (b : ZMod p) :
    (p:ℂ)^2 * triple f g h b - constantMode f g h = mixture (coefficients f g h) b := by
  rw [triple_completion]
  unfold constantMode mixture coefficients
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm (s:=univ (α:=ZMod p)) (t:=univ (α:=(ZMod p)ˣ)),←sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [sum_comm]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  conv_rhs => rw [sum_comm]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  by_cases z : s = 0
  · subst s; simp only [zero_mul,if_true,sub_self,ne_eq,not_true_eq_false,and_false,if_false,sum_const_zero]
  have ne : s*(↑(u⁻¹):ZMod p) ≠ 0 := mul_ne_zero z (u⁻¹).ne_zero
  simp only [z,ne_eq,not_false_eq_true,and_true,if_false,sub_zero,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true]
  rw [show s*(b*(↑(u⁻¹):ZMod p)) = s*(↑(u⁻¹):ZMod p)*b by ring,kl_scale _ _ _ ne]
  ring

theorem triple_variance (f g h : ZMod p → ℂ) :
    (∑ b, ‖(p:ℂ)^2 * triple f g h b - constantMode f g h‖^2) +
    (p:ℝ)*‖∑ a, coefficients f g h a‖^2 = (p:ℝ)^2 * ∑ a, ‖coefficients f g h a‖^2 := by
  simp_rw [triple_centered]
  exact kl_variance _
end
end Erdos287.Scheme18Triple
