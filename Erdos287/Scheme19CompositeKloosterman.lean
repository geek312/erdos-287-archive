import Erdos287.Scheme19IntervalCompletion

namespace Erdos287.Scheme19Completion
open Finset Scheme18Triple Real Scheme17HB
noncomputable section
set_option maxHeartbeats 1200000

theorem squarefree_hybrid_cut {x θ η ε : ℝ} {z m n : ℕ} (hx : 1 < x)
    (ht : 1/2 ≤ θ) (tu : θ ≤ 3/5) (ep : 0 ≤ ε) (ηp : 0 ≤ η) (hz : (z:ℝ) ≤ x^η)
    (a : Hybrid x θ (10/27) ε z m) (b : Hybrid x θ (10/27) ε z n)
    (sq : Squarefree (m.lcm n)) (lg : x^((1:ℝ)/2) < (m.lcm n:ℝ)) :
    ∃ u ⊆ smooth z (m.lcm n), ∃ v : ℕ, let s := ∏ p ∈ u, p
      m.lcm n = s*v ∧ s.Coprime v ∧ Squarefree s ∧ Squarefree v ∧
      x^(θ-1/2) ≤ (s:ℝ) ∧ (s:ℝ) ≤ x^(θ-1/2+η) ∧ (v:ℝ) ≤ x^((1:ℝ)/2) := by
  obtain ⟨u,s,v,h,l,y,r⟩ := hybrid_smooth_band hx ht tu ep ηp hz a b sq lg
  rw [h] at sq
  obtain ⟨c,p,q⟩ := Nat.squarefree_mul_iff.mp sq
  exact ⟨u,s,v,h,c,p,q,l,y,r⟩

variable {q : ℕ} [NeZero q]

theorem dilated_hat (h : ZMod q → ℂ) (r : ZMod q) (w : (ZMod q)ˣ) :
    ∑ b : ZMod q, h (b*(↑(w⁻¹):ZMod q))*ZMod.stdAddChar (-(r*b)) =
      hat h (r*(↑w:ZMod q)) := by
  rw [←Equiv.sum_comp w.mulRight]
  unfold hat
  apply sum_congr rfl
  intro b _
  change h (b*(↑w:ZMod q)*(↑(w⁻¹):ZMod q))*ZMod.stdAddChar (-(r*(b*(↑w:ZMod q)))) = _
  rw [mul_assoc b,Units.mul_inv,mul_one,mul_comm b,←mul_assoc]

theorem triple_hat (f g h : ZMod q → ℂ) (r : ZMod q) :
    hat (triple f g h) r = ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
      f u*g v*hat h (r*(↑(u*v):ZMod q)) := by
  rw [hat]
  unfold triple
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [←dilated_hat, mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_inv,Units.val_mul]
  simp only [mul_assoc]

theorem triple_total (f g h : ZMod q → ℂ) :
    ∑ b, triple f g h b =
    (∑ u : (ZMod q)ˣ, f u)*(∑ v : (ZMod q)ˣ, g v)*(∑ b, h b) := by
  have e := triple_hat f g h 0
  simp only [zero_mul,hat,neg_zero,AddChar.map_zero_eq_one,mul_one] at e
  rw [e]
  simp_rw [←sum_mul,←mul_sum]
  rw [←sum_mul]

theorem triple_interval_bound (f g h : ZMod q → ℂ) (L : ZMod q) (H : ℕ)
    {B : ℝ} (bp : 0 ≤ B) (modes : ∀ r : ZMod q, r ≠ 0 → ‖hat h r‖ ≤ B) :
    ‖segment (triple f g h) L H -
      (H:ℂ)/q*((∑ u : (ZMod q)ˣ, f u)*(∑ v : (ZMod q)ˣ, g v)*(∑ b, h b))‖ ≤
    ((∑ u : (ZMod q)ˣ, ‖f u‖)*(∑ v : (ZMod q)ˣ, ‖g v‖)*B)*(1+log q) := by
  rw [←triple_total]
  apply segment_bound _ _ _ (by positivity)
  intro r hr
  rw [triple_hat,sum_mul,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u _
  rw [mul_sum,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro v _
  rw [norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply modes
  intro z
  apply hr
  have l := congrArg (fun b => b*(↑((u*v)⁻¹):ZMod q)) z
  rwa [mul_assoc,Units.mul_inv,mul_one,zero_mul] at l

end
end Erdos287.Scheme19Completion
