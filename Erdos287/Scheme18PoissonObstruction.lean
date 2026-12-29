import Erdos287.Scheme17OuterCauchyMajorant
import Erdos287.Scheme18PoissonAP

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000

variable {Φ : ℝ → ℂ}

theorem progression_unit (ht : tsupport Φ ⊆ Set.Ioc 1 2) (ho : Φ (3/2) = 1) (Q : ℕ) :
    progression Φ (2/3) 1 Q = 1 := by
  let p : {m : ℤ // m ≡ 1 [ZMOD (Q:ℤ)]} := ⟨1,rfl⟩
  unfold progression
  rw [tsum_eq_single p]
  · simpa [p,div_div_eq_mul_div] using ho
  intro m hm
  by_contra t
  have u := ht (subset_closure (show ((m.val:ℝ)/(2/3)) ∈ Function.support Φ from t))
  have lo : (0:ℤ) < m.val := by exact_mod_cast (show (0:ℝ) < m.val by linarith [u.1])
  have hi : m.val < (2:ℤ) := by exact_mod_cast (show (m.val:ℝ) < 2 by linarith [u.2])
  exact hm (Subtype.ext (show m.val = 1 by omega))

theorem truncated_bound (Φ : ℝ → ℂ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) (H : ℕ) :
    ‖truncated Φ r x H‖ ≤ r * ((1+2*H) * ∫ v, ‖Φ v‖) := by
  rw [truncated,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  apply mul_le_mul_of_nonneg_left _ hr
  apply (norm_add_le _ _).trans
  rw [add_mul,one_mul]
  apply add_le_add (norm_integral_le_integral_norm _)
  have t (i : ℤ) : ‖term Φ r x i‖ ≤ ∫ v, ‖Φ v‖ := by
    rw [term,norm_mul,phase_norm,one_mul]
    apply fourier_bound
  unfold modes
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ ∈ range H, ((∫ v, ‖Φ v‖)+(∫ v, ‖Φ v‖)))
  · exact sum_le_sum fun _ _ => (norm_add_le _ _).trans (add_le_add (t _) (t _))
  rw [sum_const,nsmul_eq_mul,card_range]
  ring_nf
  exact le_rfl

/-- With M fixed and Q proportional to H, the only sampled point has weight one,
yet the truncated dual sum can be made uniformly small. -/
theorem tail_obstruction (ht : tsupport Φ ⊆ Set.Ioc 1 2) (ho : Φ (3/2) = 1)
    (k : ℕ) (C : ℝ) :
    ∃ Q H : ℕ, 1 ≤ Q ∧ 1 ≤ H ∧
      let r := (2/3:ℝ)/Q
      C * r / (r*H)^k < ‖progression Φ (2/3) 1 Q - truncated Φ r (1/Q) H‖ := by
  let I := ∫ v, ‖Φ v‖
  have nn : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨B,b⟩ := exists_nat_gt (4*I+1)
  have bp : 0 < (B:ℝ) := by linarith
  let v := (2/3:ℝ)/B
  obtain ⟨H,h⟩ := exists_nat_gt (2*(C*v/v^k)+1)
  let K := H+1
  have kp : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have kpos := zero_lt_one.trans_le kp
  refine ⟨B*K,K,Nat.mul_pos (Nat.cast_pos.mp bp) (by omega),by omega,?_⟩
  dsimp only
  have eq : (2/3:ℝ)/(↑(B*K:ℕ)) = v/K := by rw [Nat.cast_mul,←div_div]
  rw [eq,progression_unit ht ho,div_mul_cancel₀ _ kpos.ne']
  apply lt_of_lt_of_le (b:=1/2)
  · rw [←mul_div_assoc,div_right_comm,div_lt_iff₀ kpos]
    unfold K
    push_cast
    linarith
  have u := truncated_bound Φ (by unfold v;positivity : 0 ≤ v / K) (1/↑(B*K:ℕ)) K
  have small : v / K * ((1+2*K)*I) ≤ 1/2 := by
    apply le_trans (b:=v/K * ((3*K)*I))
    · have q : (1:ℝ)+2*K ≤ 3*K := by linarith
      unfold v;gcongr
    unfold v
    field_simp
    linarith
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_one]
  linarith [u.trans small]

theorem fixed_test_tail_obstruction (k : ℕ) (C : ℝ) :
    ∃ Q H : ℕ, 1 ≤ Q ∧ 1 ≤ H ∧
      let r := (2/3:ℝ)/Q
      C*r/(r*H)^k < ‖progression Scheme17Outer.test (2/3) 1 Q -
        truncated Scheme17Outer.test r (1/Q) H‖ := by
  obtain ⟨_,h⟩ := Scheme17Outer.fixed_smooth
  apply tail_obstruction h.2.1 _ k C
  unfold Scheme17Outer.test
  simp [Scheme17Outer.plateau_one (by norm_num : (3/2:ℝ) ∈ Set.Icc (6/5:ℝ) (9/5))]

end
end Erdos287.Scheme18Poisson

