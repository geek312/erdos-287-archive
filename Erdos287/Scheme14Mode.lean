import Erdos287.Scheme14ModeTaylor

/-! Low-frequency positivity at the mean and exponential decay by distance to integers. -/
namespace Erdos287.Scheme14Mode
open Real Finset Scheme14Fourier
noncomputable section

variable {ρ h ξ : ℝ} {U : Finset ℕ}

/-- Relative errors add when the comparison factors have the exact moduli. -/
theorem prod_deviation {ι : Type*} (s : Finset ι) (f : ι → ℂ) (e : ι → ℝ)
    (hf : ∀ i ∈ s, ‖f i - (‖f i‖:ℂ)‖ ≤ ‖f i‖ * e i) :
    ‖(∏ i ∈ s, f i) - ((∏ i ∈ s, ‖f i‖ : ℝ):ℂ)‖ ≤
      (∏ i ∈ s, ‖f i‖) * ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let P := ∏ j ∈ s, f j
    let R := ∏ j ∈ s, ‖f j‖
    have r : 0 ≤ R := prod_nonneg fun _ _ => norm_nonneg _
    have t : ‖P - (R:ℂ)‖ ≤ R * ∑ j ∈ s, e j :=
      ih (fun j hj => hf j (mem_insert_of_mem hj))
    have a := hf i (mem_insert_self i s)
    rw [prod_insert hi,prod_insert hi,sum_insert hi,Complex.ofReal_mul]
    change ‖f i * P - (‖f i‖:ℂ) * (R:ℂ)‖ ≤ ‖f i‖ * R * _
    rw [show f i * P - (‖f i‖:ℂ) * (R:ℂ) =
      f i * (P - (R:ℂ)) + (f i - (‖f i‖:ℂ)) * (R:ℂ) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r]
    refine (add_le_add (mul_le_mul_of_nonneg_left t (norm_nonneg _))
      (mul_le_mul_of_nonneg_right a r)).trans_eq ?_
    ring

theorem center_prod (U : Finset ℕ) (ρ h : ℝ) :
    (∏ n ∈ U, centered ρ (h/n)) =
      (∏ n ∈ U, factor ρ (h/n)) * phase (-h*(ρ * ∑ n ∈ U, (1:ℝ)/n)) := by
  unfold centered
  rw [prod_mul_distrib,phase_sum]
  congr 2
  rw [Finset.mul_sum,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem low (hp : 0 ≤ ρ) (hu : ρ ≤ 1) (hm : ξ = ρ * ∑ n ∈ U, (1:ℝ)/n)
    (ha : ∀ n ∈ U, |2 * Real.pi * (h/n)| ≤ 1)
    (hc : ρ * ∑ n ∈ U, |2 * Real.pi * (h/n)|^3 ≤ 1) :
    0 ≤ ((∏ n ∈ U, factor ρ (h/n)) * phase (-h*ξ)).re := by
  rw [hm,← center_prod]
  rw [Finset.mul_sum] at hc
  have b := prod_deviation U (fun n => centered ρ (h/n)) (fun n => ρ*|2*π*(h/n)|^3)
    (fun n hn => centered_error hp hu (ha n hn))
  have l := (Complex.abs_re_le_norm _).trans (b.trans
    (mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _) hc))
  rw [Complex.sub_re,Complex.ofReal_re] at l
  linarith only [(abs_le.mp l).1]

theorem cos_round (u : ℝ) : cos (2*π*u) ≤ 1-8*|u-round u|^2 := by
  have r : |2*π*(u-round u)| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_round u) Real.pi_pos.le]
  have c := Real.cos_le_one_sub_mul_cos_sq r
  have p : cos (2*π*(u-round u)) = cos (2*π*u) := by
    rw [mul_sub,mul_comm (2*π) ((round u:ℤ):ℝ),Real.cos_sub_int_mul_two_pi]
  rw [p] at c
  refine c.trans_eq ?_
  rw [sq_abs]
  field_simp
  ring

theorem factor_sq (ρ u : ℝ) :
    ‖factor ρ u‖^2 = 1 + 2*ρ*(1-ρ)*(cos (2*π*u)-1) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [factor,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im,phase,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  linarith only [congrArg (fun t : ℝ => ρ^2*t) (Real.sin_sq_add_cos_sq (2*π*u))]

theorem factor_decay (hp : 0 ≤ ρ) (hu : ρ ≤ 1) (u : ℝ) :
    ‖factor ρ u‖ ≤ Real.exp (-8*ρ*(1-ρ)*|u-round u|^2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [factor_sq,pow_two,← Real.exp_add]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left (cos_round u) (mul_nonneg hp (sub_nonneg.mpr hu))]

theorem high (hp : 0 ≤ ρ) (hu : ρ ≤ 1) (h ξ : ℝ) (U : Finset ℕ) :
    ‖(∏ n ∈ U, factor ρ (h/n)) * phase (-h*ξ)‖ ≤
      Real.exp (-8*ρ*(1-ρ)*(∑ n ∈ U, |h/n - round (h/n)|^2)) := by
  rw [norm_mul,phase_norm,mul_one,norm_prod,Finset.mul_sum,Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => factor_decay hp hu _

end
end Erdos287.Scheme14Mode
