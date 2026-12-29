import Erdos287.Scheme16Shape

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion Scheme13EntropyTheta Scheme13UnitSets Scheme13PairObstruction Scheme16Census
noncomputable section
set_option maxHeartbeats 1600000

/-- A single set simultaneously realizes both lower bounds. There is
no restriction on the largest gap. -/
theorem unconditional_constructive_two_order_sharpness :
    ∀ᶠ M : ℕ in atTop, good M →
    ∃ (A : Finset ℕ) (h : Representation A), A.max' h.nonempty = M ∧ A ⊆ smooth M ∧
      exp (-1)*(1-(y M+z M+4*w M+10000)/x M) ≤ (A.min' h.nonempty:ℝ)/M ∧
      1-exp (-1)-(1-2*exp (-1))*((y M+z M+10000*w M)/x M) ≤ (A.card:ℝ)/M ∧
      ((missing A h.nonempty).card:ℝ) ≤ (pairs M).card + 3640*(M:ℝ)/log M := by
  filter_upwards [construct,scales,census,log_width] with M b s c l g
  obtain ⟨A,q⟩ := b g
  have h := q.rep s
  obtain ⟨i,j⟩ := q.sharp s c l h.nonempty
  exact ⟨A,h,q.maximum _,q.sub,i,j,q.gaps h.nonempty⟩

/-- A two-sided extremal statement with an error of order log₄ M / log M. -/
theorem two_order_entropy_sharpness :
    ∀ᶠ M : ℕ in atTop, good M →
    (∃ (A : Finset ℕ) (h : Representation A), A.max' h.nonempty = M ∧
      Sharp M A h.nonempty) ∧
    ∀ A : Finset ℕ, ∀ h : Representation A, A.max' h.nonempty = M →
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-(y M+z M-45*w M)/x M) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*((y M+z M-45*w M)/x M) := by
  filter_upwards [unconditional_constructive_two_order_sharpness,
    Scheme13ExactEntropy.all_unit_fraction_bounds,wt.eventually_gt_atTop 1,xt.eventually_gt_atTop 0]
    with M low high v xp g
  obtain ⟨A,h,m,_,i,j,_⟩ := low g
  refine ⟨⟨A,h,m,i,j⟩,?_⟩
  intro S r t
  obtain ⟨u,z'⟩ := high S r t
  have d : (y M+z M-45*w M)/x M ≤ (y M+z M-log (w M)-2*log (log (w M))-42)/x M := by
    apply div_le_div_of_nonneg_right _ xp.le
    linarith [log_le_sub_one_of_pos (log_pos v),log_le_sub_one_of_pos (zero_lt_one.trans v)]
  rw [mul_div_assoc] at z'
  exact ⟨u.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left d _) (exp_pos _).le),
    z'.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left d (show 0 ≤ 1-2*exp (-1) by linarith [exp_bounds.2])) _)⟩

end
end Erdos287.Scheme16
