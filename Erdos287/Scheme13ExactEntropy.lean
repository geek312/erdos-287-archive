import Erdos287.Scheme13MovingLoss

/-! The iterated entropy estimate even permits any fixed positive
coefficient in front of the fourth iterated logarithm. -/
namespace Erdos287.Scheme13ExactEntropy
open Finset Filter Real Scheme12Packing Scheme13EntropyTheta Scheme13LongerCut
open Scheme13MovingGrid Scheme13MovingLoss
open Scheme13UnitSets (of_exceptional)
open scoped Classical
noncomputable section

variable {M : ℕ} {A : Finset ℕ}

def Estimate (M : ℕ) (r : ℝ) : Prop :=
  ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M →
    (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-r) ∧
    (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*r

theorem lower {r s : ℝ} (h : Estimate M s) (e : r ≤ s) : Estimate M r := by
  intro A ha hm
  obtain ⟨u,v⟩ := h A ha hm
  exact ⟨u.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left e _) (exp_pos _).le),
    v.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left e Scheme12SharpEntropy.gain.le) _)⟩

theorem finite_all (f : Data M) :
    ∀ A : Finset ℕ, ∀ h : Scheme13UnitSets.Representation A, A.max' h.nonempty = M →
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-quota M*size M) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*(quota M*size M) := by
  obtain ⟨yp,_,_,_,mp⟩ := f.basic_bounds
  obtain ⟨pp,_,pu,qp,gap⟩ := f.prices
  obtain ⟨sp,su,sm,big⟩ := f.scale
  have cp := sq_pos_of_pos pp
  have cu : price M ^ 2 < 1 := by nlinarith
  have lt : quota M < price M ^ 2 := sub_pos.mp (lt_of_lt_of_le (by positivity) gap)
  have h : price M^2 * quota M ≤ 1 :=
    mul_le_one₀ cu.le qp.le (lt.trans cu).le
  have small : 2 * price M ^ 2 * quota M * size M ≤ price M^2 - quota M := by
    linarith only [sm,gap,mul_le_mul_of_nonneg_right h sp.le]
  have amount := big.trans (mul_le_mul_of_nonneg_right gap (mul_pos mp sp).le)
  have prior : 1/4 ≤ 1 - 2*exp (-1) := by linarith only [bounds.2]
  have bulk : 1 ≤ (1-2*exp (-1))*(price M^2-quota M)*(M*size M) := by
    linarith only [mul_le_mul prior amount (by norm_num)
      Scheme12SharpEntropy.gain.le]
  obtain ⟨H,⟨hi,hl,hu,_⟩,hs⟩ := f.common_omissions
  intro A ha hm
  rw [← mul_assoc (1-2*exp (-1)) (quota M) (size M)]
  refine Scheme13UnitSets.all_weighted_loss qp lt cu sp su small
    ((by norm_num : (12:ℝ) ≤ 50).trans amount) bulk hi hl ?_ ha hm (hs A ha hm)
  linarith only [hu]

theorem finite (f : Data M) : Estimate M (quota M * size M) :=
  fun A h hm => finite_all f A (of_exceptional h) hm

theorem loss_bound (f : Data M) :
    (y M+z M-log (w M)-2*log (log (w M))-42)/x M ≤ quota M * size M := by
  obtain ⟨yp,_,xp,_⟩ := f.basic_bounds
  rw [size,← mul_div_assoc,div_le_div_iff_of_pos_right xp,quota,sub_mul,one_mul]
  have top : 12/y M * target M ≤ 24 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ yp]
    linarith only [f.target_high]
  unfold target at *
  linarith only [top]

theorem refined (f : Data M) :
    Estimate M ((y M+z M-log (w M)-2*log (log (w M))-42)/x M) := by
  exact lower (finite f) (loss_bound f)

theorem all_unit_fraction_bounds :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : Scheme13UnitSets.Representation A,
      A.max' h.nonempty = M →
      let x := log M
      let y := log x
      let z := log y
      let w := log z
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-(y+z-log w-2*log (log w)-42)/x) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*(y+z-log w-2*log (log w)-42)/x := by
  filter_upwards [available] with M h A ha hm
  obtain ⟨ua,uk⟩ := finite_all h A ha hm
  have l := loss_bound h
  have r := ua.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left l _) (exp_pos _).le)
  have s := uk.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left l Scheme12SharpEntropy.gain.le) _)
  simpa only [mul_div_assoc,w,z,y,x] using And.intro r s

theorem unconditional_iterated_entropy :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
      A.max' h.nonempty = M →
      let x := log M
      let y := log x
      let z := log y
      let w := log z
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-(y+z-log w-2*log (log w)-42)/x) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*(y+z-log w-2*log (log w)-42)/x := by
  filter_upwards [all_unit_fraction_bounds] with M h A ha hm
  exact h A (of_exceptional ha) hm

theorem previous : ∀ᶠ M : ℕ in atTop,
    Estimate M ((y M+z M-2*log (w M)-42)/x M) := by
  filter_upwards [available,(tendsto_log_atTop.comp wt).eventually (powers 1 2)]
    with M h hs
  change 2*log (log (w M))^1 ≤ log (w M) at hs
  rw [pow_one] at hs
  exact lower (refined h) (div_le_div_of_nonneg_right (by linarith only [hs])
    h.basic_bounds.2.2.1.le)

theorem unconditional_fifth_log_entropy :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
      A.max' h.nonempty = M →
      let x := log M
      let y := log x
      let z := log y
      let w := log z
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-(y+z-2*log w-42)/x) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*(y+z-2*log w-42)/x := by
  filter_upwards [previous] with M h A ha hm
  have q := h A ha hm
  simpa only [mul_div_assoc,w,z,y,x] using q

theorem unconditional_entropy_any_constant {C : ℝ} (hc : 0 < C) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
      A.max' h.nonempty = M →
      let x := log M
      let y := log x
      let z := log y
      let w := log z
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-(y+z-C*w)/x) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*(y+z-C*w)/x := by
  filter_upwards [available,previous,wt.eventually (powers 1 (4/C)),wt.eventually_ge_atTop (84/C)]
    with M h hp hs hb A ha hm
  change 84/C ≤ w M at hb
  change 4/C*(log (w M))^1 ≤ w M at hs
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hc] at hs
  have cost : 2*log (w M)+42 ≤ C*w M := by
    linarith only [hs,(div_le_iff₀ hc).mp hb]
  have q := lower hp (div_le_div_of_nonneg_right
    (show y M+z M-C*w M ≤ y M+z M-2*log (w M)-42 by linarith only [cost]) h.basic_bounds.2.2.1.le) A ha hm
  simpa only [mul_div_assoc,w,z,y,x] using q

theorem unconditional_exact_two_term_entropy :
    ∃ C > (0:ℝ), ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ hA : IsExceptionalSet A,
      A.max' hA.nonempty = M →
      let x := log M
      let y := log x
      let z := log y
      let w := log z
      (A.min' hA.nonempty:ℝ)/M ≤ exp (-1)*(1-(y+z-C*w)/x) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*(y+z-C*w)/x :=
  ⟨1,one_pos,unconditional_entropy_any_constant one_pos⟩

end
end Erdos287.Scheme13ExactEntropy
