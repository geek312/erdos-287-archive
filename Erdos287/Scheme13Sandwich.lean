import Erdos287.Scheme13ExactEntropy
import Erdos287.Scheme13ExpThird
import Erdos287.Scheme13EndpointGap

/-! One onset for the variable-layout lower bounds and both
entropy bounds, with the refined real endpoint written explicitly. -/
namespace Erdos287.Scheme13Sandwich
open Filter Real Scheme13ExpThird Scheme13ExactEntropy Scheme13EndpointGap
open Scheme13EntropyTheta
noncomputable section

theorem unconditional_exact_sandwich (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
      A.max' h.nonempty = M →
      (1/3 - ε < (A.min' h.nonempty:ℝ)/M ∧ (A.min' h.nonempty:ℝ)/M ≤ necessary M) ∧
      (1/6 + exp 2/18 - ε < (A.card:ℝ)/M ∧
        (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*
          (y M+z M-log (w M)-2*log (log (w M))-42)/x M) := by
  filter_upwards [unconditional_asymptotic_lower_bounds ε hε,
    unconditional_iterated_entropy,mt.eventually_gt_atTop 0] with M l u mp A ha hm
  obtain ⟨l₁,l₂⟩ := l A ha hm
  obtain ⟨u₁,u₂⟩ := u A ha hm
  exact ⟨⟨(lt_div_iff₀ mp).mpr l₁,u₁⟩,⟨(lt_div_iff₀ mp).mpr l₂,u₂⟩⟩

theorem comparison_strip :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
      A.max' h.nonempty = M →
      (332/1000 < (A.min' h.nonempty:ℝ)/M ∧ (A.min' h.nonempty:ℝ)/M ≤ prescribed M) ∨
      (prescribed M < (A.min' h.nonempty:ℝ)/M ∧ (A.min' h.nonempty:ℝ)/M ≤ necessary M) := by
  filter_upwards [unconditional_exact_sandwich (1/1000) (by norm_num)] with M f A h hm
  obtain ⟨⟨l,u⟩,_⟩ := f A h hm
  rcases le_or_gt ((A.min' h.nonempty:ℝ)/M) (prescribed M) with e|e
  · exact Or.inl ⟨lt_trans (by norm_num) l,e⟩
  · exact Or.inr ⟨e,u⟩

end
end Erdos287.Scheme13Sandwich
