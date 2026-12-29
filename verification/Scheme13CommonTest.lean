import verification.Scheme13RowGram

/-! Changing the common continuous test, the site scores or the positive
row weights cannot lower the critical exponent in this moment argument. -/
namespace Erdos287.Scheme13CommonTest
open Finset Real Erdos287GapTheory.Maynard.Cube Scheme13WindowDual
open Scheme13BoxInner Scheme13RowGram
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {γ ι : Type} [Fintype γ] [Fintype ι]
variable {E b M δ : ℝ} {u w v x : γ → ℝ} {I : ℝ}

theorem aggregate (he : 0 ≤ E) (hb : 0 < b) (hi : 0 < I)
    (hw : ∀ g, 0 ≤ w g) (hv : ∀ g, 0 ≤ v g)
    (limit : ∀ S, Independent E x S → ∑ g ∈ S, w g ≤ M)
    (bound : ∀ g, 2/b*(u g)^2 ≤ I*(w g*v g))
    (pass : M*I*(∑ g, v g) < (∑ g, u g)^2) :
    2/(1+E) < b := by
  have W := weighted he x w limit
  have m : 0 ≤ M := by simpa using limit ∅ (by simp [Independent])
  have p : (∑ g, u g)^2 ≤ (∑ g, w g)*∑ g, (b/2*I*v g) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun g _ => hw g)
      (fun g _ => mul_nonneg (by positivity) (hv g))
    intro g _
    have q := bound g
    rw [div_mul_eq_mul_div,div_le_iff₀ hb] at q
    linarith only [q]
  rw [← mul_sum] at p
  have vs : 0 ≤ ∑ g, v g := sum_nonneg fun g _ => hv g
  rw [div_lt_iff₀ (by positivity : 0 < 1+E)]
  by_contra! bad
  have p₁ := mul_le_mul_of_nonneg_right W (show 0 ≤ b/2*I*∑ g, v g by positivity)
  have p₂ := mul_le_mul_of_nonneg_right bad (show 0 ≤ M*I*∑ g, v g by positivity)
  linarith only [p,p₁,p₂,pass]

theorem obstruction {f : V n → ℝ} (z : γ → ι → Fin n) (c : γ → ι → ℝ)
    (hf : Continuous f) (hi : 0 < dot δ f f) (hd : 0 < δ) (hu : 2*δ ≤ b)
    (he : 0 ≤ E) (hw : ∀ g, 0 < w g)
    (limit : ∀ S, Independent E x S → ∑ g ∈ S, w g ≤ M)
    (pass : M*dot δ f f*(∑ g, price δ f (z g) (c g) b / w g) <
      (∑ g, single δ f (z g) (c g))^2) : 2/(1+E) < b := by
  have hb : 0 < b := by linarith
  have q := fun g => price_lower (z g) (c g) hd hu hf hi
  refine aggregate he hb hi (fun g => (hw g).le) ?_ limit ?_ pass
  · intro g
    apply div_nonneg _ (hw g).le
    exact nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2/b*(single δ f (z g) (c g))^2).trans
      (q g)) hi
  · intro g
    rw [mul_div_cancel₀ _ (hw g).ne']
    exact q g

end
end Erdos287.Scheme13CommonTest
