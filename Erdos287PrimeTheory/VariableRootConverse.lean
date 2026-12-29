import Erdos287PrimeTheory.VariableRootBV

/-! Total variation and the exact strength of the unrestricted root hypothesis. -/
namespace Erdos287PrimeTheory.VariableRootBV
open Filter Finset
open scoped Classical
noncomputable section
variable {ι : Type*}

/-- Singleton labels with the sign of the discrepancy recover the full
absolute-value estimate. The labels must be allowed to vary with the endpoint. -/
theorem level_of_mixture [Nonempty ι] {θ : ℝ} (mix : MixtureLevel ι θ) :
    HasPrimeDistributionLevel θ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro β hβ ht A hA
  obtain ⟨C,hC,good⟩ := mix β hβ ht A hA
  refine ⟨C,hC,good.mono ?_⟩
  intro x hx a ha
  let S := Icc 1 ⌊x^β⌋₊
  let w (q : ℕ) : ℝ := if 0 ≤ error x q (a q) then 1 else -1
  have mass : ∀ q ∈ S, ∑ _j ∈ ({i} : Finset ι), |w q| ≤ 1 := by
    intro q _
    simp only [sum_singleton,w]
    split <;> norm_num
  have h := hx 1 (by decide) S (fun _ => {i}) (fun q _ => a q) (fun q _ => w q)
    (by intro q hq; simpa only [one_mul] using hq)
    (by intro q hq _ _; simpa only [one_mul] using ha q (mem_Icc.mp hq).1) mass
  have sign (q : ℕ) : w q * error x q (a q) = |error x q (a q)| := by
    unfold w
    split
    · rename_i hp
      rw [one_mul,abs_of_nonneg hp]
    · rename_i hp
      rw [neg_one_mul,abs_of_neg (lt_of_not_ge hp)]
  simp only [one_mul,sum_singleton,sign] at h
  exact (le_abs_self _).trans h

theorem mixture_iff_level [Nonempty ι] {θ : ℝ} :
    MixtureLevel ι θ ↔ HasPrimeDistributionLevel θ :=
  ⟨level_of_mixture,mixture_of_level⟩

/-- A fixed power of log in the mass is paid for by asking for B extra
logarithms in the mean estimate. This does not enlarge the modulus range. -/
theorem polylog_mixture_half {β : ℝ} (hβ : 0 < β) (ht : β < 1/2)
    (A B : ℕ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ F : ℕ, 0 < F → ∀ (S : Finset ℕ) (labels : ℕ → Finset ι)
        (r : ℕ → ι → ℕ) (w : ℕ → ι → ℝ),
      (∀ q ∈ S, F*q ∈ Icc 1 ⌊x^β⌋₊) →
      (∀ q ∈ S, ∀ i ∈ labels q, r q i < F*q ∧ (r q i).Coprime (F*q)) →
      (∀ q ∈ S, ∑ i ∈ labels q, |w q i| ≤ (Real.log x)^B) →
      |∑ q ∈ S, ∑ i ∈ labels q, w q i * error x (F*q) (r q i)| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,good⟩ := mixture_half (ι := ι) β hβ ht (A+B) (by omega)
  refine ⟨C,hC,?_⟩
  filter_upwards [good,eventually_gt_atTop (1:ℝ)] with x hx h1
  intro F hF S labels r w cut unit mass
  have pos : 0 < (Real.log x)^B := pow_pos (Real.log_pos h1) _
  have h := hx F hF S labels r (fun q i => w q i / (Real.log x)^B) cut unit (by
    intro q hq
    simp only [abs_div,abs_of_pos pos,← Finset.sum_div]
    exact (div_le_one pos).mpr (mass q hq))
  simp only [div_mul_eq_mul_div,← Finset.sum_div,abs_div,abs_of_pos pos] at h
  apply (div_le_div_iff_of_pos_right pos).mp
  rw [pow_add, ← div_div] at h
  exact h

end
end Erdos287PrimeTheory.VariableRootBV
