import Erdos287.GroupedConstruction

/-! A finite interface for turning first and factorial second moment estimates
into the strict test on every window. All analytic estimates are hypotheses. -/

namespace Erdos287.Scheme5

open Finset

/-- Mass, first moment and the ordered within-group factorial moment.
No division by a possibly zero weight sum is used. -/
def ControlledMoments {G : ℕ} (μ β : ℝ) (T : Finset ℕ) (w : ℕ → ℝ)
    (S : ℕ → Fin G → ℕ) : Prop :=
  let W := ∑ n ∈ T, w n
  let J := ∑ n ∈ T, w n * ((∑ g, S n g : ℕ) : ℝ)
  let L := ∑ n ∈ T, w n * ((∑ g, S n g * (S n g - 1) : ℕ) : ℝ)
  0 < W ∧ μ * W ≤ J ∧ (G : ℝ) * W * L ≤ β * J ^ 2

theorem moment_surplus_of_controlled {G d : ℕ} (hG : 0 < G) {μ β : ℝ} (hμ : 0 < μ)
    (margin : (d : ℝ) * G + d * β * μ < G * μ)
    {T : Finset ℕ} {w : ℕ → ℝ} {S : ℕ → Fin G → ℕ}
    (hc : ControlledMoments μ β T w S) : MomentSurplus d T w S := by
  let W := ∑ n ∈ T, w n
  let J := ∑ n ∈ T, w n * ((∑ g, S n g : ℕ) : ℝ)
  let L := ∑ n ∈ T, w n * ((∑ g, S n g * (S n g - 1) : ℕ) : ℝ)
  change 0 < W ∧ μ * W ≤ J ∧ (G : ℝ) * W * L ≤ β * J ^ 2 at hc
  obtain ⟨hw, hj, hl⟩ := hc
  have pos : 0 < J := (mul_pos hμ hw).trans_le hj
  have diag := mul_le_mul_of_nonneg_right hj (show 0 ≤ (d : ℝ) * G * J by positivity)
  have off := mul_le_mul_of_nonneg_right hl (show 0 ≤ (d : ℝ) * μ by positivity)
  have gap := mul_lt_mul_of_pos_right margin (pow_pos pos 2)
  unfold MomentSurplus
  simp only [Nat.cast_add, mul_add, sum_add_distrib]
  rw [← mul_add]
  change J ^ 2 > (d : ℝ) * W * (J + L)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (G : ℝ) * μ by positivity)
  linarith only [diag, off, gap]

/-- Only a first moment lower bound and an off-diagonal upper bound remain.
The site array is ordered and every pair has the divisibility property. -/
def AnalyticInput (G d m : ℕ) (μ β : ℝ) : Prop :=
  ∀ F : GroupedConstellation G d m,
    (∀ g, StrictMono (F.site g)) →
    (∀ g h : Fin G, g.val < h.val → ∀ i j, F.site g i < F.site h j) →
    (∀ g h i j, F.site g i < F.site h j → (F.site h j - F.site g i) ∣ F.site g i) →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ sampleWindow N, 0 ≤ w n) ∧
      ControlledMoments μ β (sampleWindow N) w (primeCounts F)

theorem finite_of_analytic_input {G d m : ℕ} (hd : 0 < d) (hG : 2*d ≤ G)
    (hspan : 7 * (G - d) ≤ 19 * d) (hm : 0 < m) {μ β : ℝ} (hμ : 0 < μ)
    (margin : (d : ℝ) * G + d * β * μ < G * μ) (input : AnalyticInput G d m μ β) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨F, inside, across, dvd⟩ := exists_grouped_constellation G d m hm
  obtain ⟨N₀, estimates⟩ := input F inside across dvd
  apply finite_of_grouped_supply F hd hG hspan (N₀ := N₀)
  intro N hN
  obtain ⟨w, hw, hc⟩ := estimates N hN
  exact ⟨w, hw, moment_surplus_of_controlled (by omega) hμ margin hc⟩

/-- At b=11/20 the limiting upper constant 40/11 is below 91/25. -/
theorem finite_of_first_and_pair_moments_11 {m : ℕ} (hm : 0 < m)
    (input : AnalyticInput 11 3 m 500 (91/25)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite_of_analytic_input (by decide) (by decide) (by decide) hm (by norm_num)
    (by norm_num) input

theorem finite_of_first_and_pair_moments_26 {m : ℕ} (hm : 0 < m)
    (input : AnalyticInput 26 7 m 500 (91/25)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite_of_analytic_input (by decide) (by decide) (by decide) hm (by norm_num)
    (by norm_num) input

end Erdos287.Scheme5
