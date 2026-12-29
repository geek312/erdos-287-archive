import Erdos287PrimeTheory.EbadiVertical

namespace Erdos287PrimeTheory.Fusion
open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1500000

open Erdos287 Filter MeasureTheory Real
open scoped Topology

def normalized (g : ℕ → ℝ) (B n : ℕ) := g n * log n ^ B / n

theorem normalized_tends {g : ℕ → ℝ} (h : negligible g) (B : ℕ) :
    Tendsto (normalized g B) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [h B (ε/2) (by positivity),eventually_ge_atTop (2:ℕ)] with n u hn
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have lp : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1≤n by omega))
  rw [Real.dist_eq,sub_zero,normalized,abs_div,abs_mul,abs_of_pos p,abs_of_nonneg (pow_nonneg lp B)]
  exact lt_of_le_of_lt ((div_le_iff₀ p).mpr u) (by linarith)

def logMean (f : ℕ → ℝ) (N : ℕ) :=
  (∑ n ∈ range N, f n * (1/(n+1:ℝ))) / (∑ n ∈ range N, 1/(n+1:ℝ))

theorem log_mean_zero {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (logMean f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨k,hk⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h (ε/2) (by positivity))
  let w := fun n : ℕ => 1/(n+1:ℝ)
  let B := ∑ n ∈ range k, |f n| * w n
  have bn : 0 ≤ B := by dsimp [B,w]; positivity
  have r := Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (B/(ε/2)))
  filter_upwards [r] with N hN
  let D := ∑ i ∈ range N, w i
  change B/(ε/2) < D at hN
  have dp : 0<D := lt_of_le_of_lt (by positivity) hN
  have bd : B < D*(ε/2) := (div_lt_iff₀ (by positivity : 0<ε/2)).mp hN
  have u : (∑ n ∈ range N, if n < k then |f n| * w n else 0) ≤ B := by
    simp only [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (mem_filter.mp hn).2)
      (fun n _ _ => by unfold w; positivity)
  have v : |∑ n ∈ range N, f n * w n| ≤ B + ε/2*D := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (add_le_add_left u (ε/2*D))
    rw [show ε/2 * D = ∑ n ∈ range N, ε/2 * w n by unfold D;rw [mul_sum], ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    have wn : 0 ≤ w n := by unfold w; positivity
    rw [abs_mul,abs_of_nonneg wn]
    split
    next => linarith [mul_nonneg (half_pos ep).le wn]
    next hi =>
      have z := hk n (le_of_not_gt hi)
      rw [Real.dist_eq,sub_zero] at z
      linarith [mul_le_mul_of_nonneg_right z.le wn]
  rw [Real.dist_eq,sub_zero]
  change |(∑ n ∈ range N, f n * w n)/D| < ε
  rw [abs_div,abs_of_pos dp,div_lt_iff₀ dp]
  linarith

theorem parity_four_averages {S : ℕ → Finset ℕ} {c : ℝ} {C : ℕ → Cut} {L : ℕ → ℕ → ℝ}
    (v : Vertical c) (t : FourTests S c C L) (B : ℕ) :
    let g := rhoGap S c C L
    let f := normalized g B
    Tendsto f atTop (𝓝 0) ∧ ¬SmoothGain g ∧
    Tendsto (fun n : ℕ => (n⁻¹:ℝ) * ∑ i ∈ range n, f i) atTop (𝓝 0) ∧
    Tendsto (logMean f) atTop (𝓝 0) := by
  have a := parity_residual_small v t
  have b := normalized_tends a B
  exact ⟨b,no_smoothed_gap a,b.cesaro,log_mean_zero b⟩

end
end Erdos287PrimeTheory.Fusion
