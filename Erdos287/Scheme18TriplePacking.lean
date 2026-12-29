import Erdos287.Scheme14LogOptimized

namespace Erdos287.Scheme18Triple
open Filter Finset Real Scheme13Product Scheme13Conditional145 Scheme14 Scheme5
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

theorem strict_group_threshold {G d μ β b : ℝ} (g : 0 < G) (d0 : 0 < d)
    (mp : 0 < μ) (bp : 0 < b) (gap : d*G+d*β*μ < G*μ) (pair : 2/b < β) :
    2*d/G < b := by
  have lt : d*β < G :=
    lt_of_mul_lt_mul_right (by linarith [mul_pos d0 g] : d*β*μ < G*μ) mp.le
  apply (div_lt_iff₀ g).mpr
  linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ bp).mp pair) d0,mul_lt_mul_of_pos_left lt bp]

theorem pack_145_of_log (h : DistributionLog (145*2^400000000000) (673/1250) (1/500000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, Pack (145*2^400000000000) c M := by
  refine pack_of_split_log_at (d:=39) (b:=10767/20000) (δ:=1/1000001)
    (μ:=270000) (β:=929/250) (J:=10767) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ (h _)
  all_goals norm_num [floorLog,retained]
  linarith [exp_one_gt_d9]

def PowerPairs : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
    ∃ Z : Finset ℕ, (M:ℝ)^(1-ε) ≤ Z.card ∧ Separated Z ∧
    ∀ z ∈ Z, (M:ℝ)/exp 1 < z ∧ z < M ∧
      ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ n ≤ M) → mass S = 1 → z ∉ S ∧ z+1 ∉ S

theorem pack_to_power {K : ℕ} (hk : 0 < K)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, Pack K c M) : PowerPairs := by
  obtain ⟨c,cp,p⟩ := h
  intro ε ep
  filter_upwards [p,power_of_size hk cp ep] with M b y
  obtain ⟨Z,z,h⟩ := b
  exact ⟨Z,y _ z,h⟩

theorem dyadic_power_pairs {G r : ℕ} (hg : 0 < G)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, Pack (G*2^r) c M) : PowerPairs :=
  pack_to_power (Nat.mul_pos hg (pow_pos (by decide) _)) h

theorem power_pairs_145 (h : DistributionLog (145*2^400000000000) (673/1250) (1/500000)) :
    PowerPairs :=
  dyadic_power_pairs (by decide) (pack_145_of_log h)

theorem power_pairs_26 (h : DistributionLog (26*2^11343100) (27/50) (1/1600)) :
    PowerPairs :=
  dyadic_power_pairs (by decide)
    (pack_optimized_twenty_six_of_log h)
end
end Erdos287.Scheme18Triple
