import Erdos287.Scheme14LogRoot
import Erdos287.Scheme14OptimizedTwentySix

/-! The optimized test needs a single fixed exponent. -/
namespace Erdos287.Scheme14
open Filter Real Scheme13Product Scheme13VariableTest Scheme13ContractedBridge
open Scheme13FactorApplication Scheme13EndpointAssumption Scheme13Spacing
open Scheme13Conditional145 Scheme13TestWitness
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000

variable {G d m a r J : ℕ} {b δ μ β θ α : ℝ}

/-- Keep the same mapped test in the analytic input, moment surplus and
fourth-moment bound. This step applies for any tilt satisfying the two tests. -/
theorem abundant_of_mapped_log_at
    (hd : 0 < d) (hg : 2*d ≤ G) (mp : 0 < m)
    (hb : 0 < b) (hδ : 0 < δ) (hc : δ ≤ b/3) (hu : 2*δ < 1/2)
    (ht : b < θ) (ht' : θ ≤ 1) (hj : b ≤ (θ-b)*J) (ha : 2*δ ≤ α) (ha' : α ≤ 1)
    (hm : 0 < μ) (hβ : 0 ≤ β) (gap : (d:ℝ)*G+d*β*μ < G*μ)
    (hk : 2 ≤ G*m) (hw : 1 < breadth (G*m) a) (pass : Pass (G*m) a b δ μ β)
    (dsp : DistributionLogAt (G*m) θ α
      (Scheme13RootLimit.Saving (G*m) J + 2)) : Abundant G d m := by
  intro A hpos hinj s
  have hS := ceiling_bound hw
  have hs := (zero_lt_one.trans hw).trans_le hS
  obtain ⟨n,strict⟩ := smooth_strict hs pass
  have hh : breadth (G*m) a-1 ≤ 1/(δ/ceiling (G*m) a) := by
    rw [one_div,inv_div]
    exact (sub_le_self _ zero_le_one).trans (hS.trans (le_div_self hs.le hδ (by linarith)))
  obtain ⟨k,hk'⟩ : ∃ k, G*m=k+2 := ⟨G*m-2,by omega⟩
  have v := layout_log_at hk hpos hinj ha' J dsp k hk'
  rw [hk'] at hs hh strict
  have t := test_mapped (K:=k+2) (W:=breadth (k+2) a) (n:=n) hδ hs
  refine frequent_of_upper hd hg mp hm hβ gap (by rw [hk']; exact strict)
    (indexing hk') hpos hinj t hδ hu (mapped_I hδ hs hh)
    (mapped_J hδ hs hh) (mapped_C hδ hs hh) ?_
  intro g i j ne
  exact required_pair (indexing hk') hpos hinj t hδ hb hc ht ht' hj ha v g ne

/-- The arithmetic certificate for the tilt 40 test allows any dyadic row size. -/
theorem pack_of_split_log_at
    (hd : 0 < d) (hg : 2*d ≤ G) (hG : 11 ≤ G)
    (geom : (G:ℝ) < (1+exp 1)*d) (hb : 0 < b) (hδ : 0 < δ)
    (hc : δ ≤ b/3) (hu : 2*δ < 1/2) (ht : b < θ) (ht' : θ ≤ 1)
    (hj : b ≤ (θ-b)*J) (ha : 2*δ ≤ α) (ha' : α ≤ 1)
    (hm : 0 < μ) (hβ : 0 < β) (gap : (d:ℝ)*G+d*β*μ < G*μ)
    (hl : 2 ≤ floorLog r) (first : μ < retained 40 * (δ * (floorLog r-11/10)))
    (pair : 2/b < β*(retained 40)^2) (dsp : DistributionLogAt (G*2^r) θ α
      (Scheme13RootLimit.Saving (G*2^r) J + 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, Pack (G*2^r) c M := by
  have hk := Scheme13GroupFiniteness.size (r:=r) rfl (show 5 ≤ G by omega)
  have lo : floorLog r ≤ log (breadth (G*2^r) 40) := log40 hG
  have a : 0 < retained 40 := retained_pos (by decide)
  have step := first.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_right lo _) hδ.le) a.le)
  have pass := product_pass (by decide : 0 < 40) hk (hl.trans lo) hδ hb hm hβ step pair
  have hw : 1 < breadth (G*2^r) 40 :=
    (log_pos_iff (by unfold breadth; positivity)).mp (lt_of_lt_of_le (by norm_num) (hl.trans lo))
  have mp : 0 < (2:ℕ)^r := pow_pos (by decide) _
  exact pack_of_abundant (by omega) geom mp (abundant_of_mapped_log_at hd hg mp
    hb hδ hc hu ht ht' hj ha ha' hm hβ.le gap hk hw pass dsp)

theorem pack_optimized_twenty_six_of_log_at
    (dsp : DistributionLogAt (26*2^11343100) (27/50) (1/1600)
      (Scheme13RootLimit.Saving (26*2^11343100) 10000000000 + 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, Pack (26*2^11343100) c M := by
  refine pack_of_split_log_at (d:=7) (J:=10000000000) (b:=27/50*10000000000/10000000001)
    (δ:=1/3200) (μ:=2457.001) (β:=3.7037037041) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ dsp
  all_goals norm_num [floorLog,retained]
  linarith [exp_one_gt_d9]

theorem pack_optimized_twenty_six_of_log
    (dsp : DistributionLog (26*2^11343100) (27/50) (1/1600)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, Pack (26*2^11343100) c M :=
  pack_optimized_twenty_six_of_log_at (dsp _)

end
end Erdos287.Scheme14

