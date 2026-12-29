import Erdos287.Scheme14Frequent
import Erdos287.Scheme14SignedGeometry
import Erdos287.Scheme14LogRoot

/-!
# Quantitative consequences for split-root estimates

The logarithmic price for splitting the signed polynomial is paid at a
fixed integer J depending only on the gap between the two levels. The
input supplies arbitrary fixed logarithmic savings, uniformly in the sign arrays.
-/
namespace Erdos287.Scheme14
open Finset Filter Real Scheme11Midpoint Scheme11Product Scheme11Applications
open Scheme13ScaledTest Scheme13ContractedBridge Scheme13Models Scheme13Window
open Scheme13RationalTests Scheme13GroupFiniteness Scheme13EndpointAssumption
noncomputable section

variable {G m d r : ℕ} {μ β b δ θ α : ℝ} {s : Span} {A : Fin G × Fin m → ℕ}
set_option maxHeartbeats 2200000

theorem frequent_of_distribution_log
    (hp : 0 < d) (hg : 2*d ≤ G) (hmp : 0 < m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hμ : 0 < μ) (hβ : 0 ≤ β) (margin : (d:ℝ)*G+d*β*μ < G*μ)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hv : 2*δ < 1/2)
    (hlt : b < θ) (hu : θ ≤ 1) (ha : 2*δ ≤ α) (huα : α ≤ 1)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) (p : Pass (G*m) b δ μ β)
    (dsp : DistributionLog (G*m) θ α) : Frequent d A s := by
  have le : δ ≤ 1 := by linarith
  have hsize := (show 2 ≤ G by omega).trans (Nat.le_mul_of_pos_right _ hmp)
  obtain ⟨k,hk⟩ : ∃ k, G*m = k+2 := ⟨G*m-2,by omega⟩
  obtain ⟨J,hJ⟩ := exists_nat_gt (b/(θ-b))
  have hj : b ≤ (θ-b)*J := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (sub_pos.mpr hlt)).mp hJ).le
  have harray := layout_log hsize hpos hinj huα dsp J k hk
  obtain ⟨n,hn⟩ := (smooth_pass hcap p).exists
  have strict := hn.2.2.2.2.2
  rw [hk] at hcap
  have t : Test (scaledTest (k+2) δ n) δ :=
    ⟨scaled_c1 _ _ _, fun _ => scaled_bounds _, fun x e => scaled_symm x e, scaled_vanish hd hcap⟩
  rw [show smoothValue (G*m) δ = smoothValue (k+2) δ by rw [hk]] at strict
  refine frequent_of_upper hp hg hmp hμ hβ margin strict (indexing hk) hpos hinj t hd hv
    (scaled_I hd le hcap) (scaled_J hd le hcap) (scaled_C hd le hcap) ?_
  intro g i j ne
  exact Scheme13FactorApplication.required_pair (indexing hk) hpos hinj t hd hb hc hlt hu
    hj ha harray g ne


private theorem eleven_log_split
    (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hv : 2*δ < 1/2)
    (hlt : b < θ) (hu : θ ≤ 1) (ha : 2*δ ≤ α) (huα : α ≤ 1)
    (p : ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 3*11+3*β*μ < 11*μ ∧ Pass (11*2^r) b δ μ β)
    (dsp : DistributionLog (11*m) θ α) :
    Frequent 3 (elevenSlopes m) elevenSpan := by
  obtain ⟨μ,β,hμ,hβ,margin,pass⟩ := p
  have hm' : 0 < m := by rw [hm]; exact pow_pos (by decide) _
  refine frequent_of_distribution_log (by decide) (by decide) hm'
    (fun z => (eleven m).slope_pos z.1 z.2) (eleven m).slope_injective hμ hβ
    (by push_cast; exact margin) hb hd hc hv hlt hu ha huα (cap hm (by decide) hr) ?_ dsp
  rw [hm]; exact pass

private theorem twenty_six_log_split
    (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hv : 2*δ < 1/2)
    (hlt : b < θ) (hu : θ ≤ 1) (ha : 2*δ ≤ α) (huα : α ≤ 1)
    (p : ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 7*26+7*β*μ < 26*μ ∧ Pass (26*2^r) b δ μ β)
    (dsp : DistributionLog (26*m) θ α) :
    Frequent 7 (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample := by
  obtain ⟨μ,β,hμ,hβ,margin,pass⟩ := p
  have hm' : 0 < m := by rw [hm]; exact pow_pos (by decide) _
  refine frequent_of_distribution_log (by decide) (by decide) hm'
    (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _) hμ hβ
    (by push_cast; exact margin) hb hd hc hv hlt hu ha huα (cap hm (by decide) hr) ?_ dsp
  rw [hm]; exact pass

theorem eleven_quantity_of_distribution_log
    (hlt : 5457899014/10000000000 < θ) (hu : θ ≤ 1)
    (ha : 2*(70167224/1000000000000) ≤ α) (huα : α ≤ 1)
    (dsp : DistributionLog (11*2^100388495) θ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (11*2^100388495) c M :=
  signed11 (pow_pos (by decide) _) <|
    eleven_log_split (r:=100388495) rfl (by norm_num [dyadicFloor]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlt hu ha huα eleven_test dsp

theorem twenty_six_quantity_of_distribution_log
    (hlt : 5422799621/10000000000 < θ) (hu : θ ≤ 1)
    (ha : 2*(804112866/1000000000000) ≤ α) (huα : α ≤ 1)
    (dsp : DistributionLog (26*2^1783596) θ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (26*2^1783596) c M :=
  signed26 (pow_pos (by decide) _) <|
    twenty_six_log_split (r:=1783596) rfl (by norm_num [dyadicFloor]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlt hu ha huα twenty_six_test dsp


theorem eleven_midpoint_quantity_of_distribution_log
    (hlt : 109157980279197/200000000000000 < θ) (hu : θ ≤ 1)
    (ha : 2*(15156120281083/216000000000000000) ≤ α) (huα : α ≤ 1)
    (dsp : DistributionLog (11*2^100388495) θ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (11*2^100388495) c M :=
  signed11 (pow_pos (by decide) _) <|
    eleven_log_split (r:=100388495) rfl (by norm_num [dyadicFloor]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlt hu ha huα
      ⟨_,_,by norm_num,by norm_num,by simpa using eleven_group_midpoint_certificate.margin,
        eleven_group_midpoint_certificate.kernel⟩ dsp

theorem twenty_six_midpoint_quantity_of_distribution_log
    (hlt : 135569990521589/250000000000000 < θ) (hu : θ ≤ 1)
    (ha : 2*(1042130274595957/1296000000000000000) ≤ α) (huα : α ≤ 1)
    (dsp : DistributionLog (26*2^1783596) θ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (26*2^1783596) c M :=
  signed26 (pow_pos (by decide) _) <|
    twenty_six_log_split (r:=1783596) rfl (by norm_num [dyadicFloor]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hlt hu ha huα
      ⟨_,_,by norm_num,by norm_num,by simpa using twenty_six_group_midpoint_certificate.margin,
        twenty_six_group_midpoint_certificate.kernel⟩ dsp

end
end Erdos287.Scheme14
