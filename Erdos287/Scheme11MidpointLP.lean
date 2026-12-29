import Erdos287.Scheme10JointDispersion
import Erdos287.Scheme11SmoothApplications

/-! The eleven-group optimum lies above the earlier cap 0.5455.
Recheck both affine strips up to 0.5458, retaining the original
Scheme 10 formulas and strict length constraints. -/
namespace Erdos287.Scheme11Midpoint
open Scheme7 Scheme8 Scheme11Product Scheme11Applications Finset
open Scheme10Joint (capacity gapI gapII delta threshold Corners)
noncomputable section

def Family (L k w A t : ℝ) : Prop :=
  0 < t ∧ t ≤ 1/1000000 ∧
  ((k=7/32 ∧ w=9/100 ∧ 78/145 ≤ L ∧ L ≤ 5458/10000 ∧
    648*(A+t)+271*capacity L t=148) ∨
   (k=1/2 ∧ w=3/40 ∧ L=78/145 ∧ 27*(A+t)+13*capacity L t=7))

variable {L k w A t : ℝ}

theorem strict_parameters (H : Family L k w A t) :
    0 < delta A t ∧ Corners L k (capacity L t) (L+t) A (delta A t)
      (gapI A t) (gapII A t) (threshold L A t (capacity L t)) := by
  unfold Corners delta threshold gapI gapII
  unfold Family at H
  unfold capacity at *
  rcases H with ⟨ht,ht',⟨rfl,_,a,b,c⟩|⟨rfl,_,a,b⟩⟩ <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 2000000
/-- Two relaxed upper bounds used directly in the vertex enumeration. -/
theorem long_auxiliary (H : Family L k w A t) {θ ξ ρ s : ℝ}
    (Q : θ ≤ A) (hi : ξ ≤ capacity L t)
    (a : ξ-threshold L A t ξ+gapI A t ≤ ρ) (rs : s=ξ-ρ) :
    s-threshold L A t ξ ≤ -t ∧ s+θ+ξ-1 ≤ -t := by
  unfold Family at H
  unfold threshold gapI at *
  unfold capacity at *
  rcases H with ⟨ht,hu,⟨_,_,hl,hL,he⟩|⟨_,_,hl,he⟩⟩ <;>
    constructor <;> linarith

theorem regroup (H : Family L k w A t) {ι : Type*} {s : Finset ι} {w : ι → ℝ} {smooth : ι → Prop}
    {ξ : ℝ} (lo : 1/2-gapI A t ≤ ξ) (hi : ξ ≤ capacity L t)
    (nn : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (mu : ∀ i ∈ s, ¬smooth i → w i ≤ 26/100) :
    BoxI s w smooth (threshold L A t ξ) ∨ BoxII s w (1-3*threshold L A t ξ) (29/100) := by
  have ht : 26/100 < threshold L A t ξ ∧ threshold L A t ξ < 1/3 ∧
      2*(1-3*threshold L A t ξ) ≤ 29/100 := by
    unfold Family at H
    unfold threshold gapI at *
    unfold capacity at *
    rcases H with ⟨ht,hu,⟨_,_,a,b,c⟩|⟨_,_,a,b⟩⟩ <;>
      refine ⟨?_,?_,?_⟩ <;> linarith
  exact hb4_partition_strictMu (by linarith [ht.1]) ht.2.1 (by norm_num) ht.2.2
    nn total (fun i hi hn => (mu i hi hn).trans_lt ht.1)

theorem long_bounds (H : Family L k w A t) {θ ξ ρ s m γ : ℝ}
    (Q : θ ≤ A) (lo : 1/2-gapI A t ≤ ξ) (hi : ξ ≤ capacity L t)
    (a : ξ-threshold L A t ξ+gapI A t ≤ ρ) (b : ρ ≤ capacity L t-threshold L A t ξ+gapI A t)
    (rs : s=ξ-ρ) (long : threshold L A t ξ ≤ m) (cut : m ≤ θ+ξ)
    (branch : γ = 3 ∨ (γ = 4 ∧ ξ ≤ m)) :
    1/5 < ρ ∧ 1/5 < s ∧ θ+s-m ≤ -t ∧ 2*θ+s-m ≤ -t ∧
    s+m-1 ≤ -t ∧ γ*θ+4*ρ+2*s-2 ≤ -t ∧
    γ*θ+4*ρ+s-1-m ≤ -t ∧
    γ*θ+4*ρ+s-1-m+k*(2*s-2*ρ) ≤ -t ∧
    γ*θ+2*ρ+s-3*m ≤ -t := by
  unfold Family at H
  unfold threshold gapI at *
  unfold capacity at *
  rcases H with ⟨ht,hu,⟨rfl,_,hl,hL,he⟩|⟨rfl,_,hl,he⟩⟩ <;>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try linarith
  all_goals rcases branch with rfl | ⟨rfl,h⟩ <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem short_bounds (H : Family L k w A t) {θ ξ ρ s ν h : ℝ}
    (Q : θ ≤ A) (lo : 1/2-gapI A t ≤ ξ) (hi : ξ ≤ capacity L t)
    (v : 1-3*threshold L A t ξ ≤ ν) (V : ν ≤ 29/100)
    (a : ξ-ν+gapII A t ≤ ρ) (b : ρ ≤ capacity L t-ν+gapII A t)
    (rs : s=ξ-ρ) (cut : h ≤ max 0 (θ+2*ρ+s-1+ν)) :
    1/5 < ρ ∧ w < s ∧ θ+s-ν ≤ -t ∧
    θ+ξ+ν-1 ≤ -t ∧ θ+2*s+ν-1 ≤ -t ∧
    2*(θ+ξ)+ν-2 ≤ -t ∧ 1/128-ν/8 ≤ -t ∧
    h-s ≤ -t ∧ 2*θ+2*(ν-s)+h-ν ≤ -t ∧
    5*θ+(ν-s)+ν/2+h-ρ ≤ -t ∧
    9*θ/2+(ν-s)+h-ρ/2 ≤ -t := by
  unfold Family at H
  unfold threshold gapI gapII at *
  unfold capacity at *
  rcases H with ⟨ht,hu,⟨_,rfl,hl,hL,he⟩|⟨_,rfl,hl,he⟩⟩ <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try linarith
  all_goals rcases le_max_iff.mp cut with cut | cut <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith


structure Certificate (G d r : ℕ) (b δ μ β : ℝ) : Prop where
  level : (2:ℝ)*d/G < b
  margin : (d:ℝ)*G+d*β*μ < G*μ
  strip : ∃ a lower τ, Family lower (7/32) (9/100) a τ ∧
    b = lower+τ ∧ δ = delta a τ
  kernel : Pass (G*2^r) b δ μ β
  smooth : SmoothPass (G*2^r) b δ μ β

theorem eleven_group_midpoint_certificate :
    Certificate 11 3 100388495 (109157980279197/200000000000000) (15156120281083/216000000000000000) (2441258007581400187/500000000000000) (3664413729868131/1000000000000000) := by
  have p : Pass (11*2^100388495) (109157980279197/200000000000000) (15156120281083/216000000000000000) (2441258007581400187/500000000000000) (3664413729868131/1000000000000000) := by
    apply dyadic_pass <;> norm_num [dyadicFloor,retention]
  refine ⟨by norm_num,by norm_num,?_,p,
    smooth_pass (cap_positive (by decide) (by norm_num [dyadicFloor])) p⟩
  refine ⟨15156120281191/108000000000000000,34111868837249/62500000000000,1/10^15,?_⟩
  norm_num [Family,capacity,delta]

theorem twenty_six_group_midpoint_certificate :
    Certificate 26 7 1783596 (135569990521589/250000000000000) (1042130274595957/1296000000000000000) (124264694306301477/125000000000000) (368813186569547/100000000000000) := by
  have p : Pass (26*2^1783596) (135569990521589/250000000000000) (1042130274595957/1296000000000000000) (124264694306301477/125000000000000) (368813186569547/100000000000000) := by
    apply dyadic_pass <;> norm_num [dyadicFloor,retention]
  refine ⟨by norm_num,by norm_num,?_,p,
    smooth_pass (cap_positive (by decide) (by norm_num [dyadicFloor])) p⟩
  refine ⟨208426054919321/129600000000000000,108455992417271/200000000000000,1/10^15,?_⟩
  norm_num [Family,capacity,delta]

end
end Erdos287.Scheme11Midpoint
