import Erdos287.Scheme9GRHElevenEffective

/-! Joint optimization of the Scheme 9 exponent tests. Each endpoint
obstruction is necessary in this family independently of the affine
slope and upper Type II cut. No distribution theorem is inferred. -/
namespace Erdos287.Scheme10Joint
open Finset Scheme7 Scheme8
noncomputable section

/-- The two active corners at the upper endpoint. The exceptional term
uses the spectral parameter k. -/
def Corners (L k B b A d i j p : ℝ) : Prop :=
  L < b ∧ b < B ∧ 2*d < A ∧ 2*A < i ∧ A < j ∧
  3*A + 4*(B-p+i)+(p-i)-1-p+k*(4*(p-i)-2*B) < 0 ∧
  3*A+2*B-2+3*p+3*j < 0

theorem ks_dual {L B b A d i j p : ℝ} (h : Corners L (7/32) B b A d i j p) :
    d < (148-271*L)/1296 := by
  rcases h with ⟨a,b,c,e,f,g,h⟩
  linarith

theorem classical_dual {L B b A d i j p : ℝ} (h : Corners L (1/2) B b A d i j p) :
    d < (7-13*L)/54 := by
  rcases h with ⟨a,b,c,e,f,g,h⟩
  linarith

theorem ks_blocked {L B b A d i j p : ℝ} (hl : 5/9 ≤ L) (hd : 0 ≤ d) :
    ¬ Corners L (7/32) B b A d i j p := by
  intro h
  linarith [ks_dual h]

theorem classical_blocked {L B b A d i j p : ℝ} (hl : 7/13 ≤ L) (hd : 0 ≤ d) :
    ¬ Corners L (1/2) B b A d i j p := by
  intro h
  linarith [classical_dual h]

/-- At the corner with ν = 1-3p the original Scheme 9 lower
length constraint rules out even the ratio 145/39 for k=1/2. -/
theorem classical_length_blocked {L B b A d i j p : ℝ}
    (hl : 78/145 ≤ L) (hd : 0 ≤ d) (hs : 9/100 < 1-3*p-j) :
    ¬ Corners L (1/2) B b A d i j p := by
  rintro ⟨a,b,c,e,f,g,h⟩
  linarith

theorem caps :
    (148-271*(6/11:ℝ))/1296 = 1/7128 ∧
    (148-271*(7/13:ℝ))/1296 = 1/624 ∧
    (148-271*(20/37:ℝ))/1296 = 7/5994 ∧
    (148-271*(78/145:ℝ))/1296 = 161/93960 ∧
    (7-13*(78/145:ℝ))/54 = 1/7830 := by norm_num

def capacity (L t : ℝ) := L+2*t
def gapI (A t : ℝ) := 2*A+t
def gapII (A t : ℝ) := A+t
def delta (A t : ℝ) := (A-t)/2
def threshold (L A t ξ : ℝ) :=
  (2-2*capacity L t-6*A-4*t)/3 + (ξ-capacity L t)/3

/-- In the second branch only, the floor on s is relaxed to 3/40.
Taking arbitrarily small positive t approaches the dual bounds. -/
def Family (L k w A t : ℝ) : Prop :=
  0 < t ∧ t ≤ 1/1000000 ∧
  ((k=7/32 ∧ w=9/100 ∧ 78/145 ≤ L ∧ L ≤ 5455/10000 ∧
    648*(A+t)+271*capacity L t=148) ∨
   (k=1/2 ∧ w=3/40 ∧ L=78/145 ∧ 27*(A+t)+13*capacity L t=7))

theorem winner :
    Family (78/145) (7/32) (9/100) (6436549/1879200000) (1/1000000) ∧
    delta (6436549/1879200000) (1/1000000) = 32173349/18792000000 := by
  norm_num [Family,capacity,delta]

theorem eleven_kernel :
    Family (545488169/1000000000) (7/32) (9/100) (57529067/216000000000) (1/10000000) ∧
    delta (57529067/216000000000) (1/10000000) = 57507467/432000000000 ∧
    (6/11:ℝ) < 545488169/1000000000 ∧
    2/(545488269/1000000000:ℝ)/(1-(46/125:ℝ)^20)^2 < 366644/100000 := by
  norm_num [Family,capacity,delta]

variable {L k w A t : ℝ}

/-- Every positive approximation tolerance admits a strict KS witness.
The family supplies the full strip estimates below, beyond the two
active corner constraints used for the upper bound. -/
theorem ks_approach {ε : ℝ} (lo : 78/145 ≤ L) (hi : L ≤ 5455/10000) (he : 0 < ε) :
    ∃ A t, Family L (7/32) (9/100) A t ∧
      (148-271*L)/1296 - ε < delta A t := by
  let τ := min (ε/2) (1/1000000)
  have ht : 0 < τ := lt_min (by linarith) (by norm_num)
  have hu : τ ≤ 1/1000000 := min_le_right _ _
  have hv : τ ≤ ε/2 := min_le_left _ _
  refine ⟨(148-271*capacity L τ)/648-τ, τ, ⟨ht,hu,Or.inl ⟨rfl,rfl,lo,hi,?_⟩⟩,?_⟩
  · ring
  · unfold delta capacity
    linarith

theorem classical_relaxed_approach {ε : ℝ} (he : 0 < ε) :
    ∃ A t, Family (78/145) (1/2) (3/40) A t ∧
      1/7830 - ε < delta A t := by
  let τ := min (ε/2) (1/1000000)
  have ht : 0 < τ := lt_min (by linarith) (by norm_num)
  have hu : τ ≤ 1/1000000 := min_le_right _ _
  have hv : τ ≤ ε/2 := min_le_left _ _
  refine ⟨(7-13*capacity (78/145) τ)/27-τ, τ,
    ⟨ht,hu,Or.inr ⟨rfl,rfl,rfl,?_⟩⟩,?_⟩
  · ring
  · unfold delta capacity
    linarith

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

end
end Erdos287.Scheme10Joint
