import verification.Scheme13EndpointAssumption
import Erdos287.Scheme13Supply

/-! Retain an arbitrary tilt. The distribution exponents and the sieve
exponents can be chosen before the dimension and the slopes. -/
namespace Erdos287.Scheme13RootControl
open Filter Topology Real Scheme5 Scheme11GroupLimits Scheme12Transfer
open Scheme13Product Scheme13VariableTest Scheme13Window Scheme13ContractedBridge
open Scheme13FactorApplication Scheme13EndpointAssumption
noncomputable section
set_option maxHeartbeats 1600000
variable {G d m a J : ℕ} {b δ μ β θ α : ℝ}

theorem control {A : Fin G × Fin m → ℕ}
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hu : 2*δ < 1/2)
    (ht : b < θ) (ht' : θ ≤ 1) (hj : b ≤ (θ-b)*J) (ha : 2*δ ≤ α) (ha' : α ≤ 1)
    (hm : 0 < μ) (hβ : 0 ≤ β) (hk : 2 ≤ G*m) (hw : 1 < breadth (G*m) a)
    (pass : Pass (G*m) a b δ μ β) (dsp : Distribution (G*m) θ α) (s : Span) :
    ∀ᶠ N in atTop, ∃ w : ℕ → ℝ, (∀ n ∈ win s N, 0 ≤ w n) ∧
      ControlledMoments μ β (win s N) w (count A) := by
  have hS := ceiling_bound hw
  have hs := (zero_lt_one.trans hw).trans_le hS
  obtain ⟨n,strict⟩ := smooth_strict hs pass
  apply controlled_of_approximation hm hβ strict
  have hh : breadth (G*m) a-1 ≤ 1/(δ/ceiling (G*m) a) := by
    rw [one_div,inv_div]
    exact (sub_le_self _ zero_le_one).trans (hS.trans (le_div_self hs.le hd (by linarith)))
  obtain ⟨k,hk'⟩ : ∃ k, G*m=k+2 := ⟨G*m-2,by omega⟩
  have v := layout hk hpos hinj ha' dsp J k hk'
  rw [hk'] at hs hh strict ⊢
  exact Scheme13FactorApplication.approximate (s:=s) (indexing hk') hpos hinj
    (test_mapped (K:=k+2) (W:=breadth (k+2) a) (n:=n) hd hs)
    hd hb hc ht ht' hj ha hu v (mapped_I hd hs hh) strict.1 (mapped_J hd hs hh) (mapped_C hd hs hh)

def Supply (G d m : ℕ) :=
  ∀ A : Fin G × Fin m → ℕ, (∀ z, 0 < A z) → Function.Injective A →
    ∀ s : Span, ∀ᶠ N in atTop,
      ∃ n ∈ win s N, ∃ g h : Fin G, g.val < h.val ∧ ValidDiff G d g h ∧
        (∃ i, Nat.Prime (A (g,i)*n+1)) ∧ ∃ j, Nat.Prime (A (h,j)*n+1)

theorem supply_of_pass (hd : 0 < d) (hg : 2*d ≤ G)
    (hb : 0 < b) (hδ : 0 < δ) (hc : δ ≤ b/3) (hu : 2*δ < 1/2)
    (ht : b < θ) (ht' : θ ≤ 1) (hj : b ≤ (θ-b)*J) (ha : 2*δ ≤ α) (ha' : α ≤ 1)
    (hm : 0 < μ) (hβ : 0 ≤ β) (gap : (d:ℝ)*G+d*β*μ < G*μ)
    (hk : 2 ≤ G*m) (hw : 1 < breadth (G*m) a) (pass : Pass (G*m) a b δ μ β)
    (dsp : Distribution (G*m) θ α) : Supply G d m := by
  intro A ha₀ inj s
  filter_upwards [control ha₀ inj hb hδ hc hu ht ht' hj ha ha' hm hβ hk hw pass dsp s] with N hn
  obtain ⟨w,hw,hv⟩ := hn
  have test := moment_surplus_of_controlled (by omega) hm gap hv
  obtain ⟨n,hn,g,h,gh,valid,p₁,p₂⟩ := pair_of_moment_surplus hd hg hw test
  obtain ⟨i,hi⟩ := Finset.card_pos.mp p₁
  obtain ⟨j,hj⟩ := Finset.card_pos.mp p₂
  exact ⟨n,hn,g,h,gh,valid,⟨i,(Finset.mem_filter.mp hi).2⟩,j,(Finset.mem_filter.mp hj).2⟩

end
end Erdos287.Scheme13RootControl
