import verification.Scheme13Padding
import verification.Scheme13RootControl

/-! Work at a smaller grouped dimension by dilating the slopes and
applying the estimate on a padded list. The arithmetic weight itself
keeps exactly the original number of coordinates. -/
namespace Erdos287.Scheme13PaddedSupply
open Scheme13RootControl
open Filter Topology Real Scheme5 Scheme11GroupLimits Scheme12Transfer
open Scheme13Product Scheme13VariableTest Scheme13Window Scheme13ContractedBridge
open Scheme13FactorApplication Scheme13EndpointAssumption
noncomputable section
set_option maxHeartbeats 1600000
variable {G d m a J : ℕ} {b δ μ β θ α : ℝ}


variable {K : ℕ}

def shifted (s : Span) : Span := ⟨s.shift+1,s.D,s.pos⟩

theorem dilate {c N n : ℕ} (hc : 0 < c) {s : Span} (hn : n ∈ win (shifted s) (N/c)) :
    c*n ∈ win s N := by
  obtain ⟨l,u⟩ := Finset.mem_Icc.mp hn
  have le : N < (N/c+1)*c := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)
  change N/c + (s.shift+1) ≤ n at l
  change n ≤ (s.D+1)*(N/c)/s.D at u
  refine Finset.mem_Icc.mpr ⟨?_,?_⟩
  · unfold lo
    have a := Nat.mul_le_mul_left c l
    have b := Nat.le_mul_of_pos_left s.shift hc
    nlinarith
  · apply (Nat.le_div_iff_mul_le s.pos).mpr
    calc
      c*n*s.D = c*(n*s.D) := by ring
      _ ≤ c*((s.D+1)*(N/c)) := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le s.pos).mp u)
      _ = (s.D+1)*(N/c*c) := by ring
      _ ≤ (s.D+1)*N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem div_grows {c : ℕ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => n/c) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (b*c)] with n h
  exact (Nat.le_div_iff_mul_le hc).mpr h

theorem control_at {A : Fin G × Fin m → ℕ}
    (bigger : G*m ≤ K) (tall : ∀ z, K < A z)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hu : 2*δ < 1/2)
    (ht : b < θ) (ht' : θ ≤ 1) (hj : b ≤ (θ-b)*J) (ha : 2*δ ≤ α) (ha' : α ≤ 1)
    (hm : 0 < μ) (hβ : 0 ≤ β) (hk : 2 ≤ G*m) (hw : 1 < breadth (G*m) a)
    (pass : Pass (G*m) a b δ μ β) (dsp : Distribution K θ α) (s : Span) :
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
  have v := Scheme13Padding.layout hk bigger tall hinj ha' dsp J k hk'
  rw [hk'] at hs hh strict ⊢
  exact Scheme13FactorApplication.approximate (s:=s) (indexing hk') hpos hinj
    (test_mapped (K:=k+2) (W:=breadth (k+2) a) (n:=n) hd hs)
    hd hb hc ht ht' hj ha hu v (mapped_I hd hs hh) strict.1 (mapped_J hd hs hh) (mapped_C hd hs hh)

theorem supply (hd : 0 < d) (hg : 2*d ≤ G)
    (hb : 0 < b) (hδ : 0 < δ) (hc : δ ≤ b/3) (hu : 2*δ < 1/2)
    (ht : b < θ) (ht' : θ ≤ 1) (hj : b ≤ (θ-b)*J) (ha : 2*δ ≤ α) (ha' : α ≤ 1)
    (hm : 0 < μ) (hβ : 0 ≤ β) (gap : (d:ℝ)*G+d*β*μ < G*μ)
    (hk : 2 ≤ G*m) (hw : 1 < breadth (G*m) a) (pass : Pass (G*m) a b δ μ β)
    (bigger : G*m ≤ K) (dsp : Distribution K θ α) : Supply G d m := by
  intro A ha₀ inj s
  let c := K+1
  let B := fun z => A z * c
  have hp : 0 < c := Nat.succ_pos _
  have tall : ∀ z, K < B z := fun z => Nat.le_mul_of_pos_left c (ha₀ z)
  have pos : ∀ z, 0 < B z := fun z => Nat.mul_pos (ha₀ z) hp
  have bi : Function.Injective B := fun _ _ e => inj (Nat.eq_of_mul_eq_mul_right hp e)
  have v := control_at bigger tall pos bi hb hδ hc hu ht ht' hj ha ha' hm hβ hk hw pass dsp (shifted s)
  filter_upwards [(div_grows hp).eventually v] with N hn
  obtain ⟨w,h₁,h₂⟩ := hn
  have test := moment_surplus_of_controlled (by omega) hm gap h₂
  obtain ⟨n,hn,g,h,gh,valid,p₁,p₂⟩ := pair_of_moment_surplus hd hg h₁ test
  obtain ⟨i,hi⟩ := Finset.card_pos.mp p₁
  obtain ⟨j,hj⟩ := Finset.card_pos.mp p₂
  refine ⟨c*n,dilate hp hn,g,h,gh,valid,⟨i,?_⟩,j,?_⟩
  · rw [← mul_assoc]; exact (Finset.mem_filter.mp hi).2
  · rw [← mul_assoc]; exact (Finset.mem_filter.mp hj).2

end
end Erdos287.Scheme13PaddedSupply
