import Erdos287.Scheme8Regroup
import Erdos287.Scheme8Phase
import Erdos287.Scheme8Identity
import Erdos287.Scheme8Dispersion
import Erdos287.Scheme8ElevenReduction

/-!
# Eleven groups at a level just above 6/11

The two interfaces here have different mathematical content. The first
checks all exponent boxes, including both maxima in the spectral tests.
The second transfers asymptotic estimates on weighted prime counts to
finiteness. The analytic estimates themselves are not hypotheses of the
first result, and are explicit hypotheses of the second.
-/

namespace Erdos287.Scheme8
open Finset Dispersion Scheme7 Filter Topology

/-- Logarithm to base x of the largest monomial in the relative fourth
power bound Q^6 K²/x². Arguments are exponents, including θ = log_x Q. -/
noncomputable def spectralFourth (θ u v w c d : ℝ) : ℝ :=
  6*θ - 2 + max (c + d + 2*u + 2*v + max 0 (7/32 * (2*c - 2*u - v)))
    (2*d + w + u)

def LongTest (θ ξ m : ℝ) : Prop :=
  σ ξ ≤ m ∧ ∀ ρ : ℝ, ξ - (σ ξ - gap) ≤ ρ → ρ ≤ level - (σ ξ - gap) →
    m ≤ θ + ξ →
    let s := ξ - ρ
    let w := ρ + θ + ξ - m
    w ≤ θ + 2*ρ ∧ s ≤ 1 - m + θ ∧
    3*θ+s-m ≤ -1/25000 ∧
    spectralFourth θ θ (2*ρ) w s (1-m) ≤ -1/25000

def ShortTest (θ ξ ν : ℝ) : Prop :=
  1-3*σ ξ ≤ ν ∧ ν ≤ 29/100 ∧
  ∀ ρ : ℝ, ξ - (ν - gap) ≤ ρ → ρ ≤ level - (ν - gap) →
    let s := ξ - ρ
    let t := ν - s
    let h := max 0 (θ + 2*ρ + s - 1 + ν)
    θ + s - ν ≤ -1/25000 ∧ h ≤ s ∧
    4*θ + 2*t + h - ν ≤ -1/25000 ∧
    5*θ + t + ν/2 + h - ρ ≤ -1/25000 ∧
    9*θ/2 + t + h - ρ/2 ≤ -1/25000

/-- All admissible splits of the modulus pass the relevant power tests. -/
theorem all_boxes {ι : Type*} {s : Finset ι} {w : ι → ℝ} {smooth : ι → Prop}
    {θ ξ : ℝ} (q : 0 ≤ θ) (Q : θ ≤ aux) (lo : 1/2-gap ≤ ξ) (hi : ξ ≤ level)
    (nn : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (mu : ∀ i ∈ s, ¬smooth i → w i ≤ 26/100) :
    (∃ i ∈ s, smooth i ∧ LongTest θ ξ (w i)) ∨
    (∃ t ⊆ s, ShortTest θ ξ (∑ i ∈ t, w i)) := by
  obtain ⟨hσ, lt, wid, _⟩ := sigma_bounds lo hi
  have slack : 26/100 < σ ξ := by unfold σ; linarith
  rcases hb4_partition_strictMu hσ lt (by norm_num) wid nn total
      (fun i hi h => (mu i hi h).trans_lt slack) with h|h
  · obtain ⟨i, mem, sm, long⟩ := h
    refine Or.inl ⟨i,mem,sm,long,?_⟩
    intro ρ a b cut
    obtain ⟨_,_,_,diag,win,dim,_,_,reg,exc,last⟩ :=
      typeI q Q lo hi a b (s := ξ-ρ) rfl long cut
    dsimp only [spectralFourth]
    refine ⟨by linarith only [win], by linarith only [dim], by linarith only [diag], ?_⟩
    rw [← le_sub_iff_add_le', max_le_iff, ← le_sub_iff_add_le', max_le_iff]
    exact ⟨⟨by linarith only [reg],by linarith only [exc]⟩, by linarith only [last]⟩
  · obtain ⟨t,sub,v,V⟩ := h
    refine Or.inr ⟨t,sub,v,V,?_⟩
    intro ρ a b
    obtain ⟨_,_,size,_,_,_,_,freq,d,e,f⟩ :=
      typeII q Q lo hi v V a b (s := ξ-ρ) rfl rfl le_rfl
    dsimp only
    exact ⟨by linarith only [size], by linarith only [freq], by linarith only [d],
      by linarith only [e], by linarith only [f]⟩

variable {m : ℕ}

/-- Paper inputs after choosing a fixed kernel. For each ordered pair it
suffices to have an eventual upper bound, with no assumption of a limit. -/
def SiteLimits (F : ElevenArray m) (w : ℕ → ℕ → ℝ) (H : ℕ → ℝ) (p : ℝ) : Prop :=
  0 < p ∧ 76000 ≤ 11*(m : ℝ)*p ∧
  (∀ᶠ N in atTop, 0 < H N ∧ ∀ n ∈ elevenWindow N, 0 ≤ w N n) ∧
  Tendsto (fun N => (∑ n ∈ elevenWindow N, w N n) / H N) atTop (𝓝 1) ∧
  (∀ g i, Tendsto (fun N =>
    (∑ n ∈ elevenWindow N, w N n * (hit F n g i : ℝ)) / H N) atTop (𝓝 p)) ∧
  (∀ g i j, i ≠ j → ∀ᶠ N in atTop,
    (∑ n ∈ elevenWindow N, w N n * (hit F n g i : ℝ) * (hit F n g j : ℝ)) / H N ≤
      366644/100000 * p^2)

theorem supply_of_limits {F : ElevenArray m} {w : ℕ → ℕ → ℝ} {H : ℕ → ℝ} {p : ℝ}
    (h : SiteLimits F w H p) : ∃ N₀ : ℕ, SieveSupply F N₀ := by
  obtain ⟨hp, large, pos, mass, single, pair⟩ := h
  have single' : ∀ᶠ N in atTop, ∀ g i, 999999/1000000*p <
      (∑ n ∈ elevenWindow N, w N n * (hit F n g i : ℝ)) / H N := by
    exact eventually_all.mpr fun g => eventually_all.mpr fun i =>
      (single g i).eventually (lt_mem_nhds (by linarith))
  have pair' : ∀ᶠ N in atTop, ∀ g i j, i ≠ j →
      (∑ n ∈ elevenWindow N, w N n * (hit F n g i : ℝ) * (hit F n g j : ℝ)) / H N ≤
        366644/100000*p^2 := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact (pair g i j hij).mono fun _ hn _ => hn
  unfold SieveSupply
  apply eventually_atTop.1
  filter_upwards [pos, mass.eventually (Ioo_mem_nhds
    (show (999999:ℝ)/1000000 < 1 by norm_num) (show (1:ℝ) < 1000001/1000000 by norm_num)),
    single',pair'] with N hn hw hs hpair
  refine ⟨w N,H N,p,hn.2,hn.1,hp,large,((lt_div_iff₀ hn.1).mp hw.1).le,
    ((div_lt_iff₀ hn.1).mp hw.2).le,fun g i => ((lt_div_iff₀ hn.1).mp (hs g i)).le,?_⟩
  intro g i j ne
  refine ((div_le_iff₀ hn.1).mp (hpair g i j ne)).trans ?_
  linarith only [mul_pos (pow_pos hp 2) hn.1]

theorem finite_of_site_limits (h : ∃ m : ℕ, 0 < m ∧ ∀ F : ElevenArray m,
    ∃ w H p, SiteLimits F w H p) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨m, hm, est⟩ := h
  refine finite_of_uniform_sites ⟨m,hm,?_⟩
  intro F
  obtain ⟨_,_,_,limits⟩ := est F
  exact supply_of_limits limits

end Erdos287.Scheme8
