import Erdos287.Scheme14Language

namespace Erdos287.Scheme14
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer Scheme11Grouped Scheme11Box
open Scheme12DoubleBox Scheme13System Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments Scheme13Pair Scheme13PairModel Scheme12Transfer
open Scheme11GroupLimits Scheme13TrialAssembly Scheme13ScaledTest Scheme11Applications
open Scheme13Residual Scheme13TrialDiagonal Scheme11MidpointApplication Scheme5 Scheme7
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section

variable {G m k W : ℕ} {I J C b δ : ℝ} {A : Fin G × Fin m → ℕ}
  {f : V (k+2) → ℝ} {s : Span}

open Scheme11Product Scheme13ContractedBridge
set_option maxHeartbeats 2200000


theorem stable {μ β : ℝ} (hm : 0 < μ) (hb : 0 ≤ β)
    (p : Strict (G*m) b μ β I J C)
    {w : Stage → ℕ → ℝ} {H : Stage → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in stages, Trial A (win s x.2) b I J C ε (w x) (H x)) :
    ∀ᶠ x in stages, (∀ n ∈ win s x.2, 0 ≤ w x n) ∧
      ControlledMoments μ β (win s x.2) (w x) (count A) ∧
      H x / 2 ≤ ∑ n ∈ win s x.2, w x n := by
  by_contra! bad
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have q (n : ℕ) := (bad.and_eventually (h (e n) (by unfold e; positivity))).exists
  choose x hf ht using q
  have cv {f : ℕ → ℝ} {x : ℝ} (h : ∀ n, |f n - x| ≤ e n) : Tendsto f atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by simpa using h n) he
  have t : SiteLimits A (fun n => win s (x n).2) (w ∘ x) (H ∘ x) b I J C := by
    refine ⟨Eventually.of_forall fun n => (ht n).1,cv fun n => (ht n).2.1,
      fun g i => cv fun n => (ht n).2.2.1 g i,?_⟩
    intro g i j ne a ha
    filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn
    exact ((ht n).2.2.2 g i j ne).trans (by linarith)
  obtain ⟨n,⟨nn,ok⟩,htn⟩ := ((controlled_of_limits hm hb p t).and
    (t.2.1.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num))).exists
  have u := (lt_div_iff₀ (ht n).1.1).mp htn
  exact (hf n nn ok).not_ge (by simp only [Function.comp_apply] at u; linarith)

theorem setup (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hv : 2*δ < 1/2)
    (hI : mean (squareTest f) = I) (hi : 0 < I)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (hC : mean (paired f) = C)
    (pairBound : ∀ (g : Fin G) {i j : Fin m}, i ≠ j →
      Upper (second s (modulusSeed A) δ (A ∘ e) f (e.symm (g,i)) (e.symm (g,j)))
        (frac s * (2/b*mean (paired f)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in stages, Trial A (win s x.2) b I J C ε
      (wgt (modulusSeed A) δ (A ∘ e) f x)
      (base (k+2) (modulusSeed A) x * (frac s * I)) := by
  let W := modulusSeed A
  have hw : 0 < W := Nat.factorial_pos _
  have sys := fun D => system_comp (system hpos hinj D) e
  let w := wgt W δ (A ∘ e) f
  let H := fun x => base (k+2) W x * (frac s * I)
  have fr := frac_pos s
  intro ε he
  have ma : ∀ᶠ x in stages, |(∑ n ∈ win s x.2, w x n)/H x - 1| ≤ ε := by
    have h := mass_convergence hw sys t hd (by linarith) s
    rw [hI] at h
    have r := Scheme13TrialAssembly.normalize fr hi (base (k+2) W)
      (u:=fun x => ∑ n ∈ win s x.2, w x n) h he
    rw [div_self hi.ne'] at r
    exact r
  have si : ∀ᶠ x in stages, ∀ g i,
      |(∑ n ∈ win s x.2, w x n * (hit A n g i:ℝ))/H x - J/I| ≤ ε := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => ?_
    simp_rw [hit_eq A e]
    have h := single_convergence hw sys t hd hv s (e.symm (g,i))
    rw [hJ] at h
    exact Scheme13TrialAssembly.normalize fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2,
      w x n * prime (form (A ∘ e) (e.symm (g,i)) n)) h he
  have pa : ∀ᶠ x in stages, ∀ g i j, i ≠ j →
      (∑ n ∈ win s x.2, w x n * (hit A n g i:ℝ)*(hit A n g j:ℝ))/H x ≤ 2/b*C/I + ε := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i ≠ j
    · simp_rw [hit_eq A e]
      have h := pairBound g ne
      rw [hC] at h
      have hh := normalize_upper fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2,
        w x n * prime (form (A ∘ e) (e.symm (g,i)) n) *
          prime (form (A ∘ e) (e.symm (g,j)) n)) h he
      exact hh.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => False.elim (ne h)
  filter_upwards [ma,si,pa,base_pos (k+2) W] with x mass sing pair hp
  exact ⟨⟨mul_pos hp (mul_pos fr hi),fun n _ => common_nonneg _ _ _ _ _⟩,
    mass,sing,pair⟩


end
end Erdos287.Scheme14
