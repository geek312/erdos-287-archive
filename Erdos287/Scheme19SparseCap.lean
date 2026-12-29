import Erdos287.Scheme19SparseTrials

namespace Erdos287.Scheme19Sparse
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer
open Scheme11Grouped Scheme11Box Scheme12AuxRows Scheme12PairCost Scheme12DoubleBox
open Scheme13System Scheme13BasicRows Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments
open Scheme13Pair Scheme12Transfer Scheme11GroupLimits
open Scheme13TrialAssembly Scheme18Sparse Scheme11Product
open scoped Classical
noncomputable section

variable {G m k W : ℕ} {I J C b δ ε : ℝ} {A : Fin G × Fin m → ℕ}
  {f : V (k+2) → ℝ} {s : Span}


set_option maxHeartbeats 2000000


open Scheme5 Scheme9Isolation Scheme10Isolation Scheme11Applications
variable {D μ β : ℝ}
def capTrial (A : Fin G × Fin m → ℕ) (T : Finset ℕ) (b I J C D ε : ℝ) :=
  ∃ w H, Trial A T b I J C ε w H ∧ ∀ d E, CorrCap d E A T w D

theorem cross_trials (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hu : b+2*δ < 1/2)
    (hI : mean (squareTest f) = I) (hi : 0 < I)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (hC : mean (paired f) = C) (s : Span) (dn : 0 ≤ D)
    (room : 2/b*C/I < D/(m:ℝ)^2) (ep : 0 < ε) :
    ∀ᶠ N in atTop, capTrial A (win s N) b I J C D ε := by
  let τ := min ε ((D/(m:ℝ)^2-2/b*C/I)/(1+D/(m:ℝ)^2))
  have pos : 0 < 1+D/(m:ℝ)^2 := by positivity
  have th : 0 < τ := lt_min ep (div_pos (sub_pos.mpr room) pos)
  have te : τ ≤ ε := min_le_left _ _
  have small : τ*(1+D/(m:ℝ)^2) ≤ D/(m:ℝ)^2-2/b*C/I :=
    (le_div_iff₀ pos).mp (min_le_right _ _)
  obtain ⟨j,h⟩ := (eventually_curry_iff.mp
    (actual_cross_stage e hpos hinj t hd hb hu hI hi hJ hC s th)).exists
  filter_upwards [h] with N pair
  obtain ⟨w,H,tr,p⟩ := pair
  exact ⟨w,H,⟨tr.1,tr.2.1.trans te,fun g i => (tr.2.2.1 g i).trans te,
    fun g i j ne => (tr.2.2.2 g i j ne).trans (add_le_add le_rfl te)⟩,
      cap_normalize dn tr p small⟩

theorem controlled_cross {T : ℕ → Finset ℕ} (hm : 0 < μ) (hb : 0 ≤ β)
    (p : Strict (G*m) b μ β I J C)
    (s : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, capTrial A (T N) b I J C D ε) :
    ∀ᶠ N in atTop, ∃ w : ℕ → ℝ, (∀ n ∈ T N, 0 ≤ w n) ∧
      ControlledMoments μ β (T N) w (count A) ∧ ∀ d E, CorrCap d E A (T N) w D := by
  by_contra! bad
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have c (n : ℕ) := (bad.and_eventually (s (e n) (by unfold e; positivity))).exists
  choose N hf hs using c
  choose w H ht caps using hs
  have cv {f : ℕ → ℝ} {x : ℝ} (h : ∀ n, |f n - x| ≤ e n) : Tendsto f atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by simpa using h n) he
  have t : SiteLimits A (T ∘ N) w H b I J C := by
    refine ⟨Eventually.of_forall fun n => (ht n).1,cv fun n => (ht n).2.1,
      fun g i => cv fun n => (ht n).2.2.1 g i,?_⟩
    intro g i j ne a ha
    filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn
    exact ((ht n).2.2.2 g i j ne).trans (by linarith)
  obtain ⟨n,nn,ok⟩ := (controlled_of_limits hm hb p t).exists
  obtain ⟨d,E,h⟩ := hf n (w n) nn ok
  exact h (caps n d E)

theorem sieve_controls_edges (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hu : b+2*δ < 1/2)
    (hI : mean (squareTest f) = I)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (hC : mean (paired f) = C) (s : Span) (dn : 0 ≤ D)
    (room : 2/b*C/I < D/(m:ℝ)^2) (hm : 0 < μ) (be : 0 ≤ β)
    (pass : Strict (G*m) b μ β I J C) :
    ∀ᶠ N in atTop, ∃ w : ℕ → ℝ, (∀ n ∈ win s N, 0 ≤ w n) ∧
      ControlledMoments μ β (win s N) w (count A) ∧
      ∀ d E, CorrCap d E A (win s N) w D :=
  controlled_cross hm be pass
    (fun _ ep => cross_trials e hpos hinj t hd hb hu hI pass.1 hJ hC s dn room ep)

theorem quadratic_edge_floor {d : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    {E : Finset (Edge G m)} {η : ℝ} (mp : 0 < m) (dp : 0 < D)
    (pos : 0 < ∑ n ∈ T, w n) (cap : CorrCap d ∅ A T w D)
    (sub : E ⊆ candidates d G m)
    (retain : η*(∑ n ∈ T, w n) ≤ ∑ e ∈ E, score A T w e) :
    η/D*(m:ℝ)^2 ≤ E.card := by
  have z := retain.trans (sum_le_sum (s:=E) (fun e h =>
    cap e (Finset.mem_sdiff.mpr ⟨sub h,notMem_empty _⟩)))
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,le_div_iff₀ (by positivity)] at z
  rw [div_mul_eq_mul_div,div_le_iff₀ dp]
  apply le_of_mul_le_mul_right _ pos
  linarith only [z]
end
end Erdos287.Scheme19Sparse
