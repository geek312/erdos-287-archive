import Erdos287.Scheme11GroupLimits
import Erdos287.Scheme11UnconditionalIsolation
import Erdos287.Scheme11SmoothApplications
import Erdos287.Scheme11EntropyLock

/-! Fixed presieve first, then the sample size. Strict moment margins
require arbitrarily accurate trials, without convergence for any one
presieve. The exceptional-sequence proof permits a separate weight and
normalization at every tolerance and sample size. -/
namespace Erdos287.Scheme12Transfer
open Filter Topology Finset Scheme5 Scheme9Isolation Scheme11Applications
  Scheme11GroupLimits Scheme11Product Scheme10Isolation
noncomputable section

variable {G m L : ℕ} {b δ μ β I J C : ℝ}
  {A : Fin G × Fin m → ℕ} {T : ℕ → Finset ℕ}

def Trial (A : Fin G × Fin m → ℕ) (T : Finset ℕ) (b I J C ε : ℝ)
    (w : ℕ → ℝ) (H : ℝ) : Prop :=
  (0 < H ∧ ∀ n ∈ T, 0 ≤ w n) ∧
  |(∑ n ∈ T, w n)/H - 1| ≤ ε ∧
  (∀ g i, |(∑ n ∈ T, w n * (hit A n g i : ℝ))/H - J/I| ≤ ε) ∧
  (∀ g i j, i ≠ j → (∑ n ∈ T, w n * (hit A n g i : ℝ) *
    (hit A n g j : ℝ))/H ≤ (2/b)*C/I + ε)

def Approximation (A : Fin G × Fin m → ℕ) (T : ℕ → Finset ℕ) (b I J C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∃ w H, Trial A (T N) b I J C ε w H

theorem controlled_of_approximation (hm : 0 < μ) (hb : 0 ≤ β)
    (p : Strict (G*m) b μ β I J C) (s : Approximation A T b I J C) :
    ∀ᶠ N in atTop, ∃ w : ℕ → ℝ, (∀ n ∈ T N, 0 ≤ w n) ∧
      ControlledMoments μ β (T N) w (count A) := by
  by_contra! bad
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have c (n : ℕ) := (bad.and_eventually (s (e n) (by unfold e; positivity))).exists
  choose N hf hs using c
  choose w H ht using hs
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
  exact hf n (w n) nn ok

def Trials (A : Fin G × Fin m → ℕ) (T : ℕ → Finset ℕ) (b δ : ℝ) : Prop :=
  ∀ᶠ n in atTop, let V := smoothValue (G*m) δ
                Approximation A T b (V 0 n) (V 1 n) (V 2 n)

theorem smooth_trials (hm : 0 < μ) (hb : 0 ≤ β)
    (p : SmoothPass (G*m) b δ μ β) (s : Trials A T b δ) :
    ∀ᶠ N in atTop, ∃ w : ℕ → ℝ, (∀ n ∈ T N, 0 ≤ w n) ∧
      ControlledMoments μ β (T N) w (count A) := by
  obtain ⟨n,hn,sn⟩ := (p.and s).exists
  exact controlled_of_approximation hm hb hn.2.2.2.2.2 sn

set_option maxHeartbeats 1250000 in
theorem grid_of_trials (F : Grid L m) (φ : Fin G → Fin L) (hm : 0 < μ) (hb : 0 ≤ β)
    (p : SmoothPass (G*m) b δ μ β)
    (s : Trials (fun z : Fin G × Fin m => F.slope (φ z.1) z.2) sampleWindow b δ) :
    ∃ N₀, MomentSupply F φ N₀ μ β :=
  by
    obtain ⟨N₀,h⟩ := eventually_atTop.mp (smooth_trials hm hb p s)
    refine ⟨N₀,fun N hN => ?_⟩
    exact h N hN

end
end Erdos287.Scheme12Transfer
