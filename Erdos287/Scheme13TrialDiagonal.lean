import Erdos287.Scheme11MidpointApplication
import Erdos287.Scheme12Transfer

/-! A single sequence of trials with decreasing tolerances at all
sufficiently large N, rather than a subsequence of sample sizes. -/
namespace Erdos287.Scheme13TrialDiagonal
open Filter Topology Finset Scheme11GroupLimits Scheme12Transfer
open scoped Classical
noncomputable section

theorem site_limits {G m : ℕ} {A : Fin G × Fin m → ℕ} {T : ℕ → Finset ℕ}
    {b I J C : ℝ} (h : Approximation A T b I J C) :
    ∃ w H, SiteLimits A T w H b I J C := by
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  let Q (N n : ℕ) (z : (ℕ → ℝ) × ℝ) := Trial A (T N) b I J C (ε n) z.1 z.2
  let ok (N n : ℕ) := ∃ z, Q N n z
  have avail (n : ℕ) : ∀ᶠ N in atTop, ok N n := by
    filter_upwards [h (ε n) (by unfold ε; positivity)] with N hN
    obtain ⟨w,H,ht⟩ := hN
    exact ⟨(w,H),ht⟩
  let j (N : ℕ) := Nat.findGreatest (ok N) N
  have top : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n,avail n] with N hn ht
    exact Nat.le_findGreatest hn ht
  let z (N : ℕ) := if hv : ok N (j N) then Classical.choose hv else (0,0)
  have ht : ∀ᶠ N in atTop, Q N (j N) (z N) := by
    filter_upwards [avail 0] with N hn
    have hv : ok N (j N) := Nat.findGreatest_spec (Nat.zero_le _) hn
    rw [show z N = Classical.choose hv by dsimp only [z]; rw [dif_pos hv]]
    exact Classical.choose_spec hv
  have he : Tendsto (fun N => ε (j N)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp top
  have cv {f : ℕ → ℝ} {x : ℝ} (hf : ∀ᶠ n in atTop, |f n - x| ≤ ε (j n)) :
      Tendsto f atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (by simpa using hf) he
  refine ⟨fun N => (z N).1,fun N => (z N).2,ht.mono fun _ ha => ha.1,
    cv (ht.mono fun _ ha => ha.2.1),fun g i => cv (ht.mono fun _ ha => ha.2.2.1 g i),?_⟩
  intro g i l ne a ha
  filter_upwards [ht,he.eventually (gt_mem_nhds (sub_pos.mpr ha))] with N hu hv
  exact (hu.2.2.2 g i l ne).trans (by linarith)

end
end Erdos287.Scheme13TrialDiagonal
