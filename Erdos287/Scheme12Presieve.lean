import Erdos287.Scheme12Transfer

/-! Removing a polynomial fixed-presieve error before the large-N limit.
The weights and their masses are allowed to depend on both indices. -/
namespace Erdos287.Scheme12Presieve
open Filter Topology Finset Scheme11GroupLimits Scheme12Transfer
noncomputable section
variable {G m : ℕ} {A : Fin G × Fin m → ℕ} {T : ℕ → Finset ℕ}
  {b I J C B : ℝ}

theorem choose_presieve
    (s : ∀ᶠ d : ℕ in atTop, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, ∃ w H, Trial A (T N) b I J C (B/d+err N) w H) :
    Approximation A T b I J C := by
  intro ε he
  have p : 0 < ε/2 := by linarith
  have gt := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (B/(ε/2))
  obtain ⟨d,⟨f,hf,hs⟩,hd,h⟩ := (s.and ((eventually_gt_atTop 0).and gt)).exists
  have l : B/d ≤ ε/2 := (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ p).mp h)
  filter_upwards [hs,hf.eventually (gt_mem_nhds p)] with N g k
  obtain ⟨w,H,pos,ma,one,two⟩ := g
  have u : B/d+f N ≤ ε := by linarith
  exact ⟨w,H,pos,ma.trans u,fun g i => (one g i).trans u,
    fun g i j h => (two g i j h).trans (add_le_add le_rfl u)⟩

end
end Erdos287.Scheme12Presieve

