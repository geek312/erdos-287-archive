import Erdos287.Scheme13FarWindow

/-! Two fully quantified GRH implications. In the numerical statement
the sole analytic premise is the specified progression discrepancy. -/
namespace Erdos287.Scheme13ClosedGRHFar
open Real Scheme5 Scheme9Isolation Scheme12ExplicitFar Scheme12FarAssembly
open Scheme12FarCDF Scheme13FarWindow Scheme13SparseLayouts
noncomputable section

variable {C : ℝ} {x₀ E₀ h d X Y N : ℕ}

theorem tower_mono {i j : ℕ} (a : i ≤ j) : tower i ≤ tower j :=
  Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.pow_le_pow_right (by decide) a)

theorem allowance (hE : 40000 ≤ E₀) (hp : 1000*log (C+1) ≤ dy (E₀-1))
    (hn : tower E₀ ≤ N) : log (C+1) ≤ log N/1000 := by
  have u := log_onset_general (h:=E₀-1) (N:=N) (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ E₀)]
    exact hn)
  linarith only [hp,u]

theorem scales (grh : GRHPrimeDiscrepancyBound C x₀)
    (hE : 40000 ≤ E₀) (hc : 1000*log (C+1) ≤ dy (E₀-1)) (hx : x₀ ≤ tower E₀)
    (d : ℕ) (hd : selected d) :
    ∃ F : Layout d Scheme12SparseGrid.m, Good F ∧ ∀ N ≥ tower E₀, WindowBounds F N := by
  obtain ⟨F,hF⟩ := layouts_of_selected d hd
  exact ⟨F,hF,fun _ hn => window grh (allowance hE hc hn) (hx.trans hn)
    hF rfl (log_onset ((tower_mono hE).trans hn))⟩

theorem height_param (hh : 5262 ≤ h) (he : E₀ ≤ 2^h) {s : ℕ}
    (hs : s ≤ tower h*(tower E₀+1)+2^(7*tower h)) : s ≤ 2^(tower (h+1)) := by
  have hl : 3 ≤ (2:ℕ)^h := (show 3 ≤ (2:ℕ)^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hu : 8 ≤ tower h :=
    (show 8 ≤ (2:ℕ)^3 by decide).trans (Nat.pow_le_pow_right (by decide) hl)
  have hq : 2^E₀ ≤ tower h := Nat.pow_le_pow_right (by decide) he
  have eq : tower (h+1) = tower h*tower h := by
    unfold tower
    rw [pow_succ,mul_two,pow_add]
  rw [eq]
  exact height_step hu hq hs

/-- The top index h may be increased for arbitrary discrepancy constants.
The condition E₀ ≤ 2^h costs nothing when E₀ = 40000. -/
theorem explicit_far_isolation_of_grh_parametric
    (grh : GRHPrimeDiscrepancyBound C x₀) (hE : 40000 ≤ E₀)
    (hc : 1000*log (C+1) ≤ dy (E₀-1)) (hx : x₀ ≤ tower E₀)
    (hh : 5262 ≤ h) (he : E₀ ≤ 2^h)
    (hX : 2^(tower (h+1)) ≤ X) (hlo : 2*X ≤ Y) (hhi : Y ≤ 100*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  rintro ⟨ex,ey⟩
  refine isolate (N₀:=tower E₀) ?_ hX hlo hhi ex ey
  intro d sel
  obtain ⟨F,hF,b⟩ := scales grh hE hc hx d sel
  exact ⟨_,F,height_param hh he (start_le F hF.small hF.lower
    (hF.limit.trans (tower_mono hh))),supply F b⟩

theorem constant_one : 1000*log ((1:ℝ)+1) ≤ dy (40000-1) := by
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+1)
  refine le_trans ?_ (dy_mono (by decide : 10 ≤ 40000-1))
  rw [show dy 10 = 1024 by norm_num [dy]]
  linarith only [b]

theorem onset_general {k : ℕ} (hk : 6 ≤ k) : 10^10 ≤ tower k := by
  have a : 34 ≤ (2:ℕ)^k := (show 34 ≤ (2:ℕ)^6 by decide).trans
    (Nat.pow_le_pow_right (by decide) hk)
  exact (show 10^10 ≤ (2:ℕ)^34 by decide).trans (Nat.pow_le_pow_right (by decide) a)

theorem onset_ten : 10^10 ≤ tower 40000 := onset_general (by decide)

/-- For the prescribed discrepancy constant the numerical start is explicit. -/
theorem explicit_far_isolation_of_grh
    (grh : Scheme9Isolation.GRHPrimeDiscrepancyBound 1 (10^10))
    {X Y : ℕ} (hX : 2^(Scheme12ExplicitFar.tower 5263) ≤ X)
    (hlo : 2*X ≤ Y) (hhi : Y ≤ 100*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  rintro ⟨ex,ey⟩
  refine Scheme12FarAssembly.far_isolation ?_ hX hlo hhi ex ey
  intro d sel
  obtain ⟨F,hF,b⟩ := scales grh le_rfl constant_one onset_ten d sel
  exact ⟨_,F,hF.small,hF.lower,hF.limit,b⟩

end
end Erdos287.Scheme13ClosedGRHFar
