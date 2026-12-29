import Erdos287PrimeTheory.ArityCantor
import Erdos287PrimeTheory.ArityPlacement

/-! Finite exclusion, bounded-ratio holes and logarithmic density for the
set of exceptional lengths in the original Egyptian fraction problem. -/
namespace Erdos287PrimeTheory

open Erdos287GapTheory Real Filter
open scoped Topology

/-- Every multiplicative window of a fixed width contains an arity-free
closed interval of endpoint ratio 17/16. -/
def ArityBoundedRatioHoles : Prop :=
  ∃ Γ > (1:ℝ), ∀ X : ℝ, 0 ≤ X → ∃ Z : ℝ,
    X ≤ Z ∧ (17/16:ℝ)*Z ≤ Γ*X ∧
      ∀ k : ℕ, Z ≤ k → (k:ℝ) ≤ (17/16:ℝ)*Z → k ∉ ExceptionalLengths

theorem arity_bounded_ratio_of_porosity (h : ArityLogPorosity) : ArityBoundedRatioHoles := by
  obtain ⟨c,hc,H₀,hH,v₀,por⟩ := h
  let r : ℝ := 17/16
  have rpos : 0 < r := by norm_num [r]
  let H := max H₀ (log r/c)
  have Hpos : 0 < H := hH.trans_le (le_max_left ..)
  have span : log r ≤ c*H := by
    have hh := (div_le_iff₀ hc).mp (show log r/c ≤ H from le_max_right ..)
    linarith
  let V := max v₀ (exp H)
  have Vpos : 0 < V := (exp_pos H).trans_le (le_max_right ..)
  have Hhole (Y : ℝ) (hy : exp V ≤ Y) :
      ∃ Z : ℝ, Y ≤ Z ∧ r*Z ≤ exp H*Y ∧
        ∀ k : ℕ, Z ≤ k → (k:ℝ) ≤ r*Z → k ∉ ExceptionalLengths := by
    have yp : 0 < Y := (exp_pos _).trans_le hy
    have ylog : V ≤ log Y := (le_log_iff_exp_le yp).mpr hy
    have lpos := Vpos.trans_le ylog
    obtain ⟨x,hx₁,hx₂,empty⟩ := por (log Y) H ((le_max_left ..).trans ylog)
      (le_max_left ..) ((le_log_iff_exp_le lpos).mpr ((le_max_right ..).trans ylog))
    have er : exp (x+log r) = r*exp x := by rw [exp_add,exp_log rpos,mul_comm]
    have ey : exp (log Y+H) = exp H*Y := by rw [exp_add,exp_log yp,mul_comm]
    refine ⟨exp x,by simpa [exp_log yp] using exp_le_exp.mpr hx₁,?_,?_⟩
    · rw [← er,← ey]
      exact exp_le_exp.mpr (by linarith)
    · intro k hlo hhi hk
      have kp : (0:ℝ) < k := (exp_pos x).trans_le hlo
      apply empty k hk
      refine ⟨(le_log_iff_exp_le kp).mpr hlo,?_⟩
      apply (log_le_iff_le_exp kp).mpr
      exact hhi.trans (er ▸ exp_le_exp.mpr (by linarith : x+log r ≤ x+c*H))
  let Γ := max r (exp H * exp V)
  have Γr : r ≤ Γ := le_max_left .. 
  have Γ₁ : 1 < Γ := (show 1 < r by norm_num [r]).trans_le Γr
  have HΓ : exp H ≤ Γ := by
    have hh := mul_le_mul_of_nonneg_left ((Real.one_le_exp_iff).mpr Vpos.le) (exp_pos H).le
    exact (by simpa using hh : exp H ≤ exp H*exp V).trans (le_max_right ..)
  refine ⟨Γ,Γ₁,?_⟩
  intro X hX
  by_cases small : X < 1
  · refine ⟨X,le_rfl,mul_le_mul_of_nonneg_right Γr hX,?_⟩
    intro k _ hu
    have hr : r*X < 2 := by dsimp [r]; linarith
    have kl : k < 2 := by exact_mod_cast hu.trans_lt hr
    exact exceptional_arity_excluded (by omega)
  by_cases large : exp V ≤ X
  · obtain ⟨Z,h₁,h₂,he⟩ := Hhole X large
    exact ⟨Z,h₁,h₂.trans (mul_le_mul_of_nonneg_right HΓ hX),he⟩
  obtain ⟨Z,h₁,h₂,he⟩ := Hhole (exp V) le_rfl
  have GX : Γ ≤ Γ*X := by
    simpa using mul_le_mul_of_nonneg_left (le_of_not_gt small) (by linarith : 0 ≤ Γ)
  exact ⟨Z,(le_of_not_ge large).trans h₁,h₂.trans ((le_max_right ..).trans GX),he⟩

def AritySpaceConclusion : Prop :=
  (∀ k ∈ Finset.Icc 2 (2*10^200), k ∉ ExceptionalLengths) ∧
  ArityBoundedRatioHoles ∧
  (∃ C > (0:ℝ), ∃ η > (0:ℝ), ∀ X : ℕ, 16 ≤ X →
      arityMass X ≤ C*log X/(log (log X))^η) ∧
  Tendsto (fun X : ℕ => arityMass X / log X) atTop (𝓝 0)

/-- For any tree height whose uniform two-prime supply is available. -/
theorem arity_space_synthesis_of_supply (d : ℕ) (h : ConstellationSupply d) :
    AritySpaceConclusion := by
  have p : ArityLogPorosity := arity_log_holes_of_supply d h
  exact ⟨fun _ hk => exceptional_arity_excluded (Finset.mem_Icc.mp hk).2,
    arity_bounded_ratio_of_porosity p,arity_density_of_porosity p,
    arity_log_density_zero_of_porosity p⟩

/-- The 400-form specialization, with only the uniform constellation input. -/
theorem arity_space_synthesis (h : ConstellationSupply400) : AritySpaceConclusion :=
  arity_space_synthesis_of_supply 399 h

end Erdos287PrimeTheory
