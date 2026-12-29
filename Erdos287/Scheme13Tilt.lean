import Erdos287.Scheme13BoxLaw

namespace Erdos287.Scheme13Tilt
open Finset MeasureTheory Real Erdos287GapTheory.AffineSieve
open Scheme12FarCDF Scheme10.KernelBox Scheme13BoxLaw
noncomputable section

variable {P : ℕ} {N h W : ℝ}

theorem g_anti : AntitoneOn g (Set.Icc 0 (W-1)) := by
  intro a ha b _ hab
  exact one_div_le_one_div_of_le (by linarith [ha.1]) (by linarith)

theorem tilted_anti (hw : 1 < W) :
    AntitoneOn (fun y => exp (y/W) * (g y)^2) (Set.Icc 0 (W-1)) := by
  intro a ha b hb hab
  have wp : 0 < W := by linarith
  have hp : 0 < 1+a := by linarith [ha.1]
  have hq : 0 < 1+b := by linarith
  have x : (1+a)/(1+b) ≤ exp (a/W - b/W) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb.2)]
  rw [exp_sub,div_le_div_iff₀ hq (exp_pos _)] at x
  have e : exp (b/W) * g b ≤ exp (a/W) * g a := by
    unfold g
    field_simp
    simpa only [mul_comm] using x
  simp only [sq,← mul_assoc]
  exact mul_le_mul e (g_anti ha hb hab) (g_nonneg hb.1)
    (mul_nonneg (exp_pos _).le (g_nonneg ha.1))

def drift (W : ℝ) := (log W / (1-1/W) - 1 + 3/5)/W

structure Moments (P : ℕ) (N h W : ℝ) : Prop where
  first : log W - 1/dy 5000 ≤ total P N (value N h W)/(residueDensity P*log N*h)
  second : |total P N (fun r => value N h W r ^ 2)/(residueDensity P*log N*h) -
      (1-1/W)| ≤ 1/dy 5000
  tilted : total P N (fun r => tilted N h W r * value N h W r ^ 2) /
     (residueDensity P*log N*h) ≤ (1-1/W) * exp (drift W) + 1/dy 5000

theorem three_moments (hnn : 0 ≤ N) (hp : 0 < P) (hl : log P ≤ dy 7100)
    (hx : dy 39999 ≤ log N) (hs : 1/dy 890 ≤ h) (hw : 1 < W)
    (hc : h*(W-1) ≤ 1) : Moments P N h W := by
  have gm : Measurable g := by unfold g; fun_prop
  have g0 : g 0 = 1 := by simp [g]
  have step := @compare_cut P N h W hnn hp hl hx hs hw hc
  constructor
  · have u := @step g g_cont gm g_anti g0 (fun _ hy => g_nonneg hy.1)
    rw [box_first hw] at u
    unfold value
    exact sub_le_iff_le_add'.mpr (by linarith only [(abs_le.mp u).1])
  · have u := @step (fun y => (g y)^2) (g_cont.pow 2) (gm.pow_const 2)
      (fun _ ha _ hb h => pow_le_pow_left₀ (g_nonneg hb.1) (g_anti ha hb h) _)
      (by rw [g0,one_pow]) (fun _ _ => sq_nonneg _)
    have e : cut N h W (fun y => (g y)^2) = fun r => value N h W r ^ 2 := by
      funext r
      unfold value cut
      split <;> simp
    rw [e,box_second hw] at u
    exact u
  · have u := @step (fun y => exp (y/W)*(g y)^2)
      ((Real.continuous_exp.comp_continuousOn (continuousOn_id.div_const W)).mul (g_cont.pow 2)) (by fun_prop)
      (tilted_anti hw) (by simp [g0]) (fun _ _ => by positivity)
    have e : cut N h W (fun y => exp (y/W)*(g y)^2) =
        fun r => tilted N h W r * value N h W r ^ 2 := by
      funext r
      unfold value cut tilted
      split <;> simp
    rw [e] at u
    unfold drift
    linarith only [(abs_le.mp u).2,box_mgf hw]

end
end Erdos287.Scheme13Tilt
