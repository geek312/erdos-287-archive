import Erdos287.Scheme16BilinearNorms

namespace Erdos287.Scheme17Outer
open Finset Real Scheme15Spectral
noncomputable section
set_option maxHeartbeats 600000

def character (y τ : ℝ) : ℂ := (y:ℂ) ^ (-(τ:ℂ)*Complex.I)

theorem character_norm {y : ℝ} (hy : 0 < y) (τ : ℝ) : ‖character y τ‖ = 1 := by
  rw [character, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

/-- One bump for every frequency, with an inner plateau strictly away from 1. -/
def plateau : ContDiffBump (3/2:ℝ) := ⟨3/10,2/5,by norm_num,by norm_num⟩
def test (x : ℝ) : ℂ := (plateau x : ℝ)

theorem plateau_one {x : ℝ} (h : x ∈ Set.Icc (6/5 : ℝ) (9/5)) :
    plateau x = 1 := by
  apply plateau.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq,abs_le]
  change -(3/10:ℝ) ≤ x-3/2 ∧ x-3/2 ≤ 3/10
  constructor <;> linarith [h.1,h.2]

theorem two_rescalings {y : ℝ} (h : y ∈ Set.Icc (1:ℝ) 2) :
    1 ≤ plateau (y/(5/6)) + plateau (y/(10/9)) := by
  rcases le_total y (3/2) with v|v
  · rw [plateau_one (x:=y/(5/6)) (by constructor <;> linarith [h.1])]
    exact le_add_of_nonneg_right plateau.nonneg
  · rw [plateau_one (x:=y/(10/9)) (by constructor <;> linarith [h.2])]
    exact le_add_of_nonneg_left plateau.nonneg

def SmoothCut (A : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ tsupport g ⊆ Set.Ioc 1 2 ∧
    ∀ n : ℕ, ∀ x : ℝ, ‖iteratedDeriv n g x‖ ≤ A n

theorem fixed_smooth : ∃ A : ℕ → ℝ, SmoothCut A test := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) test :=
    Complex.ofRealCLM.contDiff.comp (plateau.contDiff (n:=⊤))
  have eq : tsupport test = tsupport (⇑plateau) := by
    unfold tsupport
    congr 1
    ext x
    simp [Function.mem_support,test]
  have compact : ∀ n, HasCompactSupport (iteratedDeriv n test) := by
    intro n
    induction n with
    | zero =>
      rw [iteratedDeriv_zero]
      unfold HasCompactSupport
      rw [eq]; exact plateau.hasCompactSupport
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  choose A hA using fun n => (compact n).exists_bound_of_continuous
    (hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr (le_top (a:=(n:ℕ∞)))))
  refine ⟨A,hf,?_,hA⟩
  rw [eq,plateau.tsupport_eq]
  intro y hy
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hy
  change -(2/5:ℝ) ≤ y-3/2 ∧ y-3/2 ≤ 2/5 at hy
  constructor <;> linarith

/-- With the analytic top the old compact-support class is trivial. -/
theorem analytic_top_zero {A : ℕ → ℝ} {g : ℝ → ℂ} (h : Smooth A g) :
    g = 0 := by
  apply h.1.analyticOnNhd.eq_of_eventuallyEq (g:=0) analyticOnNhd_const (z₀:=0)
  filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with y ly
  by_contra e
  have inc : y ∈ tsupport g := subset_closure (show y ∈ Function.support g from e)
  exact (h.2.1 inc).1.not_ge (le_of_lt ly)

/-- The character is indexed by the original outer tuple. There is no need
for it to factor through the eventual image in the two long variables. -/
theorem outer_cauchy {ι : Type} (s T : Finset ι) (sub : s ⊆ T)
    (a F : ι → ℂ) (y z c d : ι → ℝ) (τ σ : ℝ)
    (pos : ∀ i ∈ s, 0 < y i ∧ 0 < z i)
    (core : ∀ i ∈ s, c i ∈ Set.Icc (6/5:ℝ) (9/5) ∧ d i ∈ Set.Icc (6/5:ℝ) (9/5)) :
    ‖∑ i ∈ s, a i * (character (y i) τ * character (z i) σ * F i)‖^2 ≤
    (∑ i ∈ s, ‖a i‖^2) * ∑ i ∈ T, plateau (c i) * plateau (d i) * ‖F i‖^2 := by
  have h : ‖∑ i ∈ s, a i * (character (y i) τ * character (z i) σ * F i)‖ ≤
      ∑ i ∈ s, ‖a i‖ * ‖F i‖ := by
    apply (norm_sum_le _ _).trans
    exact le_of_eq (sum_congr rfl fun i hi => by
      simp [character_norm (pos i hi).1,character_norm (pos i hi).2])
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  apply (sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖F i‖)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun i =>
    plateau (c i)*plateau (d i)*‖F i‖^2) sub (fun _ _ _ =>
      mul_nonneg (mul_nonneg plateau.nonneg plateau.nonneg) (sq_nonneg _)))
  exact le_of_eq (sum_congr rfl fun i hi => by
    rw [plateau_one (core i hi).1,plateau_one (core i hi).2,one_mul,one_mul])

end
end Erdos287.Scheme17Outer
