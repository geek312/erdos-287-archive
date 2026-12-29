import Erdos287.Scheme12Abel
import Erdos287.Scheme12Presieve

/-! Dilation on the compact cube and the iterated integral of the product test. -/
namespace Erdos287.Scheme13ScaledTest
open MeasureTheory Real Scheme10Tensor Scheme10Kernel Scheme11SmoothKernel
open Scheme11Applications Scheme11Box Scheme12DoubleBox
open Erdos287GapTheory Erdos287GapTheory.AffineSieve Maynard.Cube Transfer
noncomputable section

variable {K n : ℕ} {δ W h : ℝ} {w f : ℝ → ℝ}

def scaledTest (K : ℕ) (δ : ℝ) (n : ℕ) (x : V K) : ℝ :=
  approx (width K) (cap K) n (fun i => x i / (δ / cap K))

theorem scaled_c1 (K : ℕ) (δ : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (scaledTest K δ n) := by
  exact (approx_c1 _ _ _).comp (by fun_prop :
    ContDiff ℝ 1 (fun x : V K => fun i => x i / (δ / cap K)))

theorem scaled_bounds (x : V K) : 0 ≤ scaledTest K δ n x ∧ scaledTest K δ n x ≤ 1 :=
  approx_bounds _ _

theorem scaled_symm (x : V K) (e : Equiv.Perm (Fin K)) :
    scaledTest K δ n (x ∘ e) = scaledTest K δ n x :=
  approx_symm _ (fun i => x i / (δ / cap K)) e

theorem scaled_vanish (hδ : 0 < δ) (hs : 0 < cap K)
    (x : V K) (hx : δ ≤ ∑ i, x i) : scaledTest K δ n x = 0 := by
  apply approx_vanish
  rw [← Finset.sum_div, le_div_iff₀ (div_pos hδ hs), mul_div_cancel₀ _ hs.ne']
  exact hx

theorem scaled_simplex (hδ : 0 < δ) (hu : δ ≤ 1) (hs : 0 < cap K) :
    simplexSupport (scaledTest K δ n) :=
  fun x _ hx => scaled_vanish hδ hs x (hu.trans hx.le)

theorem width_bound (hδ : 0 < δ) (hu : δ ≤ 1) (hs : 0 < cap K) :
    width K - 1 ≤ 1 / (δ / cap K) := by
  rw [one_div, inv_div]
  by_cases hw : 1 < width K
  · have hp : 0 < width K := by linarith
    have hq : 0 < 1-1/width K := sub_pos.mpr ((div_lt_one hp).mpr hw)
    have hz : 1 ≤ log (width K)/(1-1/width K) := by
      rw [le_div_iff₀ hq, one_mul, one_div]
      exact one_sub_inv_le_log_of_pos hp
    have hd : 0 < drift (width K) := div_pos (by linarith) hp
    have h : width K - 1 ≤ cap K := by
      unfold cap
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hd.le) hp.le]
    exact h.trans (le_div_self hs.le hδ hu)
  · exact (sub_nonpos.mpr (le_of_not_gt hw)).trans (by positivity)

private theorem factor_cont (W : ℝ) (n : ℕ) : Continuous (factor W n) := by
  have r : Continuous (ramp n) := by unfold ramp; fun_prop
  apply Continuous.div (r.mul (r.comp (by fun_prop : Continuous (fun x : ℝ => W-1-x))))
    (continuous_const.add (continuous_id.mul r))
  intro x
  change 1 + x * ramp n x ≠ 0
  by_cases hn : x ≤ 0
  · have z : ramp n x = 0 := smoothTransition.zero_of_nonpos
      (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
    simp [z]
  · have p : 0 ≤ ramp n x := smoothTransition.nonneg _
    have := lt_of_not_ge hn
    positivity

private theorem wall_cont (S : ℝ) (n : ℕ) : Continuous (wall S n) := by
  unfold wall ramp
  fun_prop

private theorem factor_zero (n : ℕ) (x : ℝ) (hx : x ∉ Set.Icc 0 (W-1)) :
    factor W n x = 0 := by
  have hz (r : ℝ) (hr : r ≤ 0) : ramp n r = 0 :=
    smoothTransition.zero_of_nonpos (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  simp only [Set.mem_Icc,not_and] at hx
  by_cases h : 0 ≤ x
  · simp [factor,hz (W-1-x) (sub_nonpos.mpr (lt_of_not_ge (hx h)).le)]
  · simp [factor,hz x (le_of_not_ge h)]

private theorem scale_one (hh : 0 < h) (hw : W-1 ≤ 1/h)
    (g : ℝ → ℝ) (hg : ∀ x ∉ Set.Icc 0 (W-1), g x = 0) :
    (∫ t in (0:ℝ)..1, g (t/h)) = h * ∫ t in Set.Icc 0 (W-1), g t := by
  rw [intervalIntegral.integral_comp_div g hh.ne', zero_div, smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity : 0 ≤ 1/h),
    ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun x hx => hg x fun h' => hx ⟨h'.1,h'.2.trans hw⟩

def core (k : ℕ) (h : ℝ) (w f : ℝ → ℝ) (x : V k) :=
  f (∑ i, x i / h) * ∏ i, w (x i / h)

private theorem core_cont (k : ℕ) (hc : Continuous w) (hf : Continuous f) :
    Continuous (core k h w f) := by unfold core; fun_prop

private theorem folded_cont (hc : Continuous w) (hf : Continuous f) :
    Continuous (fold W w 1 f) := by
  apply continuous_parametric_integral_of_continuous
    (f:=fun x y => f (x+y)*w y) _ isCompact_Icc
  unfold Function.uncurry
  fun_prop

theorem marginal_core (hh : 0 < h) (hw : W-1 ≤ 1/h)
    (hz : ∀ x ∉ Set.Icc 0 (W-1), w x = 0)
    (i : Fin (K+1)) (x : V K) :
    (∫ t in (0:ℝ)..1, core (K+1) h w f (i.insertNth t x)) =
      h * core K h w (fold W w 1 f) x := by
  let y := ∑ j, x j / h
  let z := ∏ j, w (x j / h)
  have s (t : ℝ) : core (K+1) h w f (i.insertNth t x) = f (y+t/h) * w (t/h) * z := by
    unfold core
    rw [Fin.sum_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    dsimp [y,z]
    rw [add_comm, mul_assoc]
  simp_rw [s]
  rw [intervalIntegral.integral_mul_const,
    scale_one hh hw (fun t => f (y+t)*w t) (by intro t ht; simp [hz t ht]),mul_assoc]
  rfl

private theorem fold_one (k : ℕ) : fold W w k (fold W w 1 f) = fold W w (k+1) f := by
  induction k with
  | zero => rfl
  | succ k ih => funext x; rw [fold,ih]; rfl

theorem mean_core (hh : 0 < h) (hw : W-1 ≤ 1/h) (hc : Continuous w)
    (hz : ∀ x ∉ Set.Icc 0 (W-1), w x = 0) (hf : Continuous f) (k : ℕ) :
    mean (core k h w f) = h^k * fold W w k f 0 := by
  induction k generalizing f with
  | zero => simp [mean,core,fold,Real.volume_Icc_pi,Measure.real]
  | succ k ih =>
    rw [split_inner (0 : Fin (k+1)) (core_cont _ hc hf)]
    simp_rw [marginal_core hh hw hz]
    have hmul (g : V k → ℝ) : mean (fun x => h*g x) = h*mean g := integral_const_mul _ _
    rw [hmul,ih (folded_cont hc hf),fold_one,pow_succ]
    ring

private theorem core_sq (k : ℕ) (h : ℝ) (w f : ℝ → ℝ) (x : V k) :
    core k h w f x ^ 2 = core k h (fun y => w y ^ 2) (fun y => f y ^ 2) x := by
  simp only [core, mul_pow, Finset.prod_pow]

private theorem mean_sq (hh : 0 < h) (hw : W-1 ≤ 1/h)
    (hf : Continuous f) (k : ℕ) :
    mean (fun x => core k h (factor W n) f x ^ 2) =
      h^k * fold W (fun y => factor W n y^2) k (fun y => f y^2) 0 := by
  simp_rw [core_sq]
  exact mean_core hh hw ((factor_cont _ _).pow 2)
    (fun x hx => by simp [factor_zero n x hx]) (hf.pow 2) k

theorem scaled_I (hδ : 0 < δ) (hu : δ ≤ 1) (hs : 0 < cap K) :
    mean (squareTest (scaledTest K δ n)) = smoothValue K δ 0 n := by
  exact mean_sq (n:=n) (div_pos hδ hs) (width_bound hδ hu hs) (wall_cont _ _) K

theorem scaled_J (hδ : 0 < δ) (hu : δ ≤ 1) (hs : 0 < cap K) (i : Fin K) :
    mean (fun x => scaledTest K δ n x * integrate i (scaledTest K δ n) x) =
      smoothValue K δ 1 n := by
  cases K with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [marginal_square (scaled_c1 _ _ _).continuous]
    let W := width (k+1)
    let S := cap (k+1)
    let h := δ / S
    let w := factor W n
    let f := wall S n
    have hh : 0 < h := div_pos hδ hs
    have hw : W-1 ≤ 1/h := width_bound hδ hu hs
    change mean (fun x => (∫ t in (0:ℝ)..1, core (k+1) h w f (i.insertNth t x)) ^ 2) = _
    have val := marginal_core (f:=f) (w:=w) hh hw (factor_zero n) i
    simp_rw [val,mul_pow]
    have hm (g : V k → ℝ) : mean (fun x => h^2*g x) = h^2*mean g := integral_const_mul _ _
    rw [hm,mean_sq hh hw (folded_cont (factor_cont W n) (wall_cont S n))]
    change h^2 * (h^k * _) = h^(k+1+1) * fold W (fun y => w y ^ 2) k
      (fun y => fold W w 1 f y ^ 2) 0
    ring

def first {k : ℕ} (g : V (k+1) → ℝ) (x : V k) :=
  ∫ t in (0:ℝ)..1, g (front t x)

private theorem head_cont {k : ℕ} {g : V (k+1) → ℝ} (hg : Continuous g) :
    Continuous (first g) := by
  have h : Continuous (fun x : V k => ∫ t in Set.Icc (0:ℝ) 1, g ((0:Fin (k+1)).insertNth t x)) :=
    continuous_parametric_integral_of_continuous (f:=fun x t => g ((0:Fin (k+1)).insertNth t x))
      (hg.comp (continuous_snd.finInsertNth (A:=fun _ => ℝ) (0 : Fin (k+1)) continuous_fst)) isCompact_Icc
  unfold first
  simpa only [front,Fin.insertNth_zero,cast_eq,
    intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc] using h

private theorem mean_first {k : ℕ} {g : V (k+1) → ℝ} (hg : Continuous g) :
    mean g = mean (first g) := by
  rw [split_inner 0 hg]
  simp only [Fin.insertNth_zero,cast_eq]
  rfl

theorem paired_mean {k : ℕ} {g : V (k+2) → ℝ} (hg : ContDiff ℝ 1 g) :
    mean (paired g) = mean (fun x => first (first g) x ^ 2) := by
  have t := (paired_smooth hg).continuous
  rw [mean_first t,mean_first (head_cont t),mean_first (head_cont (head_cont t)),
    mean_first (head_cont (head_cont (head_cont t)))]
  congr 1; funext x
  simp only [first,paired,front,Fin.cons_zero,Fin.tail_cons,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,pow_two]

theorem scaled_C {k : ℕ} (hδ : 0 < δ) (hu : δ ≤ 1) (hs : 0 < cap (k+2)) :
    mean (paired (scaledTest (k+2) δ n)) = smoothValue (k+2) δ 2 n := by
  rw [paired_mean (scaled_c1 _ _ _)]
  let W := width (k+2)
  let S := cap (k+2)
  let h := δ/S
  let w := factor W n
  let f := wall S n
  have hh : 0 < h := div_pos hδ hs
  have hw : W-1 ≤ 1/h := width_bound hδ hu hs
  have step (j : ℕ) (g : ℝ → ℝ) (x : V j) :
      first (core (j+1) h w g) x = h * core j h w (fold W w 1 g) x := by
    simpa only [first,front,Fin.insertNth_zero,cast_eq] using
      marginal_core (f:=g) hh hw (factor_zero n) 0 x
  have both (x : V k) : first (first (scaledTest (k+2) δ n)) x =
      h^2 * core k h w (fold W w 2 f) x := by
    change first (first (core (k+2) h w f)) x = _
    conv_lhs => rw [first]; arg 1; ext t; rw [step]
    rw [intervalIntegral.integral_const_mul]
    change h * first (core (k+1) h w (fold W w 1 f)) x = _
    rw [step,fold_one 1,← mul_assoc,← pow_two]
  simp_rw [both,mul_pow]
  have hm (g : V k → ℝ) : mean (fun x => (h^2)^2*g x) = (h^2)^2*mean g :=
    integral_const_mul _ _
  have cf : Continuous (fold W w 2 f) := by
    rw [← fold_one 1]
    exact folded_cont (factor_cont _ _) (folded_cont (factor_cont _ _) (wall_cont _ _))
  rw [hm,mean_sq hh hw cf]
  change (h^2)^2 * (h^k * _) = h^(k+2+2) * fold W (fun y => w y ^ 2) k
    (fun y => fold W w 2 f y ^ 2) 0
  ring

end
end Erdos287.Scheme13ScaledTest
