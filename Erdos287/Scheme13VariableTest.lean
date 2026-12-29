import Erdos287.Scheme13Product

/-! The same change of variables for arbitrary window and cutoff parameters. -/
namespace Erdos287.Scheme13VariableTest
open MeasureTheory Real Filter Topology Scheme10Tensor Scheme10Kernel Scheme11SmoothKernel
open Scheme11Box Scheme12DoubleBox Scheme13ScaledTest Scheme13Models Scheme13Product
open Erdos287GapTheory Erdos287GapTheory.AffineSieve Maynard.Cube Transfer
open private mean_sq factor_cont factor_zero fold_one folded_cont wall_cont from Erdos287.Scheme13ScaledTest
noncomputable section
variable {W S δ : ℝ} {K n : ℕ}

def mapped (W S : ℝ) (K : ℕ) (δ : ℝ) (n : ℕ) (x : V K) :=
  approx W S n (fun i => x i / (δ/S))

theorem mapped_c1 (W S : ℝ) (K : ℕ) (δ : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (mapped W S K δ n) :=
  (approx_c1 _ _ _).comp (by fun_prop :
    ContDiff ℝ 1 (fun x : V K => fun i => x i / (δ/S)))

theorem test_mapped (hδ : 0 < δ) (hs : 0 < S) : Test (mapped W S K δ n) δ := by
  refine ⟨mapped_c1 _ _ _ _ _, fun x => approx_bounds n _,
    (fun x e => approx_symm n (fun i => x i / (δ/S)) e),?_⟩
  intro x hx
  apply approx_vanish
  rw [← Finset.sum_div,le_div_iff₀ (div_pos hδ hs),mul_div_cancel₀ _ hs.ne']
  exact hx

theorem mapped_I (hδ : 0 < δ) (hs : 0 < S) (hw : W-1 ≤ 1/(δ/S)) :
    mean (squareTest (mapped W S K δ n)) = approxMoment W S (δ/S) K 0 n :=
  mean_sq (n:=n) (div_pos hδ hs) hw (wall_cont _ _) K

theorem mapped_J (hδ : 0 < δ) (hs : 0 < S) (hw : W-1 ≤ 1/(δ/S)) (i : Fin K) :
    mean (fun x => mapped W S K δ n x * integrate i (mapped W S K δ n) x) =
      approxMoment W S (δ/S) K 1 n := by
  cases K with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [marginal_square (mapped_c1 _ _ _ _ _).continuous]
    let h := δ / S
    let w := factor W n
    let f := wall S n
    have hh : 0 < h := div_pos hδ hs
    change mean (fun x => (∫ t in (0:ℝ)..1, core (k+1) h w f (i.insertNth t x)) ^ 2) = _
    have val := marginal_core (f:=f) (w:=w) hh hw (factor_zero n) i
    simp_rw [val,mul_pow]
    have hm (g : V k → ℝ) : mean (fun x => h^2*g x) = h^2*mean g := integral_const_mul _ _
    rw [hm,mean_sq hh hw (folded_cont (factor_cont W n) (wall_cont S n))]
    change h^2 * (h^k * _) = h^(k+1+1) * fold W (fun y => w y ^ 2) k
      (fun y => fold W w 1 f y ^ 2) 0
    ring

theorem mapped_C {k : ℕ} (hδ : 0 < δ) (hs : 0 < S) (hw : W-1 ≤ 1/(δ/S)) :
    mean (paired (mapped W S (k+2) δ n)) = approxMoment W S (δ/S) (k+2) 2 n := by
  rw [paired_mean (mapped_c1 _ _ _ _ _)]
  let h := δ/S
  let w := factor W n
  let f := wall S n
  have hh : 0 < h := div_pos hδ hs
  have step (j : ℕ) (g : ℝ → ℝ) (x : V j) :
      first (core (j+1) h w g) x = h * core j h w (fold W w 1 g) x := by
    simpa only [first,front,Fin.insertNth_zero,cast_eq] using
      marginal_core (f:=g) hh hw (factor_zero n) 0 x
  have both (x : V k) : first (first (mapped W S (k+2) δ n)) x =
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
theorem smooth_strict {a : ℕ} {b μ β : ℝ} (hs : 0 < ceiling K a)
    (pass : Pass K a b δ μ β) :
    ∃ n, let V := approxMoment (breadth K a) (ceiling K a) (δ/ceiling K a) K
         Scheme11Product.Strict K b μ β (V 0 n) (V 1 n) (V 2 n) := by
  let V := approxMoment (breadth K a) (ceiling K a) (δ/ceiling K a) K
  have ht (j : ℕ) : Tendsto (V j) atTop (𝓝 (val K a δ j)) := approxMoment_tendsto hs K j
  obtain ⟨hi,hj,hlo,hhi⟩ := pass
  have h₁ := ((ht 0).const_mul μ).eventually_lt ((ht 1).const_mul (K:ℝ)) hlo
  have h₂ := (((ht 0).mul (ht 2)).const_mul (2/b)).eventually_lt
    (((ht 1).pow 2).const_mul β) hhi
  exact (((ht 0).eventually_const_lt hi).and (((ht 1).eventually_const_lt hj).and
    (h₁.and h₂))).exists

end
end Erdos287.Scheme13VariableTest
