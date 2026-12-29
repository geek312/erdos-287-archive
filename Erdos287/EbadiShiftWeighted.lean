import Erdos287.EbadiShiftCollapse
import Erdos287PrimeTheory.EbadiLocalDivisor

/-! Dilation of the local Möbius phase after exact radical extraction. -/
namespace Erdos287.EbadiCollapse
open Finset ArithmeticFunction AddCircle Erdos287PrimeTheory.EbadiLocal
open Erdos287PrimeTheory.ShiftedPairVariance
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 800000

def cut (D : ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ := if d ∈ Icc 1 D then w d else 0

theorem cut_abs {D : ℕ} {w : ℕ → ℝ} (hw : ∀ d ∈ Icc 1 D, |w d| ≤ 1)
    (b : ℕ) : |coeff (cut D w) b| ≤ 1 := by
  apply coeff_abs
  intro d
  unfold cut
  split
  next h => exact hw _ h
  · simp

theorem cut_support {D b : ℕ} {w : ℕ → ℝ} (nz : coeff (cut D w) b ≠ 0) : rad b ≤ D := by
  refine coeff_support _ ?_ nz
  intro d hd
  exact (mem_Icc.mp (of_not_not fun h => hd (if_neg h))).2

theorem cut_weight (D : ℕ) (w : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    divisorWeight D w n = ∑ d ∈ n.divisors, cut D w d := by
  have eq : (Icc 1 D).filter (fun d => d ∣ n) =
      n.divisors.filter (fun d => d ∈ Icc 1 D) := by
    ext d
    rw [mem_filter,mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,hn.ne'⟩,h.1⟩,fun h => ⟨h.2,h.1.1⟩⟩
  rw [divisorWeight,← sum_filter,eq,sum_filter]
  rfl

theorem weighted_collapse (D u v : ℕ) (w : ℕ → ℝ) (x : Circle₁) :
    weighted (Ioc u v) (fun n => (μ n:ℝ)*divisorWeight D w n) x =
      ∑ b ∈ Icc 1 v with rad b ≤ D,
        ((coeff (cut D w) b:ℝ):ℂ) *
        weighted (Ioc (u/b) (v/b)) (fun k => (μ k:ℝ)) (b • x) := by
  let F := fun n : ℕ => fourier (n:ℤ) x
  let c := fun d : ℕ => (cut D w d:ℂ)
  calc
    _ = ∑ n ∈ Ioc u v, F n * ((μ n:ℂ) * ∑ d ∈ n.divisors, c d) := by
      change (∑ n ∈ Ioc u v, ((μ n:ℝ)*divisorWeight D w n:ℝ)*F n) = _
      refine sum_congr rfl fun n hn => ?_
      have np : 0 < n := (Nat.zero_le u).trans_lt (mem_Ioc.mp hn).1
      rw [cut_weight D w np]
      simp only [Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_sum,c]
      rw [mul_comm]
    _ = _ := by
      rw [collapse_interval c F]
      have eq (b : ℕ) : coeff c b = ((coeff (cut D w) b:ℝ):ℂ) := by simp [coeff,c]
      simp_rw [eq]
      rw [sum_filter]
      refine sum_congr rfl fun b _ => ?_
      split
      next h =>
        congr 1
        change _ = ∑ k ∈ Ioc (u/b) (v/b), ((μ k:ℝ):ℂ) * fourier (k:ℤ) (b • x)
        refine sum_congr rfl fun k _ => ?_
        rw [Complex.ofReal_intCast,mul_comm]
        simp only [F,fourier_apply,mul_smul,natCast_zsmul]
      next h =>
        have z : coeff (cut D w) b = 0 := Classical.byContradiction fun ne => h (cut_support ne)
        simp [z]

theorem weighted_collapse_bound {D : ℕ} (u v : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ Icc 1 D, |w d| ≤ 1) (x : Circle₁) :
    ‖weighted (Ioc u v) (fun n => (μ n:ℝ)*divisorWeight D w n) x‖ ≤
      ∑ b ∈ Icc 1 v with rad b ≤ D,
        ‖weighted (Ioc (u/b) (v/b)) (fun k => (μ k:ℝ)) (b • x)‖ := by
  rw [weighted_collapse]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut_abs hw b)

end
end Erdos287.EbadiCollapse
