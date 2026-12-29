import Erdos287.Scheme14FourierDefs

namespace Erdos287.Scheme14Completion
open Finset Real Scheme14Fourier
noncomputable section
set_option maxHeartbeats 900000

variable {D : ℕ} [NeZero D] {ρ C B h : ℝ} {U : Finset ℕ}

/-- Bounding each argument and the cubic sum at the outer frequency suffices. -/
theorem low_budget (hp : 0 ≤ ρ) (hb : |h| ≤ B)
    (unit : ∀ n ∈ U, 2 * π * (B/n) ≤ 1)
    (cubic : ρ * ∑ n ∈ U, (2 * π * (B/n))^3 ≤ 1) :
    (∀ n ∈ U, |2 * π * (h/n)| ≤ 1) ∧
      ρ * ∑ n ∈ U, |2 * π * (h/n)|^3 ≤ 1 := by
  have le (n : ℕ) : |2 * π * (h/n)| ≤ 2 * π * (B/n) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*π),abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) (by positivity)
  refine ⟨fun n hn => (le n).trans (unit n hn), le_trans ?_ cubic⟩
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    pow_le_pow_left₀ (abs_nonneg _) (le i) _) hp

theorem positive_sum (f : ZMod D → ℂ) (zero : f 0 = 1)
    (bound : log D < C)
    (per : ∀ t : ZMod D, 0 ≤ (f t).re ∨ ‖f t‖ ≤ exp (-C)) :
    0 < (∑ t : ZMod D, f t).re := by
  classical
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have small : (D:ℝ)*exp (-C) < 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
    exact (log_lt_iff_lt_exp dp).mp bound
  have p : ∀ t : ZMod D,
      (if t = 0 then (1:ℝ) else 0) - exp (-C) ≤ (f t).re := by
    intro t
    by_cases ht : t = 0
    · rw [ht,zero,if_pos rfl,Complex.one_re]
      linarith [exp_pos (-C)]
    rw [if_neg ht]
    rcases per t with l|l
    · linarith [exp_pos (-C)]
    have u := (abs_le.mp ((Complex.abs_re_le_norm (f t)).trans l)).1
    linarith
  rw [Complex.re_sum]
  refine lt_of_lt_of_le ?_ (sum_le_sum (s:=univ) fun t _ => p t)
  simp [sum_sub_distrib,ZMod.card,sub_pos,small]

theorem sparse_budget {M : ℝ} (mp : 0 < M)
    (hp : 0 ≤ ρ) (hs : ρ * (4*π)^3 ≤ 1)
    (size : (U.card:ℝ) ≤ M) (hl : ∀ n ∈ U, M/2 ≤ n)
    (big : 4*π ≤ M^((1:ℝ)/3)) :
    (∀ n ∈ U, 2*π*(M^((2:ℝ)/3)/n) ≤ 1) ∧
    ρ * ∑ n ∈ U, (2*π*(M^((2:ℝ)/3)/n))^3 ≤ 1 := by
  let r := M^((1:ℝ)/3)
  have rp : 0 < r := by unfold r;positivity
  have eq : r^3 = M := by
    unfold r
    rw [← rpow_mul_natCast mp.le];norm_num
  have e2 : M^((2:ℝ)/3) = r^2 := by
    unfold r
    rw [← rpow_mul_natCast mp.le];norm_num
  have u (n : ℕ) (hn : n ∈ U) : 2*π*(M^((2:ℝ)/3)/n) ≤ 4*π/r := by
    have np := (half_pos mp).trans_le (hl n hn)
    rw [e2,← mul_div_assoc,div_le_div_iff₀ np rp]
    calc
      _ = 4*π*(M/2) := by rw [← eq];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl n hn) (by positivity)
  refine ⟨fun n hn => (u n hn).trans ((div_le_one rp).mpr big),?_⟩
  calc
    _ ≤ ρ * ∑ _n ∈ U, (4*π/r)^3 :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (u n hn) _) hp
    _ = ρ * ((U.card:ℝ)*((4*π)^3/M)) := by
      rw [sum_const,nsmul_eq_mul,div_pow,eq]
    _ ≤ ρ * (M*((4*π)^3/M)) := by gcongr
    _ ≤ 1 := by rwa [mul_div_cancel₀ _ mp.ne']

end
end Erdos287.Scheme14Completion
