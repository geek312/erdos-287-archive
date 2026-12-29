import Erdos287.Scheme16HighCount

namespace Erdos287.Scheme16High
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Band Scheme15Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def price (M t : ℕ) := if Active t then ⌊F₀ M⌋₊ else 0

theorem high_price : ∀ᶠ M : ℕ in atTop,
    ((∑ t ∈ Ioc (Nat.sqrt M) ⌊(M:ℝ)/(2*F₀ M)⌋₊, price M t : ℕ):ℝ)
      ≤ 6*M/log M := by
  have grow := growth.2.2.1.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (log_powers_small 1 1 (1/4) (by norm_num) (by norm_num))
  filter_upwards [eventually_gt_atTop 1,small,grow.eventually_gt_atTop 0] with M m sm fp
  change 0 < F₀ M/4 at fp
  have pos : 0 < F₀ M := by linarith
  have sm' : log M ≤ √(√(M:ℝ)) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg M)]
    norm_num at sm ⊢
    exact sm
  let T := ⌊(M:ℝ)/(2*F₀ M)⌋₊
  have lt : (T:ℝ)*(2*F₀ M) ≤ M := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (show 0≤ (M:ℝ)/(2*F₀ M) by positivity))
  have lp := log_pos (show (1:ℝ) < M by exact_mod_cast m)
  unfold price
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.cast_mul,le_div_iff₀ lp,mul_right_comm]
  calc
    _ ≤ (12*(T:ℝ)) * F₀ M :=
      mul_le_mul (count_rows m sm' T) (Nat.floor_le pos.le) (Nat.cast_nonneg _) (by positivity)
    _ ≤ _ := by linarith only [lt]

theorem mass_grid {S : Finset ℕ} {L : ℕ} (h : ∀ n ∈ S, n ∣ Nat.lcmUpto L) :
    (mass S).den ∣ Nat.lcmUpto L := by
  rw [grid (Nat.lcmUpto_pos L)]
  refine ⟨∑ n ∈ S, ((Nat.lcmUpto L / n:ℕ):ℤ),?_⟩
  rw [mass,mul_sum,Int.cast_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [Int.cast_natCast,Nat.cast_div (h n hn) (by
    exact_mod_cast Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (h n hn) (Nat.lcmUpto_pos L))),div_eq_mul_inv]

end
end Erdos287.Scheme16High
