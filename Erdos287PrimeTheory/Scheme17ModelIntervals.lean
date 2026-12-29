import Erdos287PrimeTheory.Scheme17ModelBalance
import Erdos287PrimeTheory.Scheme17EulerBounds
import Erdos287.Scheme15MomentTransfer

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ErdosSeriesLimit
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1300000

/-- Endpoints are selected after d. No smoothness or fixed interval is needed. -/
theorem movingIntervals_of_summatoryMobiusPolylog
    (h : SummatoryMobiusPolylog) : MovingIntervals twinPrimeConstant := by
  intro θ _hθ hu B
  let ε := (1-θ)/12
  have ep : 0 < ε := by unfold ε;linarith
  obtain ⟨D,dp,hD⟩ := model_three_quarters ε ep
  obtain ⟨E₀,k,eq₀,hE⟩ := model_logarithmic
  let E := E₀ * 2^k
  have eq : 0 < E := by unfold E;positivity
  let a := B+2*k+1
  obtain ⟨C,cp,hC⟩ := h a
  have tl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,tl.eventually_ge_atTop 1,
    tl.eventually_ge_atTop (price twinPrimeConstant D E C ε a),
    Erdos287.Scheme15Spectral.paid ep a] with N hn ll p sv
  change 1 ≤ log N at ll
  change price twinPrimeConstant D E C ε a ≤ log N at p
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  intro d hd l u lu un
  obtain ⟨z,odd,sf⟩ := mem_filter.mp hd
  obtain ⟨pd,cap⟩ := mem_Icc.mp z
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast pd
  have hd' := Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)^θ) |>.mp cap
  have du := hd'.trans (Real.rpow_le_self_of_one_le hn' hu.le)
  let X := (N:ℝ)/d
  let T := (N:ℝ)^ε
  let L := log N
  have xp : 0 < X := by unfold X;positivity
  have lp : 1 ≤ L := ll
  have lp' : 0 < L := by linarith
  have r : modelMoment d (D*T) := fun Y => (hD d pd Y).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) du ep.le) dp.le)
  have g : modelLog d (E*L^k) := by
    intro Y
    apply (hE d pd Y).trans
    unfold E
    rw [mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg zero_le_one (log_nonneg hp))
      (by unfold L;linarith [log_le_log (by linarith : 0 < (d:ℝ)) du]) k) eq₀.le
  have s : T^2*X^(3/4:ℝ)*L^a ≤ X := by
    have b := scale_room hn' (by linarith : 0 < (d:ℝ)) hd'
      (by unfold ε;ring : 12*ε=1-θ)
    apply (mul_le_mul_of_nonneg_right b (pow_nonneg lp'.le a)).trans
    rw [mul_assoc,mul_comm _ (L^a)]
    exact mul_le_of_le_one_right xp.le sv
  have final := log_balance xp lp ep dp eq cp B k a rfl s p
  let H := 2*|twinPrimeConstant| *(E*L^k) *
    (2*T*X^(3/4:ℝ)*(D*T) + C*X/(ε*L)^a*(E*L^k))
  have e (v : ℕ) (hv : v ≤ N) : |zeroError N d v| ≤ H :=
    prefix_envelope pd odd sf hv ll ep cp hn' hC r g
  rw [moving_error_sub N lu,mul_right_comm,←le_div_iff₀ (by positivity : 0 < (d:ℝ))]
  have bd : |zeroError N d u-zeroError N d l| ≤ 2*H := by
    linarith [abs_sub (zeroError N d u) (zeroError N d l),e u un,e l (lu.trans un)]
  exact (mul_le_mul_of_nonneg_right bd (pow_nonneg lp'.le B)).trans final

end
end Erdos287PrimeTheory.Fusion

