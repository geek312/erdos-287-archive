import Erdos287PrimeTheory.Scheme17ModelIdentity
import Erdos287PrimeTheory.Scheme17ModelTwist

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ErdosSeriesLimit
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1300000

theorem prefix_envelope {N d u B : ℕ} (pd : 1 ≤ d) (odd : Odd d) (sf : Squarefree d)
    (un : u ≤ N) (lg : 1 ≤ log N)
    {Q R ε C : ℝ} (ep : 0 < ε) (pc : 0 < C) (hn : 1 ≤ (N:ℝ))
    (me : ∀ n : ℕ, 1 ≤ n → |MertensR n| *(1+log n)^B ≤ C*n)
    (b : modelMoment d R) (g : modelLog d Q) :
    let X := (N:ℝ)/d
    let T := (N:ℝ)^ε
    |zeroError N d u| ≤ (2*|twinPrimeConstant| *Q) *
      (2*T*X^(3/4:ℝ)*R + C*X/(ε*log N)^B*Q) := by
  dsimp only
  have pl : 0 < log N := by linarith
  have le := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr un) (Nat.cast_nonneg d)
  have h := untwisted_prefix pd le b
  have c := twisted_prefix pd le pc (mul_pos ep pl) (one_le_rpow hn ep.le)
    (le_of_eq (Real.log_rpow (by linarith : 0 < (N:ℝ)) ε).symm) me b g
  have z : 0 ≤ R := by simpa using b 0
  have v : |parityFactor d| ≤ Q := by simpa using g 0
  have sp : |modelScale N d| ≤ 2*|twinPrimeConstant| *Q := by
    rw [modelScale,abs_div,abs_mul,abs_mul,abs_of_pos pl,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (by positivity) lg).trans (mul_le_mul_of_nonneg_left v (by positivity))
  rw [zero_error_eq pd odd sf b,abs_mul]
  apply mul_le_mul sp _ (by positivity) ((abs_nonneg _).trans sp)
  apply (abs_add_le _ _).trans
  rw [abs_mul,← Int.cast_abs,ArithmeticFunction.abs_moebius_eq_one_of_squarefree sf,Int.cast_one,one_mul]
  have m := mul_le_mul_of_nonneg_right (one_le_rpow hn ep.le)
    (by positivity : 0 ≤ ((N:ℝ)/d)^(3/4:ℝ)*R)
  linarith only [m,c,h]

theorem scale_room {x d θ ε : ℝ} (hx : 1 ≤ x) (pd : 0 < d)
    (hd : d ≤ x^θ) (he : 12*ε=1-θ) :
    (x^ε)^2*(x/d)^(3/4:ℝ) ≤ x/d*x^(-ε) := by
  have px : 0 < x := by linarith
  have v : 0 < x/d := by positivity
  have u : x^(3*ε) ≤ (x/d)^(1/4:ℝ) := by
    rw [show 3*ε=(1-θ)*(1/4) by linarith,Real.rpow_mul px.le,Real.rpow_sub px,Real.rpow_one]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left px.le pd hd) (by norm_num)
  rw [Real.rpow_neg px.le,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = x^(3*ε)*(x/d)^(3/4:ℝ) := by
      rw [show 3*ε=ε+ε+ε by ring,Real.rpow_add px,Real.rpow_add px];ring
    _ ≤ (x/d)^(1/4:ℝ)*(x/d)^(3/4:ℝ) := mul_le_mul_of_nonneg_right u (by positivity)
    _ = _ := by rw [← Real.rpow_add v];norm_num

def price (c D E C ε : ℝ) (k : ℕ) : ℝ := 4*|c| *E*(2*D + C/ε^k*E)

theorem log_balance {X L T ε D E C c : ℝ} (xp : 0 < X) (ll : 1 ≤ L)
    (ep : 0 < ε) (dp : 0 < D) (eq : 0 < E) (cp : 0 < C)
    (B k a : ℕ) (id : a=B+2*k+1)
    (s : T^2*X^(3/4:ℝ)*L^a ≤ X) (p : price c D E C ε a ≤ L) :
    2 * (2*|c| *(E*L^k) * (2*T*X^(3/4:ℝ)*(D*T) + C*X/(ε*L)^a*(E*L^k))) * L^B ≤ X := by
  have lp : 0 < L := by linarith
  have e : 2*T*X^(3/4:ℝ)*(D*T) ≤ 2*D*X/L^a*L^k := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ll))
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left s (show 0 ≤ 2*D by positivity) using 1;ring
  apply le_trans (b:=2 * (2*|c| *(E*L^k)*(2*D*X/L^a*L^k + C*X/(ε*L)^a*(E*L^k))) * L^B)
  · gcongr
  apply le_trans (b:=price c D E C ε a * X / L)
  · apply le_of_eq
    rw [mul_pow,price,id,pow_succ,pow_add,pow_mul]
    field_simp
    ring
  rw [div_le_iff₀ lp,mul_comm X]
  exact mul_le_mul_of_nonneg_right p xp.le

end
end Erdos287PrimeTheory.Fusion

