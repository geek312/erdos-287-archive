import Erdos287.Scheme14ThreeAModels

/-! The auxiliary radius N^0.398 and the product cutoff N^0.07692. -/
namespace Erdos287.Scheme14ThreeAGrowth
open Real Scheme14ThreeAFarCDF Scheme12Relative Scheme14ThreeAFarPresieve Scheme14ThreeADimensions
open Scheme13Price Scheme13BasicRows Scheme14ThreeATruncation
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {X C : ℝ} {K N P a U y : ℕ}

theorem tiny (hx : dy 39999 ≤ X) : 1000000000 * dy 11000 ≤ X := by
  have h := mul_le_mul_of_nonneg_right (by norm_num [dy] : (1000000000:ℝ) ≤ dy 30) (dy_pos 11000).le
  rw [dy_add] at h
  exact h.trans ((dy_mono (by decide)).trans hx)

theorem million (hx : dy 39999 ≤ X) : 1000000 ≤ X := by
  refine (show 1000000 ≤ dy 20 by norm_num [dy]).trans ((dy_mono (by decide)).trans hx)

theorem logs (hx : dy 39999 ≤ X) (hk : (K:ℝ) ≤ dy 122) :
    10*(K:ℝ)*log (1+X) + 2*log X ≤ X/1000 := by
  have p : 0 < X := (dy_pos _).trans_le hx
  have h1 : 1 ≤ X := by linarith only [million hx]
  have s : 1 ≤ sqrt X := Real.one_le_sqrt.mpr h1
  have b := log_le_sub_one_of_pos (Real.sqrt_pos.mpr p)
  rw [log_sqrt p.le] at b
  have a := log_le_log (by positivity : 0 < 1+X) (show 1+X ≤ 2*X by linarith only [h1])
  rw [log_mul two_ne_zero p.ne'] at a
  have t : log (1+X) ≤ 3*sqrt X := by linarith only [s,a,b,log_two_lt_d9]
  have u : 30000*(K:ℝ)+4000 ≤ sqrt X := by
    have q : dy 139 ≤ sqrt X := by
      rw [le_sqrt' (dy_pos _),sq,dy_add]
      exact (dy_mono (by decide)).trans hx
    have k := mul_le_mul (show (30000:ℝ) ≤ dy 16 by norm_num [dy]) hk
      (Nat.cast_nonneg _) (dy_pos _).le
    rw [dy_add] at k
    have l : 4000 ≤ dy (16+122) :=
      (show 4000 ≤ dy 12 by norm_num [dy]).trans (dy_mono (by decide))
    exact ((add_le_add k l).trans_eq (dy_double _)).trans q
  have d := mul_le_mul_of_nonneg_right u (sqrt_nonneg X)
  rw [← sq,sq_sqrt p.le] at d
  linarith only [b,d,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg K)]

def radius (N : ℕ) := (N:ℝ)^((398:ℝ)/1000)
def lengthEnd (N : ℕ) := 10001*N/10000
def volumeCap (K N : ℕ) :=
  (N:ℝ)^((7692:ℝ)/100000) * (1+log N)^(5*K)

theorem length_props (N : ℕ) :
    N ≤ lengthEnd N ∧ lengthEnd N ≤ 2*N ∧ (N:ℝ)/10000 ≤ spanLen N (lengthEnd N) := by
  unfold lengthEnd spanLen
  refine ⟨by omega,by omega,?_⟩
  have a : (10001:ℝ)*N ≤ (((10001*N/10000:ℕ):ℝ)+1)*10000 := by
    exact_mod_cast (by omega : 10001*N ≤ (10001*N/10000+1)*10000)
  linarith only [a]

theorem endpoints (hx : dy 39999 ≤ log N) (ha : 0 < a) (hs : log a ≤ dy 10001) :
    log (a*lengthEnd N+1:ℕ) ≤ (1+τ)*log N := by
  have h := (Real.log_pos_iff (Nat.cast_nonneg N)).mp ((dy_pos _).trans_le hx)
  have p : (0:ℝ) < N := zero_lt_one.trans h
  have aa : (1:ℝ) ≤ a := by exact_mod_cast ha
  have q := (length_props N).2.1
  have u : ((a*lengthEnd N+1:ℕ):ℝ) ≤ 3*(a:ℝ)*N := by
    have b : (lengthEnd N:ℝ) ≤ 2*N := by exact_mod_cast q
    push_cast
    linarith only [one_le_mul_of_one_le_of_one_le aa h.le,mul_le_mul_of_nonneg_left b
      (Nat.cast_nonneg a)]
  have z := log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) u
  rw [log_mul (by positivity) p.ne',log_mul (by norm_num) (by positivity)] at z
  unfold τ
  linarith only [z,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),tiny hx,
    hs.trans (dy_mono (by decide : 10001 ≤ 11000)),dy_one 11000]

theorem cuts (hn : 1 < (N:ℝ)) :
    1 ≤ bound N ∧ bound N ≤ N ∧ 1 ≤ radius N ∧ ⌊radius N⌋₊ ≤ N := by
  have a := Real.one_le_rpow hn.le (by norm_num : (0:ℝ) ≤ 7692/100000)
  have b := Real.one_le_rpow hn.le (by norm_num : (0:ℝ) ≤ 398/1000)
  have h : radius N ≤ (N:ℝ) := by
    simpa only [radius,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn.le
      (by norm_num : (398:ℝ)/1000 ≤ 1)
  exact ⟨(Nat.one_le_floor_iff _).mpr a,by simpa using cut_le hn,b,
    by simpa using Nat.floor_mono h⟩

end
end Erdos287.Scheme14ThreeAGrowth

namespace Erdos287.Scheme14ThreeABill
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme14ThreeAFarCDF Scheme12Relative Scheme14ThreeAFarPresieve Scheme14ThreeADimensions
open Scheme13Price Scheme13BasicRows Scheme14ThreeATruncation Scheme14ThreeAGrowth
open Scheme13ThetaSum Scheme14ThreeABoxLaw Scheme14ThreeAFrame Scheme14ThreeANormalizers
open Scheme13ThetaRows Scheme9Isolation
open scoped Classical
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {C : ℝ} {K N P a y x₀ : ℕ} {h W : ℝ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem variation_le (f : Frame (Fintype.card ι) P N h W) :
    variation (ι:=ι) (coefficients (bound N) P (tensor (value N h W))) (bound N) P ≤
      volumeCap (Fintype.card ι) N := by
  have p := zero_lt_one.trans f.hn
  obtain ⟨a,b,_⟩ := cuts f.hn
  have z : ∀ r ∈ support (ι:=ι) (bound N) P, |tensor (value N h W) r| ≤ 1 :=
    fun r _ => (abs_of_nonneg (f.tensor_nn _)).le.trans (f.tensor_le r)
  refine (Scheme11ClosedGRHFar.coefficient_variation zero_le_one z).trans ?_
  rw [mul_one]
  unfold volumeCap
  have t := log_le_log (Nat.cast_pos.mpr a) (Nat.cast_le.mpr b)
  have u : 0 ≤ 1 + log (bound N) := add_nonneg zero_le_one (log_natCast_nonneg _)
  exact mul_le_mul (Nat.floor_le (by positivity))
    (pow_le_pow_left₀ u (by linarith only [t]) _) (pow_nonneg u _) (by positivity)

def unitMass (K P N : ℕ) (h W : ℝ) :=
  spanLen N (lengthEnd N) * second P N h W ^ K / P

end
end Erdos287.Scheme14ThreeABill
