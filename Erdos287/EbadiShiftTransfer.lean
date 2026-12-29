import Erdos287.ShiftedParity287
import Erdos287PrimeTheory.EbadiLocalSupply
namespace Erdos287.EbadiShift
open Finset Real Filter Scheme2 Scheme3 ShiftedParity
open Erdos287PrimeTheory Erdos287PrimeTheory.EbadiLocal Erdos287PrimeTheory.ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

def Raw (φ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → φ + δ < 1 → ∀ᶠ M : ℕ in atTop,
    ∀ (A : Finset ℕ) (hA : IsExceptionalSet A), A.max' hA.nonempty = M →
      (M:ℝ) ≤ 192*(highUnitSteps A hA.nonempty:ℝ)*(M:ℝ)^(φ+δ)*(log M)^2

def Gains (φ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
    ∀ (A : Finset ℕ) (hA : IsExceptionalSet A), A.max' hA.nonempty = M →
      (M:ℝ)^(1-φ-ε) ≤ (highUnitSteps A hA.nonempty:ℝ) ∧
      (M:ℝ)/A.card < 2*exp 2/(exp 2-1) - (M:ℝ)^(-φ-ε)/(7*(exp 2-1))

theorem raw_of_supply {φ : ℝ} (fp : 0 ≤ φ) (h : ShortShiftPrimePairSupply φ) :
    Raw φ := by
  intro δ dp du
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨N₀,ok⟩ := eventually_atTop.mp ((h δ dp du 1 one_pos).and
    (((tendsto_log_atTop.comp nt).eventually_ge_atTop 8).and
      (((tendsto_rpow_atTop (by linarith : 0<φ+δ)).comp nt).eventually_ge_atTop 2)))
  filter_upwards [eventually_ge_atTop (2*N₀+200)] with M b A hA eq
  let N := M/2
  obtain ⟨supply,l,p⟩ := ok N (by dsimp [N];omega)
  change 8 ≤ log N at l
  change 2 ≤ (N:ℝ)^(φ+δ) at p
  obtain ⟨j,jp,jl,u⟩ := positive_window l (Nat.le_floor (by push_cast;exact p)) supply
  have q : (pairCount N j:ℝ) ≤ (highUnitSteps A hA.nonempty:ℝ)*j := by
    exact_mod_cast pair_count_le hA (by omega) (N:=N) (by rw [eq]) jp
  have sj : (j:ℝ) ≤ (M:ℝ)^(φ+δ) :=
    ((Nat.cast_le.mpr jl).trans (Nat.floor_le (by positivity))).trans
      (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.div_le_self _ _)) (by linarith))
  have n : 0 < N := by unfold N;omega
  have cmp := log_le_log (by positivity : (0:ℝ)<N)
    (Nat.cast_le.mpr (show N ≤ M from Nat.div_le_self _ _))
  have lp : 0 ≤ log N := by linarith
  calc
    _ ≤ 3*(N:ℝ) := by exact_mod_cast (show M ≤ 3*N by unfold N;omega)
    _ ≤ 3*(64*((highUnitSteps A hA.nonempty:ℝ)*(M:ℝ)^(φ+δ))*(log M)^2) :=
      mul_le_mul_of_nonneg_left (u.trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (q.trans (mul_le_mul_of_nonneg_left sj (Nat.cast_nonneg _))) (by norm_num))
        (pow_le_pow_left₀ lp cmp 2) (sq_nonneg _) (by positivity))) (by norm_num)
    _ = _ := by ring

theorem raw_gains {φ : ℝ} (fu : φ < 1) (h : Raw φ) : Gains φ := by
  intro ε ep
  let δ := min (ε/2) ((1-φ)/2)
  have dp : 0 < δ := lt_min (by linarith) (by linarith)
  have d₁ : 2*δ ≤ ε := by unfold δ;linarith [min_le_left (ε/2) ((1-φ)/2)]
  have d₂ : 2*δ ≤ 1-φ := by unfold δ;linarith [min_le_right (ε/2) ((1-φ)/2)]
  have small := (isLittleO_log_rpow_rpow_atTop 2 dp).bound
    (show (0:ℝ)< 1/(113*192) by norm_num)
  filter_upwards [h δ dp (by linarith),eventually_ge_atTop 1000,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually small] with M u b s A hA eq
  have mp : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have p : 0 < (M:ℝ) := zero_lt_one.trans_le mp
  have L := log_nonneg mp
  have low : (log M)^2 ≤ 1/(113*192) * (M:ℝ)^δ := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log M)),
      abs_of_nonneg (rpow_nonneg p.le _)] using s
  let U : ℝ := highUnitSteps A hA.nonempty
  have nn : 0 ≤ U := Nat.cast_nonneg _
  have gain : 113*(M:ℝ)^(1-φ-2*δ) ≤ U := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos p (φ+2*δ))
    rw [mul_assoc,←rpow_add p,show 1-φ-2*δ+(φ+2*δ)=1 by ring,rpow_one]
    have a := (u A hA eq).trans (mul_le_mul_of_nonneg_left low
      (show 0 ≤ 192*U*(M:ℝ)^(φ+δ) by positivity))
    rw [show φ+2*δ=φ+δ+δ by ring,rpow_add p]
    change (M:ℝ) ≤ 192*U*(M:ℝ)^(φ+δ)*(1/(113*192)*(M:ℝ)^δ) at a
    linarith only [a]
  have lo := one_le_rpow mp (show 0 ≤ 1-φ-2*δ by linarith)
  have k : (M:ℝ)^(1-φ-ε) ≤ U-112 :=
    (rpow_le_rpow_of_exponent_le mp (by linarith : 1-φ-ε ≤ 1-φ-2*δ)).trans (by linarith)
  have cap : 112 ≤ highUnitSteps A hA.nonempty := by
    have r : 112 ≤ U := by linarith
    unfold U at r
    exact_mod_cast r
  have z := ratio_lt_harmonic_limit_sub_of_highUnitSteps hA (by omega) cap
  dsimp only at z
  rw [eq] at z
  refine ⟨by change _ ≤ U;linarith only [k],z.trans_le (sub_le_sub_left ?_ _)⟩
  rw [←div_div,←div_div]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<2)).le)
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<7) (by positivity)]
  rw [show 1-φ-ε= -φ-ε+1 by ring,rpow_add p,rpow_one] at k
  change _ ≤ (U-112)/7*7
  linarith only [k]

theorem short_shift_transfer {φ : ℝ} (fp : 0 ≤ φ) (fu : φ < 1)
    (supply : ShortShiftPrimePairSupply φ) : Gains φ :=
  raw_gains fu (raw_of_supply fp supply)

theorem two_thirds_of_short_shifts (s : ShortShiftPrimePairSupply (1/3)) : Gains (1/3) :=
  short_shift_transfer (by norm_num) (by norm_num) s

end
end Erdos287.EbadiShift

