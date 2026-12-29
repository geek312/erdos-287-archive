import Erdos287PrimeTheory.ChenMobius287
import Erdos287.Scheme1Constellation

namespace Erdos287PrimeTheory.Fusion
open Finset Chen
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1500000

open Erdos287 Filter MeasureTheory Real

theorem band_excludes {M N : ℕ} (big : 700 ≤ M) (l : M*2/5 ≤ N) (u : 2*N ≤ M)
    (p : 0 < (primePairSet N).card) : ¬ ExceptionalMax M := by
  obtain ⟨q,hq⟩ := card_pos.mp p
  obtain ⟨h,a,b⟩ := mem_filter.mp hq
  obtain ⟨r,s⟩ := mem_Ioc.mp h
  rintro ⟨A,hA,e⟩
  have low := Scheme1.eight_mul_min_sub_one_lt_three_mul_max hA (by omega)
  have c : BThreshold 4 = 25 := by decide
  rcases hA.gap_le_two (2*q-1) (by omega) (by omega) with h1|h2
  · exact prime_multiple_excluded hA b (by decide : 1 ≤ 4) (by omega) (by omega) _ h1 (dvd_refl _)
  · exact prime_multiple_excluded hA a (by decide : 1 ≤ 4) (by omega) (by omega) _ h2 ⟨2,by omega⟩


def negligible (g : ℕ → ℝ) : Prop :=
  ∀ B : ℕ, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℕ in atTop, |g N| * log N ^ B ≤ c*N

theorem ninth_negligible : negligible (fun N => (2*(N:ℝ))^(8/9:ℝ)) := by
  intro B c hc
  have hg := (isLittleO_log_rpow_rpow_atTop (B:ℝ) (by norm_num : (0:ℝ)<1/9)).bound
    (show 0 < c/2 by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hg,
    eventually_ge_atTop (2:ℕ)] with N hlog hN
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hl := Real.log_pos hn
  have cut : (2:ℝ)^(8/9:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (8/9:ℝ)≤1)
  have hit : (log N)^B ≤ c/2*(N:ℝ)^(1/9:ℝ) := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl.le B),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hlog
  rw [abs_of_nonneg (by positivity),Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg N)]
  calc
    _ ≤ 2*(N:ℝ)^(8/9:ℝ)*(c/2*(N:ℝ)^(1/9:ℝ)) := by gcongr
    _ = c*((N:ℝ)^(8/9:ℝ)*(N:ℝ)^(1/9:ℝ)) := by ring
    _ = c*N := by
      rw [← Real.rpow_add (by positivity : (0:ℝ)<N), show (8/9:ℝ)+1/9=1 by norm_num,Real.rpow_one]

def avg (W : ℝ → ℝ) (g : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∫ u in Set.Icc (1:ℝ) (5/4), W u * g ⌊(X:ℝ)*u⌋₊

def SmoothGain (g : ℕ → ℝ) : Prop :=
  ∃ (W : ℝ → ℝ) (B : ℕ) (c : ℝ), 0<c ∧ (∀ u, 0≤W u) ∧
    IntegrableOn W (Set.Icc 1 (5/4)) ∧ (∫ u in Set.Icc (1:ℝ) (5/4), W u) = 1 ∧
    ∀ᶠ X : ℕ in atTop, c*X/log X ^ B ≤ avg W g X

theorem smooth_extract {g : ℕ → ℝ} (h : SmoothGain g) :
    ∃ (B : ℕ) (c : ℝ), 0<c ∧ ∀ᶠ X : ℕ in atTop, ∃ N : ℕ, X ≤ N ∧ 4*N ≤ 5*X ∧
      c*N < g N * log N ^ B := by
  obtain ⟨W,B,c,cp,nn,integ,norm,big⟩ := h
  refine ⟨B,c/3,by positivity,?_⟩
  filter_upwards [big,eventually_ge_atTop (2:ℕ)] with X hb hx
  have xr : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have lp := Real.log_pos xr
  let V : ℝ := c*X/log X ^ B
  have vp : 0<V := by dsimp [V]; positivity
  have hh : 0 < avg W g X := vp.trans_le hb
  have i : IntegrableOn (fun u => W u * g ⌊(X:ℝ)*u⌋₊) (Set.Icc (1:ℝ) (5/4)) :=
    by
      by_contra hnot
      exact hh.ne' (integral_undef hnot)
  by_contra! no
  have le : avg W g X ≤ ∫ u in Set.Icc (1:ℝ) (5/4), W u * (V/2) := by
    apply integral_mono_ae i (integ.mul_const (V/2))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    let N := ⌊(X:ℝ)*u⌋₊
    have lo : X ≤ N := Nat.le_floor (le_mul_of_one_le_right (by positivity) hu.1)
    have up : (N:ℝ) ≤ X*(5/4:ℝ) :=
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg X) (by linarith [hu.1] : (0:ℝ)≤u))).trans
        (by gcongr; exact hu.2)
    have hi : 4*N ≤ 5*X := by exact_mod_cast (by linarith : (4:ℝ)*N ≤ 5*X)
    have bound := no N lo hi
    apply mul_le_mul_of_nonneg_left _ (nn u)
    change g N ≤ V/2
    have xy := Real.log_le_log (by positivity : (0:ℝ)<X) (show (X:ℝ)≤N by exact_mod_cast lo)
    apply le_of_mul_le_mul_right _ (pow_pos (lp.trans_le xy) B)
    calc
      _ ≤ c/3*N := bound
      _ ≤ c*X/2 := by nlinarith [mul_le_mul_of_nonneg_left up cp.le]
      _ = V/2 * log X ^ B := by dsimp [V];field_simp
      _ ≤ V/2 * log N ^ B := by gcongr
  rw [integral_mul_const,norm,one_mul] at le
  change V ≤ _ at hb
  linarith

end
end Erdos287PrimeTheory.Fusion
