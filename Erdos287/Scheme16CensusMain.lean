import Erdos287.Scheme16CensusCompare
import Erdos287.Scheme16CensusWeight

/-! A uniform count for every starting point, and an even-subset estimate for the greedy step. -/
namespace Erdos287.Scheme16Census
open Filter Finset Real Scheme15Band
noncomputable section
set_option maxHeartbeats 1200000

variable {M a b : ℕ} {T : ℝ}

theorem cutoff_count (w : Window M T) (sq : 2 ≤ √(M:ℝ)) (ha : 1≤a) (am : a≤M) :
    |((Bad M a (M/T)).card:ℝ) - ((M:ℝ)-a)*log T/log M| ≤ 100*M/log M := by
  have xp := log_pos w.mp
  have mp := zero_lt_one.trans w.mp
  have y : 1 ≤ (M:ℝ)/T := by linarith only [sq,w.sq]
  have near := main_weight w sq
  have lo : (0:ℝ) ≤ (M:ℝ)-a := sub_nonneg.mpr (Nat.cast_le.mpr am)
  have hi : (M:ℝ)-a ≤ M := sub_le_self _ (Nat.cast_nonneg _)
  have budget := mul_le_mul_of_nonneg_right hi (show 0≤32/log M by positivity)
  have price := mul_le_mul_of_nonneg_left near lo
  rw [← abs_of_nonneg lo,← abs_mul,abs_of_nonneg lo] at price
  have priced := abs_le.mp (price.trans budget)
  have size := P_count w.mp w.sq
  have cnt := rows_count ha am le_rfl (by decide : 0<1) w.sq
  rw [Nat.cast_one,div_one,abs_le] at cnt
  have loss := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 8*M by positivity) xp w.loss
  have c := comparison (M:=M) ha y
  have u := c.2.trans (add_le_add le_rfl loss)
  have m := c.1
  have pos : 0 ≤ (M:ℝ)/log M := by positivity
  rw [abs_le]
  simp only [div_eq_mul_inv _ (log M)] at priced cnt size u pos ⊢
  constructor <;> linarith only [priced,cnt,size,u,m,pos]

theorem large_sqrt : ∀ᶠ M : ℕ in atTop, 2 ≤ √(M:ℝ) ∧ log M ≤ √(√(M:ℝ)) := by
  have mt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [mt.eventually_ge_atTop 4,
    mt.eventually (log_powers_small 4 1 1 (by norm_num) (by norm_num))] with M h t
  rw [one_mul,rpow_one] at t
  exact ⟨le_sqrt_of_sq_le (by linarith),le_sqrt_of_sq_le (le_sqrt_of_sq_le
    (by rw [← pow_mul];exact t))⟩

theorem census : ∀ᶠ M : ℕ in atTop, ∀ a : ℕ, 1 ≤ a → a ≤ M →
    |((B M a).card:ℝ) - ((M:ℝ)-a)*log (2*F₀ M)/log M| ≤ 100*M/log M := by
  filter_upwards [typical,large_sqrt] with M w h a p q
  exact cutoff_count w h.1 p q

theorem even_count : ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 1≤a → a≤b → b≤M →
    153/1000*((b:ℝ)-a)-100*M/log M ≤
      (((Icc a b).filter (fun n => Even n ∧ n ∣ Nat.lcmUpto (Nat.sqrt M))).card:ℝ) := by
  filter_upwards [typical,large_sqrt] with M w h a b ha ab bm
  have xp := log_pos w.mp
  have mp := zero_lt_one.trans w.mp
  have y := h.1
  have lo : 0 ≤ ((b:ℝ)-a)/2 := by
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ab)) (by norm_num)
  have hi : ((b:ℝ)-a)/2 ≤ M := by linarith only [mp,Nat.cast_nonneg (α:=ℝ) a,Nat.cast_le (α:=ℝ) |>.mpr bm]
  have basic := (abs_le.mp (endpoints ha ab (by decide : 0<2))).1
  have near := sqrt_weight w.mp y
  have price := mul_le_mul_of_nonneg_left near lo
  have budget := mul_le_mul_of_nonneg_right hi (show 0≤30/log M by positivity)
  have size := P_count w.mp (le_refl (√(M:ℝ)))
  have cnt := (abs_le.mp (rows_count ha ab bm (by decide : 0<2) (le_refl (√(M:ℝ))))).2
  have loss := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 8*M by positivity) xp h.2
  have c := even_comparison ha bm y
  simp only [Nat.cast_ofNat,Real.nat_floor_real_sqrt_eq_nat_sqrt] at basic cnt c
  have u := c.trans (add_le_add le_rfl (add_le_add le_rfl loss))
  have pos : 1 ≤ (M:ℝ)/log M := (one_le_div xp).mpr (log_le_self mp.le)
  simp only [div_eq_mul_inv _ (log M)] at basic price budget size cnt u pos ⊢
  linarith only [basic,price,budget,size,cnt,u,pos]

end
end Erdos287.Scheme16Census
