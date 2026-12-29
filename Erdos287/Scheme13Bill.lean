import Erdos287.Scheme13Growth
import Erdos287.Scheme13ThetaSum
import Erdos287.Scheme11ClosedGRHFar

namespace Erdos287.Scheme13Bill
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme12FarCDF Scheme12Relative Scheme13FarPresieve Scheme13Dimensions
open Scheme13Price Scheme13BasicRows Scheme13Truncation Scheme13Growth
open Scheme13ThetaSum Scheme13BoxLaw Scheme13Frame Scheme13Normalizers
open Scheme13ThetaRows Scheme9Isolation
open scoped Classical
noncomputable section

variable {C : ℝ} {K N P a y x₀ : ℕ} {h W : ℝ}

def bill (K P N y : ℕ) (C : ℝ) :=
  100000000000 * (P:ℝ) * (volumeCap K N ^ 2 * radius N ^ 2 * fee C (log N) y)

theorem log_bill (hp : 0 < P) (hc : 0 < C) (hn : 1 < (N:ℝ)) (hy : 0 < y) (K : ℕ) :
    log (bill K P N y C) =
      log 100000000000 + log P +
      2*((1/50)*log N + (5*(K:ℝ))*log (1+log N)) + 2*(9/40)*log N +
      log 256 + log (C+1) + log y/2 + 2*log (log N) := by
  have p := log_pos hn
  have n := zero_lt_one.trans hn
  unfold bill volumeCap radius fee
  simp (disch := positivity) only [log_mul,log_pow,log_sqrt (Nat.cast_nonneg y),
    log_rpow n,Nat.cast_ofNat,Nat.cast_mul]
  ring

theorem closes (hx : dy 39999 ≤ log N) (hk : (K:ℝ) ≤ dy 873)
    (hp : 0 < P) (hl : log P ≤ dy 7100)
    (hc : 0 < C) (hm : log (C+1) ≤ log N/1000)
    (hy : 0 < y) (hz : log y ≤ (1+τ)*log N) : bill K P N y C ≤ N := by
  have hn := (Real.log_pos_iff (Nat.cast_nonneg N)).mp ((dy_pos _).trans_le hx)
  have n := zero_lt_one.trans hn
  have x := log_pos hn
  have pos : 0 < bill K P N y C := by unfold bill fee volumeCap radius; positivity
  rw [← log_le_log_iff pos n,log_bill hp hc hn hy]
  have u : log 100000000000 ≤ 40 := by
    have v := log_le_log (by norm_num) (by norm_num [dy] : 100000000000 ≤ dy 40)
    rw [dy,log_pow,Nat.cast_ofNat] at v
    linarith only [v,log_two_lt_d9]
  have r : log 256 ≤ 255 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<256)]
  unfold τ at hz
  linarith only [u,r,hm,hz,tiny hx,dy_one 7100,hl,logs hx hk]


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

theorem pay (f : Frame K P N h W) (hc : 0 < C) (hm : log (C+1) ≤ log N/1000)
    (hy : 0 < y) (hz : log y ≤ (1+τ)*log N) :
    volumeCap K N ^ 2 * radius N ^ 2 * fee C (log N) y ≤
      τ * unitMass K P N h W := by
  have m := (length_props N).2.2
  have p := f.pos
  have n := zero_lt_one.trans f.hn
  have e := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=K) f.heavy)
    (show 0 ≤ spanLen N (lengthEnd N) by linarith only [m,n])
  have b := closes f.onset f.shape.ku p f.pre hc hm hy hz
  unfold bill at b
  unfold τ unitMass
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [m,e,b]

theorem actual_pay (f : Frame (Fintype.card ι) P N h W) (hc : 0 < C)
    (hm : log (C+1) ≤ log N/1000) (ha : 0 < a) (hs : log a ≤ dy 5263) :
    variation (ι:=ι) (coefficients (bound N) P (tensor (value N h W))) (bound N) P ^ 2 *
      radius N ^ 2 * fee C (log N) (a*lengthEnd N+1) ≤
      τ * unitMass (Fintype.card ι) P N h W := by
  refine le_trans ?_ (pay f hc hm (Nat.succ_pos _) (endpoints f.onset ha hs))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (variation_le f) _) (sq_nonneg _))
    (by unfold fee; positivity)

theorem no_fee (f : Frame (Fintype.card ι) P N h W) (hc : 0 < C)
    (hm : log (C+1) ≤ log N/1000) :
    variation (ι:=ι) (coefficients (bound N) P (tensor (value N h W))) (bound N) P ^ 2 ≤
      τ * unitMass (Fintype.card ι) P N h W := by
  have s := actual_pay (a:=1) f hc hm Nat.one_pos (by simpa using (dy_pos 5263).le)
  have l := (cuts f.hn).2.2.1
  exact le_trans ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ l)).trans
    (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fee_ge hc (by linarith only [million f.onset]) (Nat.succ_pos _)))) s

theorem priced (f : Frame K P N h W) (g : GRHPrimeDiscrepancyBound C x₀)
    (hg : x₀ ≤ N) (ha : 0 < a) (hs : log a ≤ dy 5263) :
    Context a P (bound N) N (lengthEnd N) x₀ C (log N) (radius N) :=
  ⟨g,hg.trans (Nat.le_mul_of_pos_left _ ha),
    Nat.mul_pos ha (Nat.cast_pos.mp (zero_lt_one.trans f.hn)),(length_props N).1,
    by linarith only [million f.onset],(cuts f.hn).2.2.1,modulus_log f.onset ha hs f.pos f.pre⟩


end
end Erdos287.Scheme13Bill
