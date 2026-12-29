import Erdos287.Scheme14ThreeARows

/-! Cost of the dimension, the presieve and the full coefficient square. -/
namespace Erdos287.Scheme14ThreeACharge
open Real Finset Erdos287GapTheory.AffineSieve LocalModel
open Scheme11Grouped Scheme12AuxRows Scheme13Price Scheme13BasicRows
open Scheme12FarCDF (dy dy_pos dy_mono dy_add)
open Scheme13FarPresieve (dy_one dy_double)
open Scheme12Relative Scheme14ThreeAGrowth Scheme14ThreeAFrame Scheme14ThreeATruncation
open Scheme14ThreeABill Scheme14ThreeAError
open Scheme13Frame (tensor)
open Scheme13BoxLaw (value)
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K P T N a : ℕ} {h W X R : ℝ}

theorem log_constant : log 100000000000 ≤ 40 := by
  have v := log_le_log (by norm_num) (by norm_num [dy] : 100000000000 ≤ dy 40)
  rw [dy,log_pow,Nat.cast_ofNat] at v
  linarith only [v,log_two_lt_d9]

theorem modulus_cap (f : Frame K P N h W) (ha : 0 < a) (hs : log a ≤ dy 10000)
    (hu : R ≤ radius N) :
    a*P*((bound N)^2*⌊R⌋₊^2) ≤ ⌊(N:ℝ)^((95:ℝ)/100)⌋₊ := by
  have p := zero_lt_one.trans f.hn
  have hp := f.pos
  apply (Nat.le_floor_iff (by positivity)).mpr
  push_cast
  have t : (bound N:ℝ) ≤ (N:ℝ)^((7692:ℝ)/100000) := Nat.floor_le (by positivity)
  have r : (⌊R⌋₊:ℝ) ≤ radius N :=
    (Nat.cast_le.mpr (Nat.floor_mono hu)).trans (Nat.floor_le (zero_le_one.trans (cuts f.hn).2.2.1))
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by positivity) t 2) (pow_le_pow_left₀ (by positivity) r 2)
    (sq_nonneg _) (sq_nonneg _)) (by positivity)) ?_
  unfold radius
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_mul,log_pow,log_rpow p,Nat.cast_ofNat]
  linarith only [tiny f.onset,dy_one 11000,f.pre,hs.trans (dy_mono (by decide : 10000 ≤ 11000))]

theorem context (g : ExplicitDistribution) (f : Frame K P N h W)
    (ha : 0 < a) (hs : log a ≤ dy 10000) (hl : 1 ≤ R) (hu : R ≤ radius N) :
    ∃ E, Context a P (bound N) N R E := by
  obtain ⟨E,h₁,h₂,h₃⟩ := g N f.onset a ha hs
  exact ⟨E,Nat.mul_pos ha f.pos,hl,modulus_cap f ha hs hu,h₁,h₂,h₃⟩

theorem sufficient (f : Frame K P N h W)
    (b : 100000000000*(P:ℝ)*X ≤ N) : X ≤ τ * unitMass K P N h W := by
  have m := (length_props N).2.2
  have p := f.pos
  have n := zero_lt_one.trans f.hn
  have e := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=K) f.heavy)
    (show 0 ≤ spanLen N (lengthEnd N) by linarith only [m,n])
  unfold τ unitMass
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [m,e,b]

theorem no_fee (f : Frame (Fintype.card ι) P N h W) :
    Scheme13ThetaSum.variation (ι:=ι) (coefficients (bound N) P (tensor (value N h W))) (bound N) P ^ 2 ≤
      τ * unitMass (Fintype.card ι) P N h W := by
  have p := zero_lt_one.trans f.hn
  have hp := f.pos
  have x := log_pos f.hn
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (variation_le f) 2).trans ?_
  apply sufficient f
  unfold volumeCap
  rw [← log_le_log_iff (by positivity) p]
  simp (disch := positivity) only [log_mul,log_pow,log_rpow p,Nat.cast_ofNat,Nat.cast_mul]
  have l := log_nonneg (show 1 ≤ log N by linarith only [million f.onset])
  linarith only [log_constant,f.pre,tiny f.onset,dy_one 11000,l,logs f.onset f.shape.ku]

def coeffScale (K N : ℕ) := (1+log N)^(4*K)

theorem power_saving (f : Frame K P N h W) :
    100000000000*(P:ℝ)*(coeffScale K N)^2 ≤ (1+log N)^saving := by
  have hp := f.pos
  have x := log_pos f.hn
  unfold coeffScale
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_mul,log_pow,Nat.cast_ofNat,Nat.cast_mul]
  have d : (saving:ℝ) = 4*dy 11000 := by
    rw [saving,Nat.cast_pow,Nat.cast_ofNat,show (4:ℝ)=dy 2 by norm_num [dy]]
    exact (dy_add 2 11000).symm
  rw [d]
  have k : 8*(K:ℝ) ≤ dy 11000 := by
    refine (mul_le_mul_of_nonneg_left f.shape.ku (show (0:ℝ) ≤ 8 by norm_num)).trans ?_
    rw [show (8:ℝ)=dy 3 by norm_num [dy],dy_add]
    exact dy_mono (by decide)
  have e : 1 ≤ log (1+log N) := by
    have u := log_le_log (by norm_num : (0:ℝ)<4)
      (show (4:ℝ) ≤ 1+log N by linarith only [million f.onset])
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at u
    linarith only [u,log_two_gt_d9]
  have b : 40 ≤ dy 11000 :=
    (show 40 ≤ dy 6 by norm_num [dy]).trans (dy_mono (by decide))
  linarith only [log_constant,b,f.pre,mul_le_mul_of_nonneg_right k (zero_le_one.trans e),
    mul_le_mul_of_nonneg_left e (dy_pos 11000).le]

theorem coeff_le (f : Frame (Fintype.card ι) P N h W)
    (d : ι → ℕ) (hd : d ∈ support (bound N) P) :
    |coefficients (bound N) P (tensor (value N h W)) d| ≤ coeffScale (Fintype.card ι) N := by
  have z : ∀ r ∈ support (ι:=ι) (bound N) P, |tensor (value N h W) r| ≤ 1 :=
    fun r _ => (abs_of_nonneg (f.tensor_nn _)).le.trans (f.tensor_le r)
  refine (coefficient_bound zero_le_one z hd).trans ?_
  have b := Scheme11ClosedGRHFar.sieveMass_bound (bound N) P
  have n : 0 ≤ sieveMass P (bound N) := sum_nonneg fun _ _ => by positivity
  obtain ⟨a,c,_⟩ := cuts f.hn
  have t := log_le_log (Nat.cast_pos.mpr a) (Nat.cast_le.mpr c)
  have u : 0 ≤ 1 + log (bound N) := add_nonneg zero_le_one (log_natCast_nonneg _)
  rw [one_mul]
  have e := pow_le_pow_left₀ u (add_le_add_right t 1) 2
  refine (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) e _) (pow_le_pow_left₀ n (b.trans e) _)
    (pow_nonneg n _) (by positivity)).trans_eq ?_
  unfold coeffScale
  rw [← pow_mul, ← pow_add,show 2*Fintype.card ι+2*Fintype.card ι=4*Fintype.card ι by omega]

theorem actual_pay {i j : ι} {E : ℕ → ℝ} (hk : Fintype.card ι = dimension)
    (f : Frame (Fintype.card ι) P N h W) (c : Context a P (bound N) N R E) :
    total (ι:=ι) (coefficients (bound N) P (tensor (value N h W))) i j P (bound N) R a E ≤
      τ * unitMass (Fintype.card ι) P N h W := by
  have x := log_pos f.hn
  refine (total_bound hk c.ne c.cap c.nn c.limit c.rp _ (by unfold coeffScale; positivity)
    (coeff_le f)).trans ?_
  apply sufficient f
  unfold budget
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),← mul_assoc,mul_comm (N:ℝ)]
  exact mul_le_mul_of_nonneg_right (power_saving f) (Nat.cast_nonneg N)

end
end Erdos287.Scheme14ThreeACharge
