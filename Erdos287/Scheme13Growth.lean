import Erdos287.Scheme13Price

/-! The logarithmic slack comes from 2δ + b = 49/100.
The dimension is charged by comparison with √(log N). -/
namespace Erdos287.Scheme13Growth
open Real Scheme12FarCDF Scheme12Relative Scheme13FarPresieve Scheme13Dimensions
open Scheme13Price Scheme13BasicRows Scheme13Truncation
noncomputable section

variable {X C : ℝ} {K N P a U y : ℕ}

theorem tiny (hx : dy 39999 ≤ X) : 1000000000 * dy 7100 ≤ X := by
  have h := mul_le_mul_of_nonneg_right (by norm_num [dy] : (1000000000:ℝ) ≤ dy 30) (dy_pos 7100).le
  rw [dy_add] at h
  exact h.trans ((dy_mono (by decide)).trans hx)

theorem million (hx : dy 39999 ≤ X) : 1000000 ≤ X := by
  refine (show 1000000 ≤ dy 20 by norm_num [dy]).trans ((dy_mono (by decide)).trans hx)

theorem logs (hx : dy 39999 ≤ X) (hk : (K:ℝ) ≤ dy 873) :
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
    have q : dy 890 ≤ sqrt X := by
      rw [le_sqrt' (dy_pos _),sq,dy_add]
      exact (dy_mono (by decide)).trans hx
    have k := mul_le_mul (show (30000:ℝ) ≤ dy 16 by norm_num [dy]) hk
      (Nat.cast_nonneg _) (dy_pos _).le
    rw [dy_add] at k
    have l : 4000 ≤ dy (16+873) :=
      (show 4000 ≤ dy 12 by norm_num [dy]).trans (dy_mono (by decide))
    exact ((add_le_add k l).trans_eq (dy_double _)).trans q
  have d := mul_le_mul_of_nonneg_right u (sqrt_nonneg X)
  rw [← sq,sq_sqrt p.le] at d
  linarith only [b,d,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg K)]

def radius (N : ℕ) := (N:ℝ)^((9:ℝ)/40)
def lengthEnd (N : ℕ) := 10001*N/10000
def volumeCap (K N : ℕ) :=
  (N:ℝ)^((1:ℝ)/50) * (1+log N)^(5*K)

theorem length_props (N : ℕ) :
    N ≤ lengthEnd N ∧ lengthEnd N ≤ 2*N ∧ (N:ℝ)/10000 ≤ spanLen N (lengthEnd N) := by
  unfold lengthEnd spanLen
  refine ⟨by omega,by omega,?_⟩
  have a : (10001:ℝ)*N ≤ (((10001*N/10000:ℕ):ℝ)+1)*10000 := by
    exact_mod_cast (by omega : 10001*N ≤ (10001*N/10000+1)*10000)
  linarith only [a]

theorem endpoints (hx : dy 39999 ≤ log N) (ha : 0 < a) (hs : log a ≤ dy 5263) :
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
    hs.trans (dy_mono (by decide : 5263 ≤ 7100)),dy_one 7100]

theorem cuts (hn : 1 < (N:ℝ)) :
    1 ≤ bound N ∧ bound N ≤ N ∧ 1 ≤ radius N ∧ ⌊radius N⌋₊ ≤ N := by
  have a := Real.one_le_rpow hn.le (by norm_num : (0:ℝ) ≤ 1/50)
  have b := Real.one_le_rpow hn.le (by norm_num : (0:ℝ) ≤ 9/40)
  have h : radius N ≤ (N:ℝ) := by
    simpa only [radius,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn.le
      (by norm_num : (9:ℝ)/40 ≤ 1)
  exact ⟨(Nat.one_le_floor_iff _).mpr a,by simpa using cut_le hn,b,
    by simpa using Nat.floor_mono h⟩

theorem modulus_log (hx : dy 39999 ≤ log N) (ha : 0 < a) (hs : log a ≤ dy 5263)
    (hp : 0 < P) (hl : log P ≤ dy 7100) :
    log (((a * (P * ((bound N)^2 * ⌊radius N⌋₊^2)):ℕ):ℝ)*(a*lengthEnd N+1:ℕ)) ≤ 8*log N := by
  have hn := (Real.log_pos_iff (Nat.cast_nonneg N)).mp ((dy_pos _).trans_le hx)
  have p := zero_lt_one.trans hn
  have u : (a:ℝ) ≤ N := (log_le_log_iff (by positivity) p).mp
    (hs.trans ((dy_mono (by decide)).trans hx))
  have z : (P:ℝ) ≤ N := (log_le_log_iff (by positivity) p).mp
    (hl.trans ((dy_mono (by decide)).trans hx))
  obtain ⟨t,bt,r,br⟩ := cuts hn
  have ru := (Nat.one_le_floor_iff _).mpr r
  have b : ((a * (P * ((bound N)^2 * ⌊radius N⌋₊^2)):ℕ):ℝ) ≤ (N:ℝ)^6 := by
    rw [show (N:ℝ)^6 = N*(N*((N:ℝ)^2*N^2)) by ring]
    push_cast
    gcongr
  rw [log_mul (by positivity) (by positivity)]
  have v := log_le_log (by positivity) b
  rw [log_pow,Nat.cast_ofNat] at v
  have e := endpoints hx ha hs
  unfold τ at e
  linarith only [v,e,log_pos hn]

end
end Erdos287.Scheme13Growth
