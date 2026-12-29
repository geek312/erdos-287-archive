import Erdos287.Scheme15Interval
/-! The common divisor on a path edge exceeds the combined rounding errors. -/
namespace Erdos287.Scheme15Pool
open Real Scheme15Completion
noncomputable section
set_option maxHeartbeats 1400000

def prod4 (z : ℕ × ℕ × ℕ × ℕ) (q : ℕ) := q*z.1*z.2.1*z.2.2.1*z.2.2.2
def near (h : ℤ) (n : ℕ) : ℤ := n * round ((h:ℝ)/n)
def close (M : ℕ) (h : ℤ) (n : ℕ) : Prop :=
  |(h:ℝ)/n - round ((h:ℝ)/n)| < (M:ℝ)^(-(1:ℝ)/3)

variable {M n m u v w : ℕ} {h : ℤ}

theorem error_bound (np : 0 < n) (nm : n ≤ M) (cn : close M h n) :
    |(h:ℝ) - near h n| < (M:ℝ)^((2:ℝ)/3) := by
  have mp : 0 < (M:ℝ) := Nat.cast_pos.mpr (np.trans_le nm)
  have pn : 0 < (n:ℝ) := by positivity
  unfold near
  push_cast
  rw [show (h:ℝ)-n*round ((h:ℝ)/n) = (n:ℝ)*((h:ℝ)/n-round ((h:ℝ)/n)) by
    rw [mul_sub,mul_div_cancel₀ _ pn.ne'],abs_mul,abs_of_pos pn]
  refine (mul_lt_mul_of_pos_left cn pn).trans_le ?_
  have id : (M:ℝ)^((2:ℝ)/3) = M*(M:ℝ)^(-(1:ℝ)/3) := by
    rw [show (2:ℝ)/3 = 1 + -(1:ℝ)/3 by norm_num,Real.rpow_add mp, Real.rpow_one]
  rw [id]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nm) (by positivity)

theorem divisor_floor {a : ℕ} {z : ℤ} (dv : (a:ℤ) ∣ z) (ne : z ≠ 0) :
    (a:ℝ) ≤ |(z:ℝ)| := by
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natCast_dvd.mp dv)
  exact_mod_cast (show (a:ℤ) ≤ |z| by rw [← Int.natCast_natAbs]; exact_mod_cast h)

theorem coincide (mp : 1000000000000 ≤ M)
    (np : 0 < n) (nm : n ≤ M) (mp' : 0 < m) (mm : m ≤ M)
    (hu : 9/10*(M:ℝ)^((1:ℝ)/4)<u) (hv : 9/10*(M:ℝ)^((1:ℝ)/4)<v)
    (hw : 9/10*(M:ℝ)^((1:ℝ)/4)<w) (du : u*v*w∣n) (dv : u*v*w∣m)
    (cn : close M h n) (cm : close M h m) : near h n = near h m := by
  have p : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have g : 10 ≤ (M:ℝ)^((1:ℝ)/12) := by
    rw [Real.le_rpow_iff_log_le _ _] <;> try positivity
    have a : (10:ℝ)^12 ≤ M := by norm_num;exact_mod_cast mp
    have l := Real.log_le_log (by positivity) a
    rw [log_pow] at l
    push_cast at l
    linarith
  have lo : 2*(M:ℝ)^((2:ℝ)/3) ≤ ↑(u*v*w:ℕ) := by
    push_cast
    refine le_trans ?_ (mul_le_mul (mul_le_mul hu.le hv.le (by positivity)
      (by positivity)) hw.le (by positivity) (by positivity))
    have id : ((M:ℝ)^((1:ℝ)/4))^3 = (M:ℝ)^((1:ℝ)/12)*(M:ℝ)^((2:ℝ)/3) := by
      rw [← Real.rpow_mul_natCast p.le,← Real.rpow_add p]; norm_num
    have a := mul_le_mul_of_nonneg_right g (show 0 ≤ (M:ℝ)^((2:ℝ)/3) by positivity)
    nlinarith only [a,id,show 0 ≤ (M:ℝ)^((2:ℝ)/3) by positivity]
  by_contra ne
  have d : (↑(u*v*w:ℕ):ℤ) ∣ near h n - near h m :=
    dvd_sub (dvd_mul_of_dvd_left (by exact_mod_cast du) _)
      (dvd_mul_of_dvd_left (by exact_mod_cast dv) _)
  have q := lo.trans (divisor_floor d (sub_ne_zero.mpr ne))
  rw [Int.cast_sub,le_abs] at q
  have j := abs_lt.mp (error_bound np nm cn)
  have k := abs_lt.mp (error_bound mp' mm cm)
  rcases q with a | a <;> linarith

theorem impossible (np : 0<n) (nm : n ≤ M) (cn : close M h n)
    (lo : -(Nat.lcmUpto (cut M):ℤ) < 2*h)
    (hi : 2*h ≤ Nat.lcmUpto (cut M)) (large : (M:ℝ)^((2:ℝ)/3) < |(h:ℝ)|)
    (dv : ∀ p k : ℕ, p.Prime → p^(k+1) ≤ cut M → (↑(p^(k+1):ℕ):ℤ) ∣ near h n) :
    False := by
  have cl := (error_bound np nm cn).trans large
  have nz : near h n ≠ 0 := by
    intro bad
    rw [bad,Int.cast_zero,sub_zero] at cl
    exact lt_irrefl _ cl
  have d : Nat.lcmUpto (cut M) ∣ (near h n).natAbs := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
      (Int.natAbs_ne_zero.mpr nz)).mp
    intro p hp
    rw [Nat.factorization_lcmUpto _ hp]
    cases f : Nat.log p (cut M) with
    | zero => exact Nat.zero_le _
    | succ k =>
      have nn : cut M ≠ 0 := by intro r;rw [r,Nat.log_zero_right] at f;omega
      rw [← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr nz)]
      apply Int.natCast_dvd.mp
      exact dv p k hp (by rw [← f];exact Nat.pow_log_le_self _ nn)
  have a := divisor_floor (Int.natCast_dvd.mpr d) nz
  have l : -(Nat.lcmUpto (cut M):ℝ) < 2*h := by exact_mod_cast lo
  have r : 2*(h:ℝ) ≤ Nat.lcmUpto (cut M) := by exact_mod_cast hi
  have z : 2*|(h:ℝ)| ≤ Nat.lcmUpto (cut M) := by
    rw [← abs_of_pos (show (0:ℝ)<2 by norm_num),← abs_mul,abs_le]
    exact ⟨l.le,r⟩
  have y := abs_sub_abs_le_abs_sub (near h n:ℝ) (h:ℝ)
  rw [abs_sub_comm (near h n:ℝ)] at y
  linarith only [cl,z,a,y]

end
end Erdos287.Scheme15Pool
