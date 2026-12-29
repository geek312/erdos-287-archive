import Erdos287.Scheme16Scales

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion Scheme13EntropyTheta
noncomputable section
set_option maxHeartbeats 1600000

open private sum_recip_Ioc_lt_log log_lt_sum_recip_Icc from Erdos287.Scheme11Loss
variable {M a : ℕ}

theorem Scale.lower (s : Scale M) : (M:ℝ)/4 ≤ start M :=
  s.bs.2.2.2.2.2.1.trans (Nat.cast_le.mpr s.point.1)

theorem Scale.nat (s : Scale M) : 2 ≤ start M ∧ start M ≤ M := by
  have u := s.point.2.1
  have m : (100:ℝ) ≤ M := by exact_mod_cast s.bs.1
  exact ⟨by exact_mod_cast (show (2:ℝ) ≤ start M by linarith [s.lower]),by omega⟩

theorem lower_mass (ap : 0 < a) (am : a ≤ M) {d : ℝ} (ds : d ≤ 1)
    (hi : (a:ℝ) ≤ exp (-1)*(1-d)*M) :
    1+d ≤ (mass (Icc a M):ℝ) := by
  rw [cast_mass]
  refine le_trans ?_ (log_lt_sum_recip_Icc ap am).le
  have f := log_le_sub_one_of_pos (show 0 < exp 1*a / ((M:ℝ)+1) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp] at f
  have g : exp 1*a / ((M:ℝ)+1) ≤ 1-d := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hi (exp_pos 1).le
    rw [← mul_assoc,← mul_assoc,exp_neg,mul_inv_cancel₀ (exp_pos _).ne'] at h
    linarith
  rw [log_div (by positivity) (by positivity)]
  linarith

theorem Scale.interval (s : Scale M) :
    1+shift M ≤ (mass (Icc (start M) M):ℝ) ∧
    (mass (Icc (start M) M):ℝ) ≤ 1+shift M+8*unit M := by
  obtain ⟨al,am⟩ := s.nat
  have p := s.up
  have e := s.r
  have dp : 0 ≤ shift M := by unfold shift;positivity
  have d : shift M ≤ 1 := by linarith [s.bs.2.2.1,s.k]
  have b : (100:ℝ) ≤ M := by exact_mod_cast s.bs.1
  have a : 0 < (start M:ℝ)-1 := by linarith [s.lower]
  refine ⟨lower_mass (by omega) am d s.point.2.2.2,?_⟩
  have id : Icc (start M) M = Ioc (start M-1) M := by ext;simp;omega
  rw [cast_mass,id]
  refine (sum_recip_Ioc_lt_log (by omega) (by omega)).le.trans ?_
  rw [Nat.cast_sub (by omega : 1 ≤ start M),Nat.cast_one]
  have mp : 0 < (M:ℝ) := by linarith
  have f := log_le_sub_one_of_pos (show 0 < exp (-1)*M/((start M:ℝ)-1) by positivity)
  rw [log_div (by positivity) a.ne',log_mul (by positivity) mp.ne',log_exp] at f
  have g : exp (-1)*M/((start M:ℝ)-1) ≤ 1+shift M+8*unit M := by
    rw [div_le_iff₀ a]
    have z := mul_le_mul_of_nonneg_left s.point.2.2.1.le (show 0 ≤ 1+shift M by positivity)
    have x := mul_le_mul_of_nonneg_right s.sm (mul_pos (exp_pos (-1)) mp).le
    have v := mul_le_mul_of_nonneg_right exp_bounds.2 (mul_pos p mp).le
    have h := mul_le_mul_of_nonneg_left (show (M:ℝ) ≤ 5*((start M:ℝ)-1) by linarith [s.lower]) p.le
    linarith only [s.big,z,x,v,h,d]
  rw [log_div mp.ne' a.ne']
  linarith only [f,g]

end
end Erdos287.Scheme16
