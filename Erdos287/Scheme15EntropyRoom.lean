import Erdos287.Scheme15Consecutive
import Erdos287.Scheme14EntropyCutoff

/-! The constants in the entropy test are evaluated on logarithmic scales.
This proof uses no comparison with the lcm of the site cofactors. -/
namespace Erdos287.Scheme15
open Finset Real Scheme12ExplicitFar Scheme12FarCDF Scheme14 Scheme14Entropy
open Scheme13IteratedScale Scheme13ScaleRatio
noncomputable section
set_option maxHeartbeats 1600000

variable {C D h K M : ℕ}

theorem width_le (hc : 256 ≤ C) : width C ≤ C := by
  have hp : 1 ≤ (C:ℝ) := by exact_mod_cast (show 1 ≤ C by omega)
  have l := log_le_log (by norm_num : (0:ℝ) < 2^8) (show (2:ℝ)^8 ≤ C by exact_mod_cast hc)
  rw [log_pow,Nat.cast_ofNat] at l
  have hx : (4:ℝ) ≤ log C := by linarith only [l,log_two_gt_d9]
  have ll := log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ log C by linarith)
  rw [log_pow,Nat.cast_ofNat] at ll
  have hy : 1 ≤ log (log C) := by linarith only [ll,log_two_gt_d9]
  have xp : 0 < log C := by linarith
  have s : scale (third C) ≤ log C := by
    rw [triple hp (by linarith) hy]
    refine (mono (log_le_self (zero_le_one.trans hy))).trans ((square hy).trans ?_)
    rw [sq]
    exact (mul_self_le_mul_self (zero_le_one.trans hy) (Scheme14Entropy.log_sqrt xp)).trans
      (Real.mul_self_sqrt xp.le).le
  unfold width
  exact (mul_le_mul_of_nonneg_left s (div_nonneg (by positivity) xp.le)).trans_eq
    (div_mul_cancel₀ _ xp.ne')

theorem z_log {H : ℕ} (hm : 2^H ≤ M) : (H:ℝ) ≤ 2*log M := by
  have a := log_le_log (by positivity : (0:ℝ) < 2^H) (show (2:ℝ)^H ≤ M by exact_mod_cast hm)
  rw [log_pow] at a
  linarith only [a,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) H)]

theorem log_tower (u : ℕ) : log (tower u) ≤ dy u := by
  unfold tower
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])

theorem log_factor (hk : (K:ℝ) ≤ dy 5000) : log (1/factor K) ≤ 32 * dy 240000 := by
  have a : log (tower 240000) ≤ dy 240000 := log_tower _
  have b : dy 100000 ≤ dy 240000 := dy_mono (by decide)
  have c := hk.trans (dy_mono (by decide : 5000 ≤ 240000))
  have p : 0 < (tower 240000:ℝ) := Nat.cast_pos.mpr (tower_pos _)
  have pp := Scheme15Trial.c_pos
  rw [factor,one_div,log_inv,log_div pp.ne' (by positivity),log_mul p.ne' (by positivity),
    log_pow,Scheme15Trial.c,log_exp,Nat.cast_mul,Nat.cast_ofNat]
  change -(-dy 100000 - (log (tower 240000) + 17*(K:ℝ)*log 2)) ≤ _
  linarith only [a,b,c,dy_pos 240000,mul_le_mul_of_nonneg_left
    (show log 2 ≤ 1 by linarith [log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) K)]

theorem dimension_cost (hk : (K:ℝ) ≤ dy 5000) : (136*(K:ℝ))^2 ≤ dy 240000 := by
  have a : 136*(K:ℝ) ≤ dy (8+5000) :=
    (mul_le_mul (by norm_num [dy] : (136:ℝ) ≤ dy 8) hk (by positivity) (dy_pos _).le).trans_eq
      (dy_add _ _)
  rw [sq]
  exact ((mul_self_le_mul_self (by positivity) a).trans_eq (dy_add _ _)).trans (dy_mono (by decide))

theorem entropy_room (hh : 30 ≤ h) (big : 2^tower h ≤ M)
    (hd : 2^256*D ≤ tower h) (hk : (K:ℝ) ≤ dy 5000) :
    cutoff (max D 256) K (factor K) ≤ log M := by
  have xl := z_log big
  have bn : dy (240000+10) ≤ (tower h:ℝ) := by unfold dy; exact_mod_cast upper_power hh
  rw [← dy_add,show dy 10 = 1024 by norm_num [dy]] at bn
  have a : 1000000000 * D ≤ tower h :=
    (Nat.mul_le_mul_right _ (by decide : 1000000000 ≤ 2^256)).trans hd
  have b : 1000000000 * 256 ≤ tower h :=
    (show 1000000000 * 256 ≤ (2:ℕ)^40 by decide).trans
      ((raise_two (by decide : 40 ≤ 240000+10)).trans (upper_power hh))
  have bound : (1000000000:ℝ) * (max D 256 : ℕ) ≤ tower h := by
    exact_mod_cast (show 1000000000 * max D 256 ≤ tower h from by
      rcases le_total D 256 with u|u
      · rw [max_eq_right u];exact b
      · rw [max_eq_left u];exact a)
  have pos := dy_pos 240000
  have hl := width_le (le_max_right D 256)
  refine max_le ?_ (max_le ?_ ?_)
  · linarith only [hl,bound,xl,Nat.cast_nonneg (α:=ℝ) (max D 256)]
  · linarith only [dimension_cost hk,pos,bn,xl]
  · linarith only [log_factor hk,pos,bn,xl]

end
end Erdos287.Scheme15

