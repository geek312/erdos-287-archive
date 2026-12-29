import Erdos287.Scheme16TypeIIDiagonal
import Erdos287.Scheme16TypeIIDiff
namespace Erdos287.Scheme16TypeII
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 500000

open Scheme16Div
variable {V H T : ℕ}

theorem squares (vp : 0 < V) : ∑ n ∈ Icc 1 V, tau n ^ 2 ≤ (V:ℝ)*(1+Real.log V)^4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic 2 V vp) (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨a,b⟩ := mem_Icc.mp hn
  calc
    _ = (n:ℝ) * (tau n ^ 2 / n) := by rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) (by positivity)

theorem tau_one {x : ℕ} (p : 0 < x) : 1 ≤ tau x := by
  exact_mod_cast (show 1 ≤ x.divisors.card from
    card_pos.mpr ⟨x,Nat.mem_divisors.mpr ⟨dvd_refl x,p.ne'⟩⟩)

theorem differences (hp : 0 < H) :
    (∑ h ∈ Icc 1 H, ∑ k ∈ Icc 1 H, tau (Nat.dist h k)) ≤
      4 * (H:ℝ)^2 * (1+Real.log H)^32 := by
  apply le_trans _ (distance H hp)
  apply sum_le_sum
  intro h hh
  apply sum_le_sum
  intro k hk
  have p := (mem_Icc.mp hh).1
  have q := (mem_Icc.mp hk).1
  have d : tau (Nat.dist h k) ≤ tau (Nat.dist h k)^2 := by
    exact_mod_cast (Nat.le_mul_self (Nat.dist h k).divisors.card).trans_eq
      (sq (Nat.dist h k).divisors.card).symm
  refine d.trans ?_
  have e : (1:ℝ) ≤ tau h * tau k := one_le_mul_of_one_le_of_one_le (tau_one p) (tau_one q)
  refine (le_mul_of_one_le_left (sq_nonneg _) e).trans ?_
  exact le_mul_of_one_le_right (by unfold tau;positivity)
    (by exact_mod_cast (Nat.gcd_pos_of_pos_left k p))

theorem log_ge (vp : 0 < V) : (1:ℝ) ≤ 1 + Real.log V := by
  exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast vp))

theorem log_mono (hp : 0 < H) (vh : H ≤ V) :
    1 + Real.log H ≤ 1 + Real.log V :=
  add_le_add_right (Real.log_le_log (by positivity) (Nat.cast_le.mpr vh)) _

theorem same_mass (vp : 0 < V) (hp : 0 < H) (tp : 0 < T) (th : T*H ≤ V) :
    (∑ n ∈ Icc 1 V, tau n ^ 2) * (∑ t ∈ Icc 1 T, tau t) *
    (∑ h ∈ Icc 1 H, ∑ k ∈ Icc 1 H, tau (Nat.dist h k)) * H ≤
       4*(V:ℝ)^2*(H:ℝ)^2*(1+Real.log V)^38 := by
  have hv := (Nat.le_mul_of_pos_left H tp).trans th
  have tv := (Nat.le_mul_of_pos_right T hp).trans th
  have sl := (divisor_mass T tp).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (log_ge tp))
      (log_mono tp tv) 2) (Nat.cast_nonneg _))
  have dl := (differences hp).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (log_ge hp))
      (log_mono hp hv) 32) (by positivity))
  have z := zero_le_one.trans (log_ge vp)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (squares vp) sl
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)) dl
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
    (Nat.cast_nonneg H)).trans ?_
  calc
    _ = 4*(V:ℝ)*(H:ℝ)^2*(1+Real.log V)^38 * (T*H) := by ring
    _ ≤ 4*(V:ℝ)*(H:ℝ)^2*(1+Real.log V)^38 * V :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast th) (by positivity)
    _ = _ := by ring

end
end Erdos287.Scheme16TypeII
