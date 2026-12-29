import Erdos287PrimeTheory.Scheme17ModelNormalize
import Erdos287PrimeTheory.Scheme17CoprimeBasic

namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000

def modelMoment (d : ℕ) (R : ℝ) : Prop :=
  ∀ Y : ℕ, (∑ n ∈ Icc 1 Y, (|modelH d n|+|modelK d n|)/(n:ℝ)^(3/4:ℝ)) ≤ R

def modelLog (d : ℕ) (L : ℝ) : Prop :=
  ∀ Y : ℕ, |parityFactor d| + (∑ n ∈ Icc 1 Y, |modelK d n|/(n:ℝ)) ≤ L

theorem modelEuler_sum {d : ℕ} {R : ℝ} (b : modelMoment d R) :
    Summable (fun n => ‖modelEuler d n‖) := by
  apply summable_of_sum_range_le (c:=R) (fun _ => norm_nonneg _)
  intro Y
  cases Y with
  | zero => simpa using b 0
  | succ Y =>
    rw [show range (Y+1) = insert 0 (Icc 1 Y) by ext; simp;omega,
      sum_insert (by simp),show ‖modelEuler d 0‖=0 by simp [modelEuler],zero_add]
    apply le_trans _ (b Y)
    apply sum_le_sum
    intro i hi
    have p : 1 ≤ (i:ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
    rw [modelEuler,norm_eq_abs,abs_div,Nat.abs_cast]
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg (modelK d i)))
      (Nat.cast_nonneg i)).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (rpow_le_self_of_one_le p (by norm_num)))

theorem fractional_floor {x y : ℝ} (px : 0 ≤ x) (le : x ≤ y)
    (q : ℕ) (lo : (q:ℝ) ≤ x) (hi : x ≤ q+1) :
    |(q:ℝ)-x| ≤ y^(3/4:ℝ) := by
  rw [abs_sub_comm,abs_of_nonneg (by linarith)]
  rcases le_total 1 y with h|h
  · exact (show x-(q:ℝ) ≤ 1 by linarith).trans (one_le_rpow h (by norm_num))
  · exact (show x-(q:ℝ) ≤ y by linarith [Nat.cast_nonneg (α:=ℝ) q]).trans
      (Real.self_le_rpow_of_le_one (px.trans le) h (by norm_num))

theorem nat_ratio_floor {u d j : ℕ} (pd : 0 < d) (pj : 0 < j) :
    ((u/d/j:ℕ):ℝ) ≤ ((u:ℝ)/d)/j ∧ ((u:ℝ)/d)/j ≤ ((u/d/j:ℕ):ℝ)+1 := by
  rw [Nat.div_div_eq_div_mul,div_div,←Nat.cast_mul]
  constructor
  · rw [le_div_iff₀ (by positivity)];exact_mod_cast Nat.div_mul_le_self u (d*j)
  · rw [div_le_iff₀ (by positivity),add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (Nat.mul_pos pd pj)).le

theorem untwisted_prefix {u d : ℕ} {X R : ℝ} (pd : 0 < d) (le : (u:ℝ)/d ≤ X)
    (b : modelMoment d R) :
    |(∑ i ∈ Icc 1 (u/d), modelG d i) - (u:ℝ)/d * ∑' n, modelEuler d n| ≤
      X^(3/4:ℝ)*R := by
  have nx := le_trans (by positivity : 0 ≤ (u:ℝ)/d) le
  have lim := (modelEuler_sum b).of_norm.hasSum.tendsto_sum_nat
  apply le_of_tendsto ((tendsto_const_nhds (x:=∑ i ∈ Icc 1 (u/d), modelG d i)).sub
    ((tendsto_const_nhds (x:=(u:ℝ)/d)).mul lim)).abs
  filter_upwards [eventually_gt_atTop (u/d)] with Y hy
  let s := Icc 1 (Y-1)
  have eq : (∑ i ∈ Icc 1 (u/d), modelG d i) =
      ∑ j ∈ s, modelH d j * ((u/d/j:ℕ):ℝ) := by
    rw [←modelH_zeta,mul_comm,sum_mul_Icc]
    apply Eq.trans _ (sum_subset (s₁:=Icc 1 (u/d)) (s₂:=s)
      (f:=fun j => modelH d j * ((u/d/j:ℕ):ℝ)) (Icc_subset_Icc_right (by omega)) ?_)
    · apply sum_congr rfl
      intro j hj
      congr 1
      simp only [ArithmeticFunction.natCoe_apply]
      rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i hi => by
        simp [zeta_apply,show i ≠ 0 by have := (mem_Icc.mp hi).1;omega])]
      simp
    · intro i hi h
      have := (mem_Icc.mp hi).1
      simp only [mem_Icc] at h
      simp [Nat.div_eq_of_lt (show u/d < i by omega)]
  have sy : 0 < Y := Nat.zero_lt_of_lt hy
  have eq' : range Y = insert 0 s := by ext; simp [s];omega
  rw [eq,eq',sum_insert (by simp [s]),show modelEuler d 0 = 0 by simp [modelEuler],
    zero_add,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (b (Y-1)) (rpow_nonneg nx _))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have pj : 0 < j := (mem_Icc.mp hj).1
  have k := nat_ratio_floor (u:=u) pd pj
  have r := fractional_floor (by positivity)
    (div_le_div_of_nonneg_right le (Nat.cast_nonneg j)) _ k.1 k.2
  rw [Real.div_rpow nx (Nat.cast_nonneg _)] at r
  rw [modelEuler,show (u:ℝ)/d*(modelH d j / j) = modelH d j*((u:ℝ)/d/j) by ring,
    ←mul_sub,abs_mul]
  apply (mul_le_mul (le_add_of_nonneg_right (abs_nonneg (modelK d j))) r (by positivity)
    (by positivity)).trans
  exact le_of_eq (by ring)

end
end Erdos287PrimeTheory.Fusion

