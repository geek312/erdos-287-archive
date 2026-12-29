import Erdos287.Scheme13ThetaRows

namespace Erdos287.Scheme13ThetaSum
open Real Finset Erdos287GapTheory.AffineSieve LocalModel
open Scheme9Isolation Scheme11Grouped Scheme12AuxRows Scheme13Price Scheme13BasicRows
open Scheme13ThetaRows Scheme13System
open Scheme11SelbergAux (Q square_variation)
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ} {i j : ι}
  {P T L U x₀ : ℕ} {C X R : ℝ}

def variation (l : (ι → ℕ) → ℝ) (T P : ℕ) := ∑ d ∈ support T P, |l d|

theorem marked_charge (l : (ι → ℕ) → ℝ) (i j : ι) (T P : ℕ) :
    (∑ d ∈ marked T P i j, ∑ e ∈ marked T P i j, |l d * l e|) ≤ variation l T P ^ 2 := by
  simp_rw [abs_mul]
  rw [← sum_mul_sum,← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)) _

theorem single (s : System A P) (c : Context (A i) P T L U x₀ C X R)
    (l : (ι → ℕ) → ℝ) (ht : T ≤ L) :
    |(∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n * thetaAt (form A i n)) -
      spanLen L U / P.totient * algebraic l (primeKernel i) T P| ≤
      variation l T P ^ 2 * R^2 * fee C X (A i*U+1) := by
  have h' : (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n * thetaAt (form A i n)) =
      ∑ n ∈ Icc L U, presieve P n * weight A (marked T P i i) l n * thetaAt (form A i n) := by
    refine sum_congr rfl fun n hn => ?_
    by_cases hp : (form A i n).Prime
    · rw [erase_pair s l (ht.trans (mem_Icc.mp hn).1) hp hp]
    · simp [thetaAt,prime,hp]
  rw [h',Scheme11Single.transform_identity A l _ P L U (fun n => thetaAt (form A i n)),
    prime_algebraic]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((marked_charge l i i T P).trans
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ c.rp))) (zero_le_one.trans c.big))
  rw [sum_mul]
  simp_rw [sum_mul,Finset.mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_))
  rw [mul_left_comm (spanLen _ _ / _), ← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (single_row s c hd he) (abs_nonneg _)

set_option maxHeartbeats 900000 in
theorem double (s : System A P) (c : Context (A i) P T L U x₀ C X R)
    (l : (ι → ℕ) → ℝ) (ne : i ≠ j) :
    |(∑ n ∈ Icc L U, presieve P n * weight A (marked T P i j) l n *
      thetaAt (form A i n) * (Q P R (form A j n))^2) -
      spanLen L U / P.totient * mainForm l i j P T R| ≤
      variation l T P ^ 2 * R^2 * fee C X (A i*U+1) := by
  rw [square_transform]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul (marked_charge l i j T P) (square_variation P c.rp)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _))
      (zero_le_one.trans c.big))
  unfold mainForm quad
  simp_rw [sum_mul,Finset.mul_sum,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_))))
  rw [mul_left_comm (spanLen _ _ / _),← mul_sub,abs_mul,abs_mul (l d * l e)]
  exact mul_le_mul_of_nonneg_left (pair_row s c ne hd he hr hu) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

omit [DecidableEq ι] in
theorem nonneg (A : ι → ℕ) (S : Finset (ι → ℕ)) (l : (ι → ℕ) → ℝ) (P n : ℕ) :
    0 ≤ presieve P n * weight A S l n := by
  unfold presieve weight
  split <;> positivity

theorem prime_nn (n : ℕ) : 0 ≤ prime n := by unfold prime; split <;> norm_num

theorem theta_lower (s : System A P) (c : Context (A i) P T L U x₀ C X R)
    (l : (ι → ℕ) → ℝ) (ht : T ≤ L)
    {Y : ℝ} (hy : log (A i*U+1:ℕ) ≤ Y) :
    spanLen L U / P.totient * algebraic l (primeKernel i) T P ≤
      Y * (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n * prime (form A i n)) +
      variation l T P ^ 2 * R^2 * fee C X (A i*U+1) := by
  have a := (abs_le.mp (single s c l ht)).1
  have h : (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n * thetaAt (form A i n)) ≤
      Y * (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n * prime (form A i n)) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun n hn => ?_
    unfold thetaAt
    rw [← mul_assoc,mul_comm Y]
    exact mul_le_mul_of_nonneg_left
      ((log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _))
        (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.mul_le_mul_left _ (mem_Icc.mp hn).2)))).trans hy)
      (mul_nonneg (nonneg _ _ _ _ _) (prime_nn _))
  linarith only [a,h]

theorem theta_upper (s : System A P) (c : Context (A i) P T L U x₀ C X R)
    (l : (ι → ℕ) → ℝ) (ne : i ≠ j) (ht : T ≤ L) (hr : ⌊R⌋₊ ≤ L) (hl : 0 < L) :
    log L * (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n *
        prime (form A i n) * prime (form A j n)) ≤
      spanLen L U / P.totient * mainForm l i j P T R +
      variation l T P ^ 2 * R^2 * fee C X (A i*U+1) := by
  refine (mul_le_mul_of_nonneg_left (Scheme11SelbergAux.pair_majorant s l i j ht c.rp hr)
    (log_nonneg (show (1:ℝ) ≤ L by exact_mod_cast hl))).trans ?_
  refine le_trans ?_ (sub_le_iff_le_add'.mp (abs_le.mp (double s c l ne)).2)
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  have ll : L ≤ form A i n := (mem_Icc.mp hn).1.trans
    ((Nat.le_mul_of_pos_left n (s.slope i)).trans (Nat.le_succ _))
  unfold thetaAt
  rw [← mul_assoc (log L),mul_comm (log L),← mul_assoc _ (prime _) (log _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr ll))
      (mul_nonneg (nonneg _ _ _ _ _) (prime_nn _))) (sq_nonneg _)

end
end Erdos287.Scheme13ThetaSum
