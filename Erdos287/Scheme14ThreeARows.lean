import Erdos287.Scheme14ThreeAError

/-! Absolute AP charges on the single and auxiliary-square transforms. -/
namespace Erdos287.Scheme14ThreeARows
open Real Finset Erdos287GapTheory.AffineSieve LocalModel
open Scheme11Grouped Scheme12AuxRows Scheme13Price Scheme13BasicRows Scheme13System
open Scheme11SelbergAux (Q)
open Scheme13ThetaSum (nonneg prime_nn)
open Scheme14ThreeAError Scheme14ThreeAGrowth
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ} {i j : ι}
  {d e : ι → ℕ} {P T N r u : ℕ} {R : ℝ} {E : ℕ → ℝ}
theorem pair_row (s : System A P) (c : Context (A i) P T N R E)
    (ne : i ≠ j) (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j)
    (hr : r ∈ Icc 1 ⌊R⌋₊) (hu : u ∈ Icc 1 ⌊R⌋₊) :
    let t := Nat.lcm r u
    |row A d e i j P t N (lengthEnd N) thetaAt - spanLen N (lengthEnd N) / P.totient * density d e P t| ≤
      charge E (A i) P d e t := by
  intro t
  obtain ⟨yes,no⟩ := reduced_row s ne hd he hr hu
  by_cases ok : allowed d e P t
  · obtain ⟨b,hφ,p,hp,hco,eq⟩ := yes ok
    rw [eq,density,charge,if_pos ok,if_pos ok]
    simpa only [Nat.cast_mul] using c.price b hp hco hφ
  · rw [no ok,density,if_neg ok,mul_zero,sub_self,abs_zero]
    rw [charge,if_neg ok]
theorem single_row (s : System A P) (c : Context (A i) P T N R E)
    (hd : d ∈ marked T P i i) (he : e ∈ marked T P i i) :
    |Scheme11Single.row A d e P N (lengthEnd N) (fun n => thetaAt (form A i n)) -
      spanLen N (lengthEnd N) / P.totient * primeKernel i d e| ≤ charge E (A i) P d e 1 := by
  obtain ⟨d₀,di,_⟩ := mem_filter.mp hd
  obtain ⟨e₀,ei,_⟩ := mem_filter.mp he
  have hi : lcms d e i = 1 := by simp [lcms,di,ei]
  have h := Scheme11Single.single_transform s d₀ e₀ hi
  by_cases hc : compatible (lcms d e)
  · obtain ⟨p,hp,hco,law⟩ := h.1 hc
    have ok : allowed d e P 1 := ⟨hc,by simp,by simp⟩
    have hφ := totient_split s d₀ e₀ ok i
    have spec := modulus_specs (v:=(d,e)) d₀ e₀ hc
    simp only [modulus,mul_one,Nat.totient_one,spec.2.2.2] at hφ
    have r : 1 ≤ ⌊R⌋₊ := (Nat.one_le_floor_iff _).mpr c.rp
    have b := Nat.mul_le_mul_left (A i) (Nat.mul_le_mul_left P (spec.2.1.trans
      (Nat.le_mul_of_pos_right _ (pow_pos (show 0 < ⌊R⌋₊ from r) 2))))
    rw [law N (lengthEnd N) thetaAt,charge,if_pos ok,modulus,mul_one,primeKernel,if_pos ⟨hc,di,ei⟩]
    simpa only [Nat.cast_prod,one_div] using c.price b hp hco hφ
  · rw [h.2 hc,primeKernel,if_neg (fun h => hc h.1),mul_zero,sub_self,abs_zero]
    exact le_of_eq (by rw [charge,if_neg (fun h => hc h.1)])
theorem single (s : System A P) (c : Context (A i) P T N 1 E)
    (l : (ι → ℕ) → ℝ) (ht : T ≤ N) :
    |(∑ n ∈ Icc N (lengthEnd N), presieve P n * weight A (support T P) l n * thetaAt (form A i n)) -
      spanLen N (lengthEnd N) / P.totient * algebraic l (primeKernel i) T P| ≤
      total l i i P T 1 (A i) E := by
  have h' : (∑ n ∈ Icc N (lengthEnd N), presieve P n * weight A (support T P) l n * thetaAt (form A i n)) =
      ∑ n ∈ Icc N (lengthEnd N), presieve P n * weight A (marked T P i i) l n * thetaAt (form A i n) := by
    refine sum_congr rfl fun n hn => ?_
    by_cases hp : (form A i n).Prime
    · rw [erase_pair s l (ht.trans (mem_Icc.mp hn).1) hp hp]
    · simp [thetaAt,prime,hp]
  rw [h',Scheme11Single.transform_identity A l _ P N (lengthEnd N) (fun n => thetaAt (form A i n)),
    prime_algebraic]
  have one : Scheme11SelbergAux.coeff P 1 1 = 1 := by
    simp [Scheme11SelbergAux.coeff]
    exact div_self (Scheme11SelbergAux.mass_pos P (le_refl 1)).ne'
  simp only [total,Nat.floor_one,Icc_self,sum_singleton,one,mul_one,Nat.lcm_self]
  simp_rw [Finset.mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_))
  rw [mul_left_comm (spanLen _ _ / _), ← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (single_row s c hd he) (abs_nonneg _)

set_option maxHeartbeats 900000 in
theorem double (s : System A P) (c : Context (A i) P T N R E)
    (l : (ι → ℕ) → ℝ) (ne : i ≠ j) :
    |(∑ n ∈ Icc N (lengthEnd N), presieve P n * weight A (marked T P i j) l n *
      thetaAt (form A i n) * (Q P R (form A j n))^2) -
      spanLen N (lengthEnd N) / P.totient * mainForm l i j P T R| ≤
      total l i j P T R (A i) E := by
  rw [square_transform]
  unfold mainForm quad total
  simp_rw [Finset.mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_))))
  rw [mul_left_comm (spanLen _ _ / _),← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (pair_row s c ne hd he hr hu) (abs_nonneg _)

theorem theta_lower (s : System A P) (c : Context (A i) P T N 1 E)
    (l : (ι → ℕ) → ℝ) (ht : T ≤ N)
    {Y : ℝ} (hy : log (A i*(lengthEnd N)+1:ℕ) ≤ Y) :
    spanLen N (lengthEnd N) / P.totient * algebraic l (primeKernel i) T P ≤
      Y * (∑ n ∈ Icc N (lengthEnd N), presieve P n * weight A (support T P) l n * prime (form A i n)) +
      total l i i P T 1 (A i) E := by
  have a := (abs_le.mp (single s c l ht)).1
  have h : (∑ n ∈ Icc N (lengthEnd N), presieve P n * weight A (support T P) l n * thetaAt (form A i n)) ≤
      Y * (∑ n ∈ Icc N (lengthEnd N), presieve P n * weight A (support T P) l n * prime (form A i n)) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun n hn => ?_
    unfold thetaAt
    rw [← mul_assoc,mul_comm Y]
    exact mul_le_mul_of_nonneg_left
      ((log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _))
        (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.mul_le_mul_left _ (mem_Icc.mp hn).2)))).trans hy)
      (mul_nonneg (nonneg _ _ _ _ _) (prime_nn _))
  linarith only [a,h]

theorem theta_upper (s : System A P) (c : Context (A i) P T N R E)
    (l : (ι → ℕ) → ℝ) (ne : i ≠ j) (ht : T ≤ N) (hr : ⌊R⌋₊ ≤ N) (hl : 0 < N) :
    log N * (∑ n ∈ Icc N (lengthEnd N), presieve P n * weight A (support T P) l n *
        prime (form A i n) * prime (form A j n)) ≤
      spanLen N (lengthEnd N) / P.totient * mainForm l i j P T R +
      total l i j P T R (A i) E := by
  refine (mul_le_mul_of_nonneg_left (Scheme11SelbergAux.pair_majorant s l i j ht c.rp hr)
    (log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hl))).trans ?_
  refine le_trans ?_ (sub_le_iff_le_add'.mp (abs_le.mp (double s c l ne)).2)
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  have ll : N ≤ form A i n := (mem_Icc.mp hn).1.trans
    ((Nat.le_mul_of_pos_left n (s.slope i)).trans (Nat.le_succ _))
  unfold thetaAt
  rw [← mul_assoc (log N),mul_comm (log N),← mul_assoc _ (prime _) (log _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr ll))
      (mul_nonneg (nonneg _ _ _ _ _) (prime_nn _))) (sq_nonneg _)

end
end Erdos287.Scheme14ThreeARows
