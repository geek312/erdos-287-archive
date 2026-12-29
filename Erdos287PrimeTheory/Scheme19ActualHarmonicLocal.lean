import Erdos287PrimeTheory.Scheme19ActualPrimeExcision

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open Erdos287PrimeTheory.Chen
variable {N D k : ℕ}

theorem short_trivial (U s : ℕ) : |(short U s:ℝ)| ≤ tau s := by
  unfold short tau
  rw [Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a ∈ s.divisors.filter (· ≤ U), (1:ℝ) :=
      sum_le_sum (fun a _ => mu_bound _)
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast card_filter_le _ _

theorem shortPart_trivial (U : ℕ) (hp : 0 < k) :
    |(shortPart U k:ℝ)| ≤ 3*tau k^2 := by
  rw [initial_formula,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _r ∈ k.divisors, (3:ℝ)*tau k := by
      apply sum_le_sum
      intro r hr
      have u := (short_trivial U (k/r)).trans
        (tau_divides hp (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hr).1))
      have tr := tau_pos hp
      have a : |(smallMu U r:ℝ)| ≤ 1 := by
        change |((if r ≤ U then μ r else 0:ℤ):ℝ)| ≤ 1
        split
        · exact mu_bound _
        · norm_num
      have b : |((if k/r=1 then 2 else 0:ℤ):ℝ)| ≤ 2 := by split <;> norm_num
      rw [initial,Int.cast_mul,Int.cast_sub,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) a).trans
      exact (abs_sub _ _).trans (by linarith)
    _ = _ := by rw [sum_const,nsmul_eq_mul];unfold tau;ring

theorem harmonic_companion_column (N : ℕ) {D : ℕ} (dp : 0 < D) (hl : 1 ≤ log N)
    (np : 0 < N) :
    (∑ q ∈ hits N D, tau (companion q/D)^2) ≤ 2*N/(D:ℝ)*(4*log N)^4 := by
  let f (q : ℕ) := companion q/D
  have inj : Set.InjOn f ↑(hits N D) := by
    intro q h r k eq
    have p := (mem_filter.mp (mem_filter.mp h).1).2.pos
    have t := (mem_filter.mp (mem_filter.mp k).1).2.pos
    have e := congrArg (D*·) eq
    change D*(companion q/D) = D*(companion r/D) at e
    rw [Nat.mul_div_cancel' (mem_filter.mp h).2,Nat.mul_div_cancel' (mem_filter.mp k).2] at e
    unfold companion at e;omega
  let S := (hits N D).image f
  have aux (x : ℕ) (hx : x ∈ S) : x ∈ Icc 1 (2*N) ∧ (x:ℝ) ≤ 2*N/(D:ℝ) := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨u,dv⟩ := mem_filter.mp hq
    have h := (companion_range u).2
    have pp := (mem_filter.mp u).2.pos
    have pos : 0 < companion q := by unfold companion;omega
    unfold f
    refine ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos dv) dp,
      (Nat.div_le_self _ _).trans h.le⟩,?_⟩
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_le_self (companion q) D).trans h.le
  have hg : log N ≤ log (↑(2*N:ℕ):ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast (by omega : N ≤ 2*N))
  have lg : 2*log (↑(2*N:ℕ):ℝ) ≤ 4*log N := by
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  have hm := harmonic_bound 2 (show 0 < 2*N by positivity) (hl.trans hg)
  calc
    _ = ∑ x ∈ S, tau x^2 := (sum_image (f:=fun x => tau x^2) inj).symm
    _ ≤ ∑ x ∈ S, 2*N/(D:ℝ) * (tau x^2/x) := by
      apply sum_le_sum
      intro x hx
      have mp := (mem_Icc.mp (aux _ hx).1).1
      apply le_trans _ (mul_le_mul_of_nonneg_right (aux _ hx).2 (by positivity : 0 ≤ tau x^2/x))
      exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (sum_le_sum_of_subset_of_nonneg (show S ⊆ Icc 1 (2*N) from fun x hx => (aux _ hx).1)
        (by intros;positivity)).trans
      apply hm.trans
      exact pow_le_pow_left₀ (by linarith) lg _

end
end Erdos287PrimeTheory.Scheme19Actual
