import Erdos287.Scheme18APRows

namespace Erdos287.Scheme18AP
open Finset Real Filter ArithmeticFunction Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {m : ℕ} (R : Rows m)

def repeatedBudget := R.A*R.B*m.factorial

theorem support_cost (d : ℕ) :
    vonMangoldt d * (occur R d).card ≤ vonMangoldt d +
      (if d ∈ (repeatedBudget R).divisors then (2*m:ℝ)*vonMangoldt d else 0) +
      (if d ∈ Icc 1 m then (m:ℝ)^2*(vonMangoldt d / d) else 0) := by
  have nn := vonMangoldt_nonneg (n:=d)
  by_cases nz : vonMangoldt d = 0
  · simp [nz]
  have pp := vonMangoldt_ne_zero_iff.mp nz
  have dp := pp.pos
  by_cases u : (occur R d).card ≤ 1
  · apply le_trans (b:=vonMangoldt d)
    · exact mul_le_of_le_one_right nn (by exact_mod_cast u)
    split_ifs <;> linarith [show 0 ≤ (2*m:ℝ)*vonMangoldt d by positivity,
      show 0 ≤ (m:ℝ)^2*(vonMangoldt d/d) by positivity]
  have pos : 0 < repeatedBudget R := Nat.mul_pos (Nat.mul_pos R.a R.b) (Nat.factorial_pos _)
  rw [if_pos (show d ∈ (repeatedBudget R).divisors from Nat.mem_divisors.mpr ⟨repeated R (lt_of_not_ge u),pos.ne'⟩)]
  apply (mul_le_mul_of_nonneg_left (count_occur R pp) nn).trans
  by_cases dm : d ≤ m
  · rw [if_pos (mem_Icc.mpr ⟨dp,dm⟩)]
    have q : 0 ≤ (m:ℝ)*vonMangoldt d := by positivity
    simp only [div_eq_mul_inv]
    linarith
  · rw [if_neg (fun h => dm (mem_Icc.mp h).2),add_zero]
    have q : (m:ℝ)/d ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (not_le.mp dm).le)
    nlinarith [mul_le_mul_of_nonneg_left q
      (show 0 ≤ (m:ℝ)*vonMangoldt d by positivity)]

theorem sum_cost {L : ℕ} (pos : 0 < L) (common : ∀ z ∈ pairs m, R.h z ∣ L) :
    ∑ z ∈ pairs m, Real.log (R.h z) =
      ∑ d ∈ L.divisors, vonMangoldt d * (occur R d).card := by
  have eq (d : ℕ) : vonMangoldt d * (occur R d).card =
      ∑ z ∈ pairs m, if d ∣ R.h z then vonMangoldt d else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm];rfl
  simp_rw [eq]
  rw [sum_comm (s:=L.divisors)]
  apply sum_congr rfl
  intro z hz
  have h : L.divisors.filter (fun d => d ∣ R.h z) = (R.h z).divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,(R.pos z hz).ne'⟩,fun h => ⟨⟨h.1.trans (common z hz),pos.ne'⟩,h.1⟩⟩
  rw [←sum_filter,h,vonMangoldt_sum]

theorem short_cost (hm : 0 < m) :
    ∑ d ∈ Icc 1 m, vonMangoldt d / d ≤ Real.log m * (1+Real.log m) := by
  have h := Scheme16Div.harmonic 0 m hm
  simp only [pow_zero,pow_one] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (log_nonneg (by exact_mod_cast hm)))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have r := mem_Icc.mp hd
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (vonMangoldt_le_log.trans
    (log_le_log (Nat.cast_pos.mpr r.1) (Nat.cast_le.mpr r.2))) (by positivity)

theorem total_cost (hm : 0 < m) {L : ℕ} (pos : 0 < L)
    (common : ∀ z ∈ pairs m, R.h z ∣ L) :
    ∑ z ∈ pairs m, Real.log (R.h z) ≤ Real.log L +
      (2*m:ℝ)*Real.log (repeatedBudget R) + (m:ℝ)^2 * (Real.log m * (1+Real.log m)) := by
  rw [sum_cost R pos common]
  apply (sum_le_sum fun d _ => support_cost R d).trans
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,vonMangoldt_sum,←mul_sum,←mul_sum]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [←vonMangoldt_sum]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ => vonMangoldt_nonneg)
  · apply le_trans _ (short_cost hm)
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))

end
end Erdos287.Scheme18AP

