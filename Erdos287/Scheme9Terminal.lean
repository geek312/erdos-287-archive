import Erdos287.PowerRange
import Erdos287.PowerRows.R4128
import Erdos287.Scheme9GRHIsolatedScales

/-! Preserve the true upper endpoint of the final prime-power interval.
No modular exponentiation is repeated in this file. -/
namespace Erdos287.Power
set_option exponentiation.threshold 8000
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

private theorem all_valid {l u : ℕ} {rs : List Row} (h : test l u rs = true) :
    ∀ r ∈ rs, r.valid = true := by
  induction rs generalizing l with
  | nil => simp
  | cons a rs ih =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
    intro r hr
    rcases List.mem_cons.mp hr with eq|mem
    · exact eq.symm ▸ h.1.1
    · exact ih h.2 r mem

private def tip : Row := rowsR4128[43]'(by decide +kernel)

private theorem tip_prime : (tip.z+1).Prime ∧ tip.q.Prime ∧ 0 < tip.s ∧ 2436559 < tip.q := by
  have inRows : tip ∈ rowsR4128 := List.getElem_mem (by decide +kernel : 43 < rowsR4128.length)
  have h := all_valid checkR4128 tip inRows
  simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨big,hs,size⟩,cert⟩,pr⟩ := h
  have hk : ∀ x ∈ ([2] : List ℕ), x.Prime := by simp [Nat.prime_two]
  have hq := certify_sound hk cert
  exact ⟨orderOK_sound hq hs size pr,hq,hs,big⟩

private theorem terminal_exact {M : ℕ} (h : ExceptionalMax M)
    (lower : 224 * 10^1998 < M) : Real.exp 1 * (tip.z : ℝ) < M := by
  by_contra! hi
  obtain ⟨hp,hq,hs,big⟩ := tip_prime
  have hz : tip.z ≤ 224 * 10^1998 := by decide +kernel
  exact pair_interval hq hs big hp (Nat.succ_le_of_lt (hz.trans_lt lower)) hi h

theorem terminal_exp {M : ℕ} (h : ExceptionalMax M) (lower : 224 * 10^1998 < M) :
    Real.exp 1 * ((6 * 17864702057^195 : ℕ) : ℝ) < M := by
  have hz : tip.z = 6 * 17864702057^195 := by decide +kernel
  rw [← hz]
  exact terminal_exact h lower

theorem terminal_numeric {M : ℕ} (h : ExceptionalMax M) (lower : 224 * 10^1998 < M) :
    2247099760 * 10^1991 < M := by
  have hz : 2247099760 * 10^1991 * 10000000000 ≤ 27182818283 * tip.z := by decide +kernel
  have he : (27182818283 : ℝ) ≤ 10000000000 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) tip.z)
  have hc : 27182818283 * (tip.z:ℝ) < 10000000000 * (M:ℝ) := by
    linarith only [hp,terminal_exact h lower]
  have hn : 27182818283 * tip.z < 10000000000 * M := by exact_mod_cast hc
  exact Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_comm M]; exact hz.trans_lt hn :
    2247099760 * 10^1991 * 10000000000 < M * 10000000000)

theorem sharp_density {A : Finset ℕ} (h : IsExceptionalSet A) :
    4323 * A.max' h.nonempty < 10000 * A.card := by
  let x : ℝ := (A.min' h.nonempty : ℝ)-1
  let M : ℝ := A.max' h.nonempty
  have hm : 0 < M := by
    dsimp only [M]
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (h.two_le _ (A.max'_mem h.nonempty)))
  have he : 5000/677 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hh : Real.exp 2 * x^2 < M*(2*x+2*(A.card:ℝ)-M) :=
    Scheme9Isolation.exact_quadratic_envelope h
  have hl := (mul_le_mul_of_nonneg_right he (sq_nonneg x)).trans_lt hh
  have hi : M * (4323*M) < M * (10000*(A.card:ℝ)) := by
    linarith only [hl,sq_nonneg (5000*x-677*M)]
  have hfin := lt_of_mul_lt_mul_left hi hm.le
  dsimp [M] at hfin
  exact_mod_cast hfin

theorem terminal_arity {A : Finset ℕ} (h : IsExceptionalSet A)
    (lower : 2247099760 * 10^1991 < A.max' h.nonempty) : 971 * 10^1997 < A.card := by
  have := sharp_density h
  omega

end Erdos287.Power
