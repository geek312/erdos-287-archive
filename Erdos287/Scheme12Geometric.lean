import Mathlib

/-! A single finite geometric partition simultaneously approximates the
two weighted integrals on [exp(-1),1] from below. -/
namespace Erdos287.Scheme12Geometric
open Finset Real
noncomputable section

private theorem step_bound {n : ℝ} (hn : 0 < n) :
    n*(exp (1/(n+1))-1) ≤ 1 := by
  let t := 1/(n+1)
  have e : n = (n+1)*(-t+1) := by unfold t; field_simp; ring
  have h : n*exp t ≤ n+1 := by
    calc
      _ = (n+1)*(-t+1)*exp t := by rw [← e]
      _ ≤ (n+1)*exp (-t)*exp t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_one_le_exp (-t)) (by positivity)) (exp_pos _).le
      _ = _ := by rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
  change n*(exp t-1) ≤ 1
  linarith

private theorem ratio_bound {n : ℝ} (hn : 0 < n) :
    1/(n+2) ≤ 1-exp (-(1/(n+1))) := by
  let t := 1/(n+1)
  have h := one_div_le_one_div_of_le (by unfold t; positivity : 0 < t+1) (add_one_le_exp t)
  have e : 1/(n+2) = 1-1/(t+1) := by
    unfold t
    field_simp
    ring
  rw [e,exp_neg,← one_div]
  exact sub_le_sub_left h _

private theorem gap : 0 < 1-2*exp (-1) := by
  rw [exp_neg,← div_eq_mul_inv]
  exact sub_pos.mpr ((div_lt_one (exp_pos _)).mpr (by linarith [exp_one_gt_d9]))

theorem partition {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ∃ n : ℕ, ∃ b : ℕ → ℝ, StrictMono b ∧ exp (-1) < b 0 ∧ b n = 1 ∧
      c ≤ (∑ i ∈ Finset.range n, (b (i+1)-b i) / b (i+1)) ∧
      (1-2*exp (-1))*c ≤ ∑ i ∈ Finset.range n, (b (i+1)-b i)*(1-exp (-1)/b i) := by
  let a := exp (-1)
  let g := 1-2*a
  have ha : 0 < a := exp_pos _
  have hg : 0 < g := gap
  have hu' : 0 < 1-c := sub_pos.mpr hu
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2*c/(1-c)) (a/(g*(1-c))))
  obtain ⟨s₁,s₂⟩ := max_lt_iff.mp hn
  have pn : 0 < (n:ℝ) := lt_trans (by positivity) s₁
  have big₁ := (div_lt_iff₀ hu').mp s₁
  have big₂ := (div_lt_iff₀ (mul_pos hg hu')).mp s₂
  let t := 1/((n:ℝ)+1)
  have pt : 0 < t := by unfold t; positivity
  let b := fun i : ℕ => exp (-1 + ((i:ℝ)+1)*t)
  have pb (i : ℕ) : 0 < b i := exp_pos _
  have top : b n = 1 := by
    unfold b t
    rw [mul_one_div,div_self (by positivity),neg_add_cancel,exp_zero]
  have ratio (i : ℕ) : b (i+1) = b i * exp t := by
    unfold b
    rw [← exp_add,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  refine ⟨n,b,?_,?_,top,?_,?_⟩
  · intro i j h
    exact exp_lt_exp.mpr (add_lt_add_right
      (mul_lt_mul_of_pos_right (add_lt_add_left (by exact_mod_cast h) 1) pt) (-1))
  · simp only [b,Nat.cast_zero,zero_add,one_mul,exp_lt_exp]
    linarith
  · have s : c ≤ (n:ℝ)*(1/((n:ℝ)+2)) := by
      rw [mul_one_div,le_div_iff₀ (by positivity : 0 < (n:ℝ)+2)]
      linarith only [big₁]
    calc
      _ ≤ _ := s
      _ ≤ (n:ℝ)*(1-exp (-t)) :=
        mul_le_mul_of_nonneg_left (ratio_bound pn) pn.le
      _ = ∑ _i ∈ range n, (1-exp (-t)) := by rw [sum_const,card_range,nsmul_eq_mul]
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [ratio,exp_neg]
        have h := pb i
        field_simp
  · have eq (i : ℕ) :
        (b (i+1)-b i)*(1-a/b i) = (b (i+1)-b i) - a*(exp t-1) := by
      rw [ratio]
      have h := pb i
      field_simp
    have h₀ : b 0 - a ≤ g*(1-c) := by
      have low : a ≤ n*(g*(1-c)) := big₂.le
      have loss : (n:ℝ) * (exp t - 1) ≤ 1 := step_bound pn
      have init : b 0 = a * exp t := by simp [b,a,exp_add]
      apply le_of_mul_le_mul_left _ pn
      rw [init]
      linarith only [low,mul_le_mul_of_nonneg_left loss ha.le]
    change g*c ≤ ∑ i ∈ range n, (b (i+1)-b i)*(1-a/b i)
    simp_rw [eq]
    rw [sum_sub_distrib,sum_range_sub,top,sum_const,card_range,nsmul_eq_mul]
    have loss : (n:ℝ) * (exp t - 1) ≤ 1 := step_bound pn
    unfold g at h₀ ⊢
    linarith only [h₀,mul_le_mul_of_nonneg_left loss ha.le]

end
end Erdos287.Scheme12Geometric
