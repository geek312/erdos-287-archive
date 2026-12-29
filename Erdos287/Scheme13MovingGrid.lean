import Erdos287.Scheme13EntropyTheta

/-! A finite geometric grid, now with the minimum band width retained. -/
namespace Erdos287.Scheme13MovingGrid
open Finset Real Scheme13EntropyTheta
open private step_bound ratio_bound from Erdos287.Scheme12Geometric
noncomputable section

theorem bounds : 1/3 ≤ exp (-1) ∧ exp (-1) ≤ 3/8 := by
  rw [exp_neg,← one_div]
  constructor
  · exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_d9])
  · rw [div_le_iff₀ (exp_pos _)]
    linarith [exp_one_gt_d9]

def retain (M : ℕ) := 1 - 4/y M

theorem margin {M : ℕ} (hy : 72 ≤ y M) :
    0 < retain M ∧ retain M < 1 ∧ 1/2 ≤ retain M := by
  have yp : 0 < y M := by linarith
  have lo : 4/y M ≤ 1/2 := (div_le_iff₀ yp).mpr (by linarith)
  unfold retain
  exact ⟨by linarith,by linarith [show 0 < 4/y M by positivity],by linarith⟩

theorem partition {M : ℕ} (hy : 72 ≤ y M) (hm : 12*y M ≤ (M:ℝ)) :
    ∃ n : ℕ, ∃ b : ℕ → ℝ, StrictMono b ∧ exp (-1) < b 0 ∧ b n = 1 ∧
      exp (-1)*M + 1 ≤ b 0 * M ∧
      (∀ i, 3 ≤ (1-retain M)*(b (i+1)-b i)*precision M) ∧
      retain M ≤ (∑ i ∈ range n, (b (i+1)-b i)/b (i+1)) ∧
      (1-2*exp (-1))*retain M ≤ ∑ i ∈ range n, (b (i+1)-b i)*(1-exp (-1)/b i) := by
  let a := exp (-1)
  let g := 1-2*a
  let c := retain M
  let n := ⌈y M⌉₊
  have yp : 0 < y M := by linarith
  have lower : y M ≤ n := Nat.le_ceil _
  have upper : (n:ℝ) < y M+1 := Nat.ceil_lt_add_one yp.le
  have ha : 0 < a := exp_pos _
  have ha₁ : 1/3 ≤ a := bounds.1
  have ha₂ : a ≤ 3/8 := bounds.2
  have pn : 0 < (n:ℝ) := yp.trans_le lower
  have hu := (margin hy).2.1
  have gap : 1-c = 4/y M := by unfold c retain; ring
  have aup : 4 ≤ (n:ℝ)*(1-c) := by
    rw [gap,← mul_div_assoc,le_div_iff₀ yp]
    linarith only [lower]
  have big₁ : 2*c < (n:ℝ)*(1-c) := by
    change c < 1 at hu
    linarith only [hu,aup]
  have big₂ : a < (n:ℝ)*(g*(1-c)) := by
    have g₁ : 1/4 ≤ g := by unfold g; linarith only [ha₂]
    linarith only [ha₂,mul_le_mul g₁ aup (by norm_num) (by linarith : 0 ≤ g)]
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
  have init : b 0 = a * exp t := by simp [b,a,exp_add]
  have dt : 1 ≤ 2*y M*t := by
    unfold t
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    linarith
  have dif (u : ℝ) (hu : a ≤ u) : 1 ≤ 6*y M*(u*exp t-u) := by
    have inc := mul_le_mul_of_nonneg_left (add_one_le_exp t) (ha.le.trans hu)
    linarith only [dt,mul_le_mul_of_nonneg_left inc yp.le,
      mul_le_mul_of_nonneg_right (ha₁.trans hu) (mul_pos yp pt).le]
  refine ⟨n,b,?_,?_,top,?_,?_,?_,?_⟩
  · intro i j h
    exact exp_lt_exp.mpr (add_lt_add_right
      (mul_lt_mul_of_pos_right (add_lt_add_left (by exact_mod_cast h) 1) pt) (-1))
  · simp only [b,Nat.cast_zero,zero_add,one_mul,exp_lt_exp]
    linarith
  · rw [init]
    have inc : 0 ≤ a*exp t-a := sub_nonneg.mpr
      (le_mul_of_one_le_right ha.le (one_le_exp pt.le))
    change a*M + 1 ≤ a*exp t * M
    linarith only [dif a le_rfl,
      mul_le_mul_of_nonneg_right (show 6*y M ≤ M by linarith only [hm,yp]) inc]
  · intro i
    have l : a ≤ b i := by
      apply exp_le_exp.mpr
      exact le_add_of_nonneg_right (by positivity)
    rw [ratio,show 1-retain M = 4/y M from gap,precision]
    have eq : 4/y M*(b i*exp t-b i)*(200*y M^2) =
        800*y M*(b i*exp t-b i) := by field_simp; ring
    rw [eq]
    linarith only [dif (b i) l]
  · change c ≤ _
    have s : c ≤ (n:ℝ)*(1/((n:ℝ)+2)) := by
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
end Erdos287.Scheme13MovingGrid
