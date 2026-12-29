import verification.Scheme13BoxInner

/-! A constraint on arbitrary (even nonsymmetric) common tests and
nonuniform site scores. The diagonal removes one copy of the side δ. -/
namespace Erdos287.Scheme13RowGram
open Finset Erdos287GapTheory.Maynard.Cube Scheme13BoxInner
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
variable {n : ℕ} {ι : Type} [Fintype ι] {f : V n → ℝ} {δ b : ℝ}
variable (δ : ℝ) (f : V n → ℝ) (z : ι → Fin n) (c : ι → ℝ)

def fieldSum (x : V n) := ∑ i, c i * op δ (z i) f x

def single := ∑ i, c i * dot δ f (op δ (z i) f)

def squares := ∑ i, c i ^ 2 * dot δ f (op δ (z i) f)

def pairs := ∑ i, ∑ j, if i = j then 0 else
  c i * c j * dot δ (op δ (z i) f) (op δ (z j) f)

def price (b : ℝ) := squares δ f z c + 2/b * pairs δ f z c

variable {δ f}

theorem field_cont (hf : Continuous f) : Continuous (fieldSum δ f z c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (op_cont _ hf)

theorem field_dot {g : V n → ℝ} (hg : Continuous g) (hf : Continuous f) :
    dot δ g (fieldSum δ f z c) = ∑ i, c i * dot δ g (op δ (z i) f) := by
  unfold fieldSum
  rw [dot_sum (F:=fun i x => c i * op δ (z i) f x) hg
    (fun _ => continuous_const.mul (op_cont _ hf))]
  simp_rw [scale]

theorem single_eq (hf : Continuous f) :
    dot δ f (fieldSum δ f z c) = single δ f z c := field_dot z c hf hf

theorem pair_identity (hd : 0 ≤ δ) (hf : Continuous f) :
    dot δ (fieldSum δ f z c) (fieldSum δ f z c) =
      δ * squares δ f z c + pairs δ f z c := by
  rw [field_dot z c (field_cont z c hf) hf,squares,pairs,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Scheme13BoxInner.symm,field_dot z c (op_cont (z i) hf) hf,mul_sum]
  let t := fun j => c i * (c j * dot δ (op δ (z i) f) (op δ (z j) f))
  have diag : δ * (c i^2 * dot δ f (op δ (z i) f)) =
      ∑ j, if i = j then t j else 0 := by
    simp only [sum_ite_eq,mem_univ,if_true]
    unfold t
    rw [diagonal hd _ hf]
    ring
  rw [diag,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold t
  split <;> ring

theorem gram (hd : 0 ≤ δ) (hf : Continuous f) (hi : 0 < dot δ f f) :
    (single δ f z c)^2 ≤ dot δ f f * (δ*squares δ f z c+pairs δ f z c) := by
  rw [← single_eq z c hf,← pair_identity z c hd hf]
  exact cauchy hf (field_cont z c hf) hi

theorem squares_nonneg (hd : 0 < δ) (hf : Continuous f) : 0 ≤ squares δ f z c := by
  apply sum_nonneg
  intro i _
  apply mul_nonneg (sq_nonneg _)
  apply nonneg_of_mul_nonneg_right _ hd
  rw [← diagonal hd.le _ hf]
  exact pos _ _

theorem price_lower (hd : 0 < δ) (hu : 2*δ ≤ b) (hf : Continuous f)
    (hi : 0 < dot δ f f) : 2/b * (single δ f z c)^2 ≤ dot δ f f * price δ f z c b := by
  have hb : 0 < b := by linarith
  have l : 2/b*δ ≤ 1 := by rw [div_mul_eq_mul_div,div_le_iff₀ hb]; linarith
  have u := mul_le_mul_of_nonneg_right l (mul_nonneg hi.le (squares_nonneg z c hd hf))
  unfold price
  linarith only [u,mul_le_mul_of_nonneg_left (gram z c hd.le hf hi) (show 0 ≤ 2/b by positivity)]

end
end Erdos287.Scheme13RowGram
