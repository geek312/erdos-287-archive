import Erdos287.Scheme13Stability

namespace Erdos287.Scheme13Gram
open Finset Erdos287GapTheory.AffineSieve LocalModel Ordinary PrimeConditioned
open Scheme12Deletion Scheme13LabelBound Scheme13Stability
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T W d : ℕ}

theorem ordinary_relative (hW : W ≠ 0) (hd : 0 < d)
    (r : Roots ι T (preMod W (d+1))) (inj : ∀ p,Function.Injective (r p))
    {y : (ι → ℕ) → ℝ} (hy : Decreasing y T (preMod W (d+1)))
    (cap : (Fintype.card ι:ℝ)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := (Fintype.card ι:ℝ)^2
    |modelMean full (fun x => Z r y x ^ 2)-diagonal y T P| ≤ 2*c/d * diagonal y T P := by
  intro P c
  have b := relative hW hd owner_inj hy.1 (ordinary hy) (sq_nonneg _) cap
    (fun p z => crossingError ((p.val:ℝ)-1) z) (fun p => error_bound (p:=p))
  let U := support (ι:=ι) T P
  let f := fun (u v : ι → ℕ) (p : PrimeIndex T P) => (owner u p,owner v p)
  have diag : (∑ u ∈ U, ∑ v ∈ U, y u*y v*∏ p,pairedBase p (f u v p))=diagonal y T P := by
    refine sum_congr rfl fun u hu => ?_
    rw [sum_eq_single u]
    · dsimp only [f]; rw [base_product_full hu hu,if_pos rfl,pow_two]
    · intro v hv n; dsimp only [f]; rw [base_product_full hu hv,if_neg n.symm,mul_zero]
    · exact fun n => False.elim (n hu)
  have eq : (∑ u ∈ U, ∑ v ∈ U, y u*y v*∏ p,
      (pairedBase p (f u v p)+crossingError ((p.val:ℝ)-1) (f u v p))) =
      modelMean full (fun x => Z r y x ^ 2) := by
    rw [Ordinary.gram]
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
      congrArg (_ * ·) (prod_congr rfl fun p _ => (local_labels r inj hu hv p).symm)
  rw [← eq,← diag]
  exact b

theorem single_relative (hW : W ≠ 0) (hd : 0 < d)
    (r : Roots ι T (preMod W (d+1))) (inj : ∀ p,Function.Injective (r p))
    {y : (ι → ℕ) → ℝ} (hy : Decreasing y T (preMod W (d+1)))
    (m : ι) (cap : 2*((Fintype.card (Remaining m):ℝ)+1)*Fintype.card (Remaining m) ≤ d) :
    let P := preMod W (d+1)
    let c := 2*((Fintype.card (Remaining m):ℝ)+1)*Fintype.card (Remaining m)
    |modelMean (sifted r m) (fun x => Z r y x ^ 2)-projectedDiagonal m y T P| ≤
      2*c/d * projectedDiagonal m y T P := by
  intro P c
  let U := projected m T P
  let Y := folded m y T P
  have nn : ∀ a ∈ U, 0 ≤ Y a := fun _ _ =>
    sum_nonneg fun _ h => div_nonneg (hy.1 _ (mem_filter.mp h).1) (Nat.cast_nonneg _)
  have b := relative hW hd (encode_inj m) nn (folded_stable m hy) (by positivity) cap
    (fun p z => pairedError ((p.val:ℝ)-1) z) (fun p => error_mass (large hW hd p))
  let f := fun (u v : ι → ℕ) (p : PrimeIndex T P) => (encode m u p,encode m v p)
  have diag : (∑ u ∈ U, ∑ v ∈ U, Y u*Y v*∏ p,pairedBase p (f u v p))=projectedDiagonal m y T P := by
    refine sum_congr rfl fun u hu => ?_
    rw [sum_eq_single u]
    · dsimp only [f]; rw [base_product m hu hu,if_pos rfl,pow_two]
    · intro v hv n; dsimp only [f]; rw [base_product m hu hv,if_neg n.symm,mul_zero]
    · exact fun n => False.elim (n hu)
  have eq : (∑ u ∈ U, ∑ v ∈ U, Y u*Y v*∏ p,
      (pairedBase p (f u v p)+pairedError ((p.val:ℝ)-1) (f u v p))) =
      modelMean (sifted r m) (fun x => Z r y x ^ 2) := by
    rw [projected_gram]
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
      congrArg (_ * ·) (prod_congr rfl fun p _ => (gram_labels r inj m hu hv p).symm)
  rw [← eq,← diag]
  exact b

end
end Erdos287.Scheme13Gram
