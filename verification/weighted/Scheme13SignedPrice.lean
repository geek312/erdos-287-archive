import verification.Scheme13GroupGram

/-! A scalar bound for the contribution of an arbitrarily scored row.
Unused coordinates are free, and the cost is linear in the row weight. -/
namespace Erdos287.Scheme13SignedPrice
open Real Finset Erdos287GapTheory.Maynard.Cube
open Scheme13BoxInner Scheme13RowGram Scheme13GroupGram
open scoped Classical
noncomputable section
set_option maxHeartbeats 1550000

def value (a b H : ℝ) := b*H/(a+2*H)

theorem scalar {δ b I H U V Q : ℝ} (hδ : 0 < δ) (hb : 2*δ < b)
    (hi : 0 < I) (hh : 0 ≤ H) (score : U^2 ≤ H*V) (joint : U^2 ≤ I*(δ*V+Q)) :
    U^2 ≤ I*(V+2/b*Q)*value ((b-2*δ)*I) b H := by
  have h : 0 < b := by linarith
  have a := sub_pos.mpr hb
  unfold value
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have v := mul_le_mul_of_nonneg_right score (show 0 ≤ (b-2*δ)*I by positivity)
  have w := mul_le_mul_of_nonneg_right joint hh
  have e : I*(V+2/b*Q)*(b*H) = I*H*(b*V+2*Q) := by field_simp
  rw [e]; linarith only [v,w]

variable {K : ℕ} {δ b : ℝ} {f : V K → ℝ}
variable {ι γ : Type} [Fintype ι] [Fintype γ]

def J (δ : ℝ) (f : V K → ℝ) (i : Fin K) := dot δ f (op δ i f)

def row (δ : ℝ) (f : V K → ℝ) (z : ι → Fin K) (c : ι → ℝ) :=
  ∑ i, if c i ≠ 0 then J δ f (z i) else 0

def Active (z : γ → ι → Fin K) (c : γ → ι → ℝ) :=
  Set.InjOn (fun i : γ × ι => z i.1 i.2) {i | c i.1 i.2 ≠ 0}

theorem nonneg (hd : 0 < δ) (hf : Continuous f) (i : Fin K) : 0 ≤ J δ f i := by
  apply nonneg_of_mul_nonneg_right _ hd
  rw [J,← diagonal hd.le i hf]
  exact pos _ _

theorem row_nn (hd : 0 < δ) (hf : Continuous f) (z : ι → Fin K) (c : ι → ℝ) :
    0 ≤ row δ f z c := by
  apply sum_nonneg
  intro i _
  split
  · exact nonneg hd hf _
  · exact le_rfl

theorem single_bound (hd : 0 < δ) (hf : Continuous f) (z : ι → Fin K) (c : ι → ℝ) :
    (single δ f z c)^2 ≤ row δ f z c * squares δ f z c := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
  · intro i _
    split
    · exact nonneg hd hf _
    · exact le_rfl
  · exact fun i _ => mul_nonneg (sq_nonneg _) (nonneg hd hf _)
  intro i _
  split
  · unfold J; exact le_of_eq (by ring)
  · rename_i h
    simp [not_ne_iff.mp h]

theorem cost (hd : 0 < δ) (hb : 2*δ < b) (hf : Continuous f)
    (hi : 0 < dot δ f f) (z : ι → Fin K) (c : ι → ℝ) :
    (single δ f z c)^2 ≤ dot δ f f*price δ f z c b *
      value ((b-2*δ)*dot δ f f) b (row δ f z c) :=
  scalar hd hb hi (row_nn hd hf z c) (single_bound hd hf z c) (gram z c hd.le hf hi)

theorem total {z : γ → ι → Fin K} {c : γ → ι → ℝ} (hd : 0 < δ) (hf : Continuous f)
    (hz : Active z c) : ∑ g, row δ f (z g) (c g) ≤ hits δ f := by
  let T := univ.filter (fun i : γ × ι => c i.1 i.2 ≠ 0)
  let j := fun i : γ × ι => z i.1 i.2
  have q : Set.InjOn j T := fun _ a _ b h => hz (mem_filter.mp a).2 (mem_filter.mp b).2 h
  have u : ∑ g, row δ f (z g) (c g) = ∑ i ∈ T.image j, J δ f i := by
    rw [sum_image q]
    unfold T
    rw [sum_filter,Fintype.sum_prod_type]
    rfl
  rw [u]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nonneg hd hf i)

end
end Erdos287.Scheme13SignedPrice
