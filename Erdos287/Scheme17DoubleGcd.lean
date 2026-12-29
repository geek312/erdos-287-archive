import Erdos287.Scheme17DoubleCore

/-! The long and the second short entry each lose the common divisor.
Counts here are for pairs of positions, before the divisor weights. -/
namespace Erdos287.Scheme17Double
open Finset Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem reciprocal_tail {D T : ℕ} (dp : 0 < D) :
    ∑ g ∈ Ioc D T, (1:ℝ)/(g:ℝ)^2 ≤ 1/(D:ℝ) := by
  rcases le_total D T with lt|lt
  · refine Eq.trans_le ?_ (inverse_tail dp lt)
    symm
    refine sum_bij' (fun n _ => n+1) (fun n _ => n-1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Ioc];rw [mem_Ico] at hi;omega
    · intro i hi; rw [mem_Ico];rw [mem_Ioc] at hi;omega
    · intro i _; omega
    · intro i hi; simp only [mem_Ioc] at hi;omega
    intro i _
    simp
  rw [Ioc_eq_empty_of_le lt,sum_empty]
  positivity

def rectangle (q s A b M J W V n r k : ℕ) :=
  longSet q s A b M J r n ×ˢ shortSet W V n (q*s*k)

theorem rectangle_le {q s A b M J W V n r k : ℕ}
    (pr : 0 < q*s*r) (pk : 0 < q*s*k) (dj : q*s*r ≤ J) (dv : q*s*k ≤ V) :
    ((rectangle q s A b M J W V n r k).card:ℝ) ≤
      4*J*V / ((q:ℝ)*s)^2 / ((r:ℝ)*k) := by
  have qp := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pr)
  have sp := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pr)
  have rp := Nat.pos_of_mul_pos_left pr
  have kp := Nat.pos_of_mul_pos_left pk
  rw [rectangle,card_product,Nat.cast_mul]
  apply le_trans (mul_le_mul (long_bound pr dj) (short_bound pk dv)
    (Nat.cast_nonneg _) (by positivity))
  push_cast
  exact le_of_eq (by field_simp; ring)

/-- One short entry n=W+i is held fixed. The pair (j,k) denotes
m=M+j, n₂=W+k, and r,u are existential divisor labels. -/
theorem large_gcd_tail {q s A b M J W V D i : ℕ} (qp : 0 < q) (sp : 0 < s)
    (dp : 0 < D) (vj : V ≤ J) (iv : i < V) (T : Finset (ℕ × ℕ))
    (sub : T ⊆ range J ×ˢ range V)
    (event : ∀ z ∈ T, z.2 ≠ i ∧ ∃ r u : ℕ, D < r.gcd u ∧
      Row q s A b r (M+z.1) (W+i) ∧ Row q s A b u (M+z.1) (W+z.2)) :
    (T.card:ℝ) ≤ 4*J*V / ((q:ℝ)*s)^2 / D := by
  let box := fun g => rectangle q s A b M J W V (W+i) g g
  have inc : T ⊆ (Ioc D (V/(q*s))).biUnion box := by
    rintro ⟨j,k⟩ hz
    obtain ⟨hj,hk⟩ := mem_product.mp (sub hz)
    obtain ⟨ne,r,u,lo,h₁,h₂⟩ := event _ hz
    let g := r.gcd u
    have f := h₁.short h₂ (Nat.gcd_dvd_left r u) (Nat.gcd_dvd_right r u)
    have dv : q*s*g ≤ V := by
      by_contra! e
      apply ne
      exact ((Nat.ModEq.add_left_cancel' W f).eq_of_lt_of_lt (iv.trans e)
        ((mem_range.mp hk).trans e)).symm
    have up := (Nat.le_div_iff_mul_le (Nat.mul_pos qp sp)).mpr
      (show g*(q*s) ≤ V by rw [mul_comm];exact dv)
    exact mem_biUnion.mpr ⟨g,mem_Ioc.mpr ⟨lo,up⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨hj,h₁.restrict (Nat.gcd_dvd_left _ _)⟩,mem_filter.mpr ⟨hk,f⟩⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card inc).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum,← mul_one_div]
  apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal_tail dp (T:=V/(q*s))) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro g hg
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hg
  have dv : q*s*g ≤ V := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos qp sp)).mp hi
  have gp := dp.trans lo
  have pp := Nat.mul_pos (Nat.mul_pos qp sp) gp
  rw [sq (g:ℝ),mul_one_div]
  exact rectangle_le pp pp (dv.trans vj) dv

end
end Erdos287.Scheme17Double
