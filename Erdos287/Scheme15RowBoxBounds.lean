import Erdos287.Scheme15RowBoxDefs

/-! Deterministic size estimates for the factor boxes. -/
namespace Erdos287.Scheme15Pool
open Finset Real
noncomputable section
set_option maxHeartbeats 1400000

variable {M q : ℕ} {A B : Finset ℕ} {X c : ℝ}

theorem four_quarters (M : ℕ) : ((M:ℝ)^((1:ℝ)/4))^4 = M := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem box_card (hc : 0 < c) (hq : 0 < (q:ℝ)) (hp : 0 < X) (he : X^4 = M)
    (a : c*(X/q) ≤ A.card) (b : c*X ≤ B.card) :
    min c (c^4) * (M:ℝ) / q ≤ ((A ×ˢ (B ×ˢ (B ×ˢ B))).card:ℝ) := by
  simp only [card_product,Nat.cast_mul]
  calc
    _ ≤ c^4 * (M:ℝ) / q := by gcongr; exact min_le_right _ _
    _ = c*(X/q)*(c*X*(c*X*(c*X))) := by rw [← he]; ring
    _ ≤ _ := by gcongr

theorem product_location {a b c d : ℕ} (hq : 0 < (q:ℝ)) (hp : 0 < X) (he : X^4 = M)
    (av : 9/10*(X/q) < a ∧ (a:ℝ)<X/q) (bv : 9/10*X < b ∧ (b:ℝ)<X)
    (cv : 9/10*X < c ∧ (c:ℝ)<X) (dv : 9/10*X < d ∧ (d:ℝ)<X) :
    M < 2*(q*a*b*c*d) ∧ q*a*b*c*d < M := by
  have l : 9/10*X < (q:ℝ)*a := by
    rw [mul_comm (q:ℝ),← div_lt_iff₀ hq,mul_div_assoc]
    exact av.1
  have u : (q:ℝ)*a < X := by rw [mul_comm,← lt_div_iff₀ hq]; exact av.2
  have lo : (M:ℝ) < 2*((q:ℝ)*a*b*c*d) := by
    calc
      _ < 2*(9/10*X*(9/10*X)*(9/10*X)*(9/10*X)) := by
        rw [← he]
        linarith only [show 0 < X^4 by positivity]
      _ ≤ _ := by gcongr <;> first | exact l.le | exact bv.1.le | exact cv.1.le | exact dv.1.le
  have hi : (q:ℝ)*a*b*c*d < M := by
    rw [← he,show X^4=X*X*X*X by ring]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (mul_le_mul (mul_le_mul u.le bv.2.le (by positivity) hp.le) cv.2.le (by positivity)
        (by positivity)) dv.2 (by positivity) (by positivity)
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

theorem box_assemble (hc : 0 < c) (qp : 0 < q) (hp : 0 < X) (xe : X=(M:ℝ)^((1:ℝ)/4))
    (a : c*(X/q) ≤ A.card) (b : c*X ≤ B.card)
    (ha : ∀ x ∈ A, 9/10*(X/q) < x ∧ (x:ℝ)<X/q ∧ Even (q*x))
    (hb : ∀ x ∈ B, 9/10*X < x ∧ (x:ℝ)<X)
    (hd : ∀ u ∈ A, ∀ v ∈ B, ∀ w ∈ B, ∀ t ∈ B,
      q*u*v*w*t ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/10)⌋₊) :
    SupplyBox M q (min c (c^4)) A B := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr qp
  have he : X^4 = M := xe.symm ▸ four_quarters M
  unfold SupplyBox
  rw [← xe]
  refine ⟨box_card hc hq hp he a b,?_,?_,?_,hb,?_⟩
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans a
  · have sub : A ⊆ Icc 1 ⌊X/q⌋₊ := by
      intro j hj
      obtain ⟨l,u,_⟩ := ha j hj
      exact mem_Icc.mpr ⟨Nat.cast_pos.mp (lt_trans (by positivity) l),Nat.le_floor u.le⟩
    have bound := card_le_card sub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at bound
    refine ((Nat.cast_le.mpr bound).trans (Nat.floor_le (by positivity))).trans ?_
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hp.le (by norm_num)) hq.le
  · intro j hj
    obtain ⟨l,u,e⟩ := ha j hj
    refine ⟨?_,u,e⟩
    rw [mul_comm (q:ℝ),← div_lt_iff₀ hq,mul_div_assoc]
    exact l
  · rintro ⟨u,v,w,t⟩ hu
    simp only [mem_product] at hu
    obtain ⟨i,j,k,l⟩ := hu
    obtain ⟨lo,hi⟩ := product_location hq hp he
      ⟨(ha u i).1,(ha u i).2.1⟩ (hb v j) (hb w k) (hb t l)
    exact ⟨lo,hi,hd u i v j w k t l⟩

end
end Erdos287.Scheme15Pool
