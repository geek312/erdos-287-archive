import Erdos287.Scheme16BilinearNorms

namespace Erdos287.Scheme17Prune
open Finset Real Scheme16Div
noncomputable section
set_option maxHeartbeats 600000

/-- A cut made before expanding the von Mangoldt weight. -/
def smallPowers (w k : ℕ) :=
  ((Icc 1 w).filter Nat.Prime ×ˢ Icc 1 k).image (fun z => z.1^z.2)

theorem lost_powers {w X k : ℕ} (cut : X < 2^(k+1)) {A : Finset ℕ}
    (bad : ∀ n ∈ A, n ≤ X ∧ ∃ p b : ℕ, p.Prime ∧ p ≤ w ∧ 0 < b ∧ p^b = n) :
    A.card ≤ w*k := by
  have sub : A ⊆ smallPowers w k := by
    intro n hn
    obtain ⟨l,p,b,hp,hw,bp,rfl⟩ := bad n hn
    have u : b ≤ k := by
      by_contra! h
      exact cut.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) h).trans
        ((Nat.pow_le_pow_left hp.two_le b).trans l))
    exact mem_image.mpr ⟨(p,b),mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp.pos,hw⟩,hp⟩,mem_Icc.mpr ⟨bp,u⟩⟩,rfl⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_product]
  simpa using Nat.mul_le_mul_right (Icc 1 k).card (card_filter_le (s:=Icc 1 w) Nat.Prime)

theorem boundary_strip (J X : ℕ) (pos : 1 ≤ J) (s : Finset ℕ)
    (hi : ∀ n ∈ s, n ≤ X)
    (lo : ∀ n ∈ s, n ≤ X/J ∨
      (X:ℝ) ≤ (n:ℝ)*(1+1/(J:ℝ))^8) : s.card ≤ 256*(X/J)+257 := by
  have hp : 1 ≤ (J:ℝ) := by exact_mod_cast pos
  have u : 0 ≤ 1/(J:ℝ) := by positivity
  have v : 1/(J:ℝ) ≤ 1 := by rw [div_le_one (by positivity)];exact hp
  have expand : ∀ k : ℕ, (1+1/(J:ℝ))^k ≤ 1+((2:ℝ)^k-1)*(1/J) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ,pow_succ]
      apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
      have g : 0 ≤ ((2:ℝ)^k-1)*(1/(J:ℝ))*(1-1/J) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) u) (by linarith)
      linarith
  have sub : s ⊆ Icc 0 (X/J) ∪ Icc (X-255*(X/J+1)) X := by
    intro n hn
    rcases lo n hn with b|b
    · exact mem_union_left _ (mem_Icc.mpr ⟨by omega,b⟩)
    have le : (n:ℝ) ≤ X := by exact_mod_cast hi n hn
    have up : (X:ℝ) ≤ (n:ℝ)+255*((X:ℝ)/J) := by
      have h := b.trans (mul_le_mul_of_nonneg_left (expand 8) (Nat.cast_nonneg _))
      rw [div_eq_mul_one_div (X:ℝ) (J:ℝ)]
      linarith [mul_le_mul_of_nonneg_right le u]
    have bound : (X:ℝ)/J ≤ ((X/J:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ (by positivity),add_mul,one_mul]
      exact_mod_cast (Nat.lt_div_mul_add pos).le
    have zz : X ≤ n+255*(X/J+1) := by
      exact_mod_cast (show (X:ℝ) ≤ (n:ℝ)+255*(((X/J:ℕ):ℝ)+1) by linarith)
    exact mem_union_right _ (mem_Icc.mpr ⟨by omega,hi n hn⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [Nat.card_Icc,Nat.card_Icc]
  omega

theorem weighted_pruning {ι : Type} (k : ℕ) {x C ε : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ C) (he : 0 < ε)
    {J : ℕ} (hj : x^ε ≤ (J:ℝ)) (s : Finset ι) (hs : s.Nonempty)
    (a d : ι → ℤ) (hd : ∀ r ∈ s, d r ≠ 0)
    (hb : ∀ r ∈ s, ∀ i ∈ range J, ((a r+d r*(i:ℕ)).natAbs:ℝ) ≤ x^C)
    (A : Finset ℕ) (hA : A ⊆ range J) (hz : ∀ r ∈ s, ∀ i ∈ A, a r+d r*i ≠ 0)
    (f : ℕ → ℂ) (h : ∀ i ∈ A, ‖f i‖ ≤ (∏ r ∈ s, ((a r+d r*i).natAbs.divisors.card:ℝ))^k) :
    let K := 2*⌈C/ε⌉₊*(s.card*(k*2))
    ‖∑ i ∈ A, f i‖^2 ≤ A.card *
      ((2:ℝ)^(K+1)*J*(∑ r ∈ s, ((d r).natAbs.divisors.card:ℝ)^(K+1))*
        ((3+C)*(1+log x))^(2^K : ℕ)) := by
  dsimp only
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have b := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (forms_moment (k*2) hx hc he hj s hs a d hd hb A hA hz)
  exact sum_le_sum fun i hi => by rw [pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (h i hi) _

end
end Erdos287.Scheme17Prune
