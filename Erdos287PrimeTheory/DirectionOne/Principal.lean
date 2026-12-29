import Erdos287PrimeTheory.DirectionOne.RowCharacters

open Finset Filter Real OAI.LargePrimeGaps
open scoped Classical Topology
namespace Erdos287PrimeTheory.Chen
noncomputable section

theorem masked_norm_le_errors {N m d : ℕ} (χ : DirichletCharacter ℂ d) (hn : χ ≠ 1) :
    ‖maskedSwitchedSum N m χ‖ ≤ ∑ a ∈ switchRows N, rowCharacterError N m χ a := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  unfold rowCharacterError
  rw [if_neg hn,sub_zero]
  split_ifs
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  · simp

private theorem mod_one_value (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n:ZMod 1) = 1 := by
  rw [Subsingleton.elim (n:ZMod 1) 1,map_one]

private theorem principal_row_error (N q : ℕ) (a : ℕ × ℕ) :
    |(((rowPrimes N a).filter (fun v => v.Coprime q)).card : ℝ) - 2*clippedLiRow N a| =
      rowCharacterError N q (1 : DirichletCharacter ℂ 1) a := by
  unfold rowCharacterError
  simp only [mod_one_value,if_true,← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

private theorem row_coprime {N : ℕ} {a : ℕ × ℕ} (ha : a ∈ switchRows N) (j : ℕ) :
    (a.1*a.2).Coprime (4*j) ↔ (a.1*a.2).Coprime j := by
  obtain ⟨r,s⟩ := a
  obtain ⟨_,_,_,hr,_,hs,_⟩ := mem_switchRows.mp ha
  have hodd : Odd (r*s) := hr.mul hs
  have h4 : (r*s).Coprime 4 := (Nat.coprime_two_right.mpr hodd).pow_right 2
  exact Nat.coprime_mul_iff_right.trans (and_iff_right h4)

theorem principal_deviation {N j : ℕ} (hj : Odd j) :
    |principalMass N (4*j)/(4*j).totient - coprimeRowModel (switchRows N) (clippedLiRow N) j| ≤
      (∑ a ∈ switchRows N, rowCharacterError N (4*j) (1 : DirichletCharacter ℂ 1) a)/(4*j).totient := by
  have h4 : (4:ℕ).Coprime j := (Nat.coprime_two_left.mpr hj).pow_left 2
  have phi : (((4*j).totient:ℕ):ℝ) = 2*(j.totient:ℝ) := by
    rw [Nat.totient_mul h4,show (4:ℕ).totient=2 by decide]; push_cast; rfl
  have shift : coprimeRowModel (switchRows N) (clippedLiRow N) j =
      (∑ a ∈ switchRows N, if (a.1*a.2).Coprime j then 2*clippedLiRow N a else 0)/(4*j).totient := by
    unfold coprimeRowModel
    rw [phi]
    have double : (∑ a ∈ switchRows N, if (a.1*a.2).Coprime j then 2*clippedLiRow N a else 0) =
        2*∑ a ∈ switchRows N, if (a.1*a.2).Coprime j then clippedLiRow N a else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro _ _; split_ifs <;> ring
    rw [double]; ring
  rw [shift,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ ((4*j).totient:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold principalMass
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro a ha
  simp only [row_coprime ha]
  split_ifs
  · exact (principal_row_error N (4*j) a).le
  · simp [rowCharacterError]

/-- Multiplicity of the primitive characters contributes at most φ(d). -/
theorem small_character_mass {N m d : ℕ} (hd : 0<d) {E : ℝ} (hE : 0≤E)
    (H : ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
      ∑ a ∈ switchRows N, rowCharacterError N m χ a ≤ E) : maskedPrimitiveMass N m d/(d.totient:ℝ) ≤ E := by

  have card : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    letI : NeZero d := ⟨hd.ne'⟩
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1)
  have size : (S.card:ℝ) ≤ d.totient := by
    exact_mod_cast (card_filter_le (univ : Finset (DirichletCharacter ℂ d)) _).trans_eq (by simp [card])
  apply (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hd)).mpr
  have expand : maskedPrimitiveMass N m d = ∑ χ ∈ S, ‖maskedSwitchedSum N m χ‖ := by
    unfold maskedPrimitiveMass
    apply sum_congr _ (fun _ _ => rfl)
    ext χ; simp [S]
  rw [expand]
  calc
    _ ≤ ∑ _χ ∈ S, E := sum_le_sum (fun χ h => (masked_norm_le_errors χ (mem_filter.mp h).2.2).trans
      (H χ (mem_filter.mp h).2.1 (mem_filter.mp h).2.2))
    _ = E*(S.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left size hE

end
end Erdos287PrimeTheory.Chen
