import Erdos287.Scheme15BandThreshold

/-! An exact smooth grid with arbitrary deletions, uniform in their locations.
The number of labels k is fixed before the onset in W. -/
namespace Erdos287.Scheme16Multi
open Real Finset Filter Scheme14 Scheme14Digit Scheme14Completion Scheme15Completion Scheme15Band
noncomputable section
set_option maxHeartbeats 1600000

def FreeFill (k p : ℕ) (V : ℝ) : Prop :=
  ∀ F : Finset ℕ, F.card ≤ k → ∀ x : ZMod p, ∃ S : Finset ℕ, (∀ j ∈ S, V<2*(j:ℝ) ∧ (j:ℝ)<V) ∧
    ∑ j∈S,(j:ZMod p)⁻¹=x ∧ Disjoint S F

def Stable (k : ℕ) (H : ℝ → ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ V : ℝ, H p ≤ V → V<p → FreeFill k p V

def FreeGrid (k W D : ℕ) (a : ℝ) : Prop :=
  ∀ F : Finset ℕ, F.card ≤ k → ∀ ξ : ℚ, ξ.den ∣ D → a ≤ (ξ:ℝ) → (ξ:ℝ) ≤ 8*κ W →
    ∃ S : Finset ℕ, (∀ n ∈ S, W<2*n ∧ n<W ∧ n ∣ D) ∧ mass S = ξ ∧ Disjoint S F

variable {M C k : ℕ} {F : Finset ℕ}

def HalfRates (M C : ℕ) : Prop :=
  4*π ≤ (M:ℝ)^((1:ℝ)/3) ∧
  ∀ (P : Finset ℕ) (ξ : ℚ), 1/(C:ℝ) ≤ (mass P:ℝ) → mass P < 1 →
    κ M ≤ (ξ:ℝ) → (ξ:ℝ) ≤ 8*κ M →
    0 ≤ ξ ∧ ξ < 1 ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ρ*(4*π)^3 ≤ 1 ∧
      (ξ:ℝ) = ρ * ∑ n ∈ P, (1:ℝ)/n ∧
      log (Nat.lcmUpto (cut M)) < 8*ρ*(1-ρ)*((1/2)*(M:ℝ)^((11:ℝ)/60))

theorem half_rates (cp : 0 < C) : ∀ᶠ M : ℕ in atTop, HalfRates M C := by
  have lim : Tendsto (fun M => 8*κ M*C) atTop (nhds 0) := by
    simpa using (κ_zero.const_mul (8:ℝ)).mul_const (C:ℝ)
  have on := mode_onset (c:=1/2) (c₁:=1) (C:=1) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [base,tendsto_natCast_atTop_atTop.eventually on,
    lim.eventually_le_const (show (0:ℝ)<1/2 by norm_num),
    lim.eventually_le_const (show (0:ℝ)<1/(4*π)^3 by positivity)] with M b v small rare
  obtain ⟨_,large,hp,_,_,tail⟩ := v (cut M) (1/log M) (Nat.floor_le (by positivity)) le_rfl le_rfl
  refine ⟨large,?_⟩
  intro P ξ pl ph xl xh
  have pos := b.2.1.trans_le xl
  have top : (ξ:ℝ) < 1 := by linarith [b.2.2.1]
  have pm := lt_of_lt_of_le (by positivity : 0 < 1/(C:ℝ)) pl
  have pm' : (mass P:ℝ) < 1 := by exact_mod_cast ph
  let ρ := (ξ:ℝ)/(mass P:ℝ)
  have r : 0 < ρ := div_pos pos pm
  have u : ρ ≤ 8*κ M*C := by
    refine (div_le_div₀ (pos.le.trans xh) xh (by positivity) pl).trans ?_
    rw [one_div,div_inv_eq_mul]
  have w : ρ ≤ 1/2 := u.trans small
  have g : 1/log M ≤ ρ := by
    refine b.2.2.2.1.trans (xl.trans ?_)
    exact (le_div_iff₀ pm).mpr (mul_le_of_le_one_right pos.le pm'.le)
  refine ⟨by exact_mod_cast pos.le, by exact_mod_cast top,ρ,r.le,by linarith,
    (le_div_iff₀ (by positivity)).mp (u.trans rare),?_,?_⟩
  · rw [← cast_mass]
    exact (div_mul_cancel₀ _ pm.ne').symm
  · refine tail.trans_le (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith only [mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ 1-ρ-1/log M by linarith)]


theorem retained_mass (b : Base M) (cp : 0 < C) (size : M ≤ C*(pool M ∅).card)
    (large : 2*C*k ≤ M) (small : F.card ≤ k) :
    1/((2*C:ℕ):ℝ) ≤ (mass (pool M ∅ \ F):ℝ) ∧ mass (pool M ∅ \ F) < 1 := by
  have t : (pool M ∅).card ≤ (pool M ∅ \ F).card + k := by
    have sub : pool M ∅ ⊆ (pool M ∅ \ F) ∪ F := by
      intro n hn
      by_cases h : n ∈ F
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hn,h⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left small _))
  have lower : M ≤ (2*C)*(pool M ∅ \ F).card := by
    linarith only [large,size,Nat.mul_le_mul_left C t]
  have m := b.1
  have mp : 0 < M := by omega
  constructor
  · rw [cast_mass]
    calc
      _ ≤ ∑ _n ∈ pool M ∅ \ F, (1:ℝ)/M := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀
          (by positivity) (by positivity),one_mul,mul_comm]
        exact_mod_cast lower
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        have l := ((pool_spec M ∅ n).mp (mem_sdiff.mp hn).1).1.2.2.2.2
        have : 0<n := by omega
        exact one_div_le_one_div_of_le (by positivity)
          (Nat.cast_le.mpr l.2.le)
  exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros;positivity))
    (pool_mass b cp size).2

theorem energy_loss (S : Finset ℕ) (h : ℤ) (small : F.card ≤ k) :
    ∑ n ∈ S, |(h:ℝ)/n - round ((h:ℝ)/n)|^2 ≤
      ∑ n ∈ S \ F, |(h:ℝ)/n - round ((h:ℝ)/n)|^2 + (k:ℝ) := by
  let f (n : ℕ) := |(h:ℝ)/n - round ((h:ℝ)/n)|^2
  have t : ∑ n ∈ S ∩ F, f n ≤ (k:ℝ) := calc
    _ ≤ ∑ _n ∈ S ∩ F, (1:ℝ) := by
      apply sum_le_sum
      intro n _
      exact pow_le_one₀ (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))
    _ = ((S ∩ F).card:ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr ((card_le_card inter_subset_right).trans small)
  have e : S \ (S ∩ F) = S \ F := by ext; simp
  have q := sum_sdiff (f := f) (show S ∩ F ⊆ S from inter_subset_left)
  rw [e] at q
  exact q.symm.le.trans (add_le_add_right t _)

end
end Erdos287.Scheme16Multi
