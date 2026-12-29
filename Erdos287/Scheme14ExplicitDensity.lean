import Erdos287.Scheme13ClosedGRHFar
import Erdos287.Scheme13ExpThird

/-! Finite packing with an additive loss exactly equal to the onset. -/
namespace Erdos287.Scheme14
open Finset Real Scheme11Isolation Scheme9Isolation Scheme12ExplicitFar
open Scheme13ClosedGRHFar Scheme12FarAssembly
open private extend_block from Erdos287.Scheme11UnconditionalIsolation
noncomputable section
set_option maxHeartbeats 1200000


theorem onset_mono {a b : ℕ} (h : a ≤ b) : 2^(tower a) ≤ 2^(tower b) :=
  Nat.pow_le_pow_right (by decide) (tower_mono h)

theorem onset_large {a : ℕ} (h : 6 ≤ a) : 1000000 ≤ 2^(tower a) :=
  (show 1000000 ≤ (2:ℕ)^20 by decide).trans (Nat.pow_le_pow_right (by decide)
    ((show 20 ≤ (10:ℕ)^10 by decide).trans (onset_general h)))

theorem finite_count {a b c : ℝ} {Z : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hc : c ≤ 1) (hz : 1000000 ≤ Z)
    (hd : 1/1000000 ≤ b-a-c*(1-a))
    (sep : ∀ X : ℕ, Z ≤ X → ∀ Y : ℕ, (1/b)*X ≤ Y → (Y:ℝ) ≤ (1/a)*X →
      ¬ (ExceptionalMax X ∧ ExceptionalMax Y)) :
    ∀ X : ℕ, c*X - Z ≤ ((excluded X).card : ℝ) := by
  have bp := ha.trans hab
  intro X
  rw [sub_le_iff_le_add]
  induction X using Nat.strong_induction_on with
  | h X ih =>
    have xp : (0:ℝ) ≤ X := by positivity
    by_cases tiny : X ≤ Z
    · have u : (X:ℝ) ≤ Z := by exact_mod_cast tiny
      linarith [mul_le_mul_of_nonneg_right hc xp, Nat.cast_nonneg (α:=ℝ) (excluded X).card]
    have pos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have round : 1 ≤ (b-a-c*(1-a))*X := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hd xp)
      have : (1000000:ℝ) ≤ X := by exact_mod_cast (show 1000000 ≤ X by omega)
      linarith
    by_cases bad : ExceptionalMax X
    · let L := ⌊a*X⌋₊
      let U := ⌊b*X⌋₊
      have ll : (L:ℝ) ≤ a*X := Nat.floor_le (by positivity)
      have uu : (U:ℝ) ≤ b*X := Nat.floor_le (by positivity)
      have lX : L < X := by exact_mod_cast ll.trans_lt (by nlinarith : a*X < X)
      have uX : U ≤ X := by exact_mod_cast uu.trans (by nlinarith : b*X ≤ X)
      have block : ∀ m : ℕ, max L Z < m → m ≤ U → ¬ ExceptionalMax m := by
        intro m ml mu em
        obtain ⟨ml,hm⟩ := max_lt_iff.mp ml
        have left : a*X < (m:ℝ) := Nat.lt_of_floor_lt ml
        have right : (m:ℝ) ≤ b*X := (by exact_mod_cast mu : (m:ℝ) ≤ U).trans uu
        apply sep m hm.le X _ _ ⟨em,bad⟩
        · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ bp]
          linarith
        · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ ha]
          linarith
      have len := extend_block (max_le lX.le (le_of_not_ge tiny)) uX block
      have ur : b*X < (U:ℝ)+1 := Nat.lt_floor_add_one _
      rcases le_total Z L with h|h
      · rw [max_eq_left h] at len
        linarith only [round,len,ur,ih L lX,mul_le_mul_of_nonneg_left ll (sub_nonneg.mpr hc)]
      · rw [max_eq_right h] at len
        linarith only [round,len,ur,Nat.cast_nonneg (α:=ℝ) (excluded Z).card,
          mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg ha.le xp)]
    · have x : 0 < X := by omega
      have lX : X-1 < X := by omega
      have step := extend_block lX.le (le_refl X) (by
        intro m lo hi
        have eq : m = X := by omega
        exact eq.symm ▸ bad)
      have ind := ih (X-1) lX
      rw [Nat.cast_sub x, Nat.cast_one] at step ind
      linarith


theorem pad_far {X Y N₀ S : ℕ}
    (input : ∀ d, selected d → ∃ (m : ℕ) (F : Layout d m), start F N₀ ≤ S ∧ Supply F N₀)
    (big : S ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 104*X)
    (ex : ExceptionalMax X) (ey : ExceptionalMax Y) : False := by
  by_cases h : Y ≤ 100*X
  · exact isolate input big lo h ex ey
  obtain ⟨m,F,hs,hw⟩ := input 77 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  exact exclude_layout F hw (hs.trans big) lo (by decide) (by omega) (by omega) ex ey

theorem explicit_pad {X Y : ℕ}
    (input : ∀ d, selected d → ∃ (m : ℕ) (F : Layout d m),
      F.D ≤ F.U ∧ 4 ≤ F.U ∧ F.U ≤ tower 5262 ∧ Supply F (tower 40000))
    (big : 2^(tower 5263) ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 104*X)
    (ex : ExceptionalMax X) (ey : ExceptionalMax Y) : False := by
  refine pad_far (N₀:=tower 40000) ?_ big lo hi ex ey
  intro d sel
  obtain ⟨m,F,hD,hu,hw,s⟩ := input d sel
  exact ⟨m,F,height (start_le F hD hu hw),s⟩

theorem far_pad
    {X Y : ℕ} (input : ∀ d, selected d → ∃ (m : ℕ) (F : Layout d m),
      F.D ≤ F.U ∧ 4 ≤ F.U ∧ F.U ≤ tower 5262 ∧
      ∀ N ≥ tower 40000, WindowBounds F N)
    (big : 2^(tower 5263) ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 104*X)
    (ex : ExceptionalMax X) (ey : ExceptionalMax Y) : False := by
  refine explicit_pad ?_ big lo hi ex ey
  intro d hd
  obtain ⟨m,F,hD,hu,hw,h⟩ := input d hd
  exact ⟨m,F,hD,hu,hw,supply F h⟩

theorem far_104
    (grh : Scheme9Isolation.GRHPrimeDiscrepancyBound 1 (10^10))
    {X Y : ℕ} (hX : 2^(Scheme12ExplicitFar.tower 5263) ≤ X)
    (hlo : 2*X ≤ Y) (hhi : Y ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  rintro ⟨ex,ey⟩
  refine far_pad ?_ hX hlo hhi ex ey
  intro d sel
  obtain ⟨F,hF,b⟩ := scales grh le_rfl constant_one onset_ten d sel
  exact ⟨_,F,hF.small,hF.lower,hF.limit,b⟩

theorem explicit_grh_density_49_99 (grh : GRHPrimeDiscrepancyBound 1 (10^10)) (X : ℕ) :
    (49/99:ℝ)*X - ((2^(tower 5263) : ℕ) : ℝ) ≤ ((excluded X).card:ℝ) := by
  refine finite_count (a:=1/104) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (onset_large (by decide)) (by norm_num) ?_ X
  intro x hx y l u
  norm_num at l u
  exact far_104 grh hx (by exact_mod_cast l) (by exact_mod_cast u)

end
end Erdos287.Scheme14
