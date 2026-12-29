import Erdos287PrimeTheory.EbadiLocalCompletion
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

open MeasureTheory AddCircle
open private continuous_poly from Erdos287PrimeTheory.ShiftedPairVariance

def segment (y L : ℝ) := Ioc ⌊y⌋₊ ⌊y+L⌋₊

theorem segment_sub {a b L : ℝ} (hb : b ∈ Set.Icc (a-L) a) :
    segment a L ⊆ segment b (2*L) := by
  intro m hm
  obtain ⟨l,r⟩ := mem_Ioc.mp hm
  exact mem_Ioc.mpr ⟨(Nat.floor_mono hb.2).trans_lt l,
    r.trans (Nat.floor_mono (by linarith [hb.1]))⟩

private theorem maximizer (T : Finset ℕ) (w : ℕ → ℝ) :
    ∃ x, ∀ y, ‖weighted T w y‖ ≤ ‖weighted T w x‖ := by
  have c : Continuous (weighted T w) := continuous_poly ..
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  exact ⟨x, fun _ => h (Set.mem_univ _)⟩

def peak (T : Finset ℕ) (w : ℕ → ℝ) := ‖weighted T w (maximizer T w).choose‖

theorem peak_bound (T : Finset ℕ) (w : ℕ → ℝ) (z : Circle₁) :
    ‖weighted T w z‖ ≤ peak T w := (maximizer T w).choose_spec z

theorem peak_sub {a b L R : ℝ} (w : ℕ → ℝ) (hb : b ∈ Set.Icc (a-L) a)
    (r : kernelMass (segment a L) ≤ R) :
    peak (segment a L) w ^ 2 ≤ R^2 * peak (segment b (2*L)) w ^ 2 := by
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((completion_bound (segment_sub hb) w _
    (peak_bound _ _)).trans (mul_le_mul_of_nonneg_right r (norm_nonneg _))) 2

theorem overlap_two (J : Finset ℕ) (a : ℕ → ℝ) (L y : ℝ)
    (sep : ∀ i ∈ J, ∀ j ∈ J, i+2 ≤ j → a i+L < a j) :
    (J.filter (fun j => y ∈ Set.Icc (a j-L) (a j))).card ≤ 2 := by
  let F := J.filter (fun j => y ∈ Set.Icc (a j-L) (a j))
  change F.card ≤ 2
  by_cases p : F.Nonempty
  · let m := F.min' p
    have e : F ⊆ Icc m (m+1) := by
      intro j hj
      have u : m ≤ j := F.min'_le _ hj
      refine mem_Icc.mpr ⟨u,?_⟩
      have fm : m ∈ F := F.min'_mem p
      obtain ⟨mm,_,hi⟩ := mem_filter.mp fm
      obtain ⟨jj,lo,_⟩ := mem_filter.mp hj
      by_contra! z
      linarith [sep m mm j jj (by omega)]
    exact (card_le_card e).trans (by simp;omega)
  · simp [not_nonempty_iff_eq_empty.mp p]

/-- The moving endpoints have spacing 2H/b and L=3H/b for m=2q+h.
Thus the overlap is at most two, including endpoints. -/
theorem fixed_length (J : Finset ℕ) (a : ℕ → ℝ) {L Y R : ℝ} (w : ℕ → ℝ)
    (lp : 0 < L)
    (dom : ∀ j ∈ J, Set.Icc (a j-L) (a j) ⊆ Set.Icc 0 Y)
    (sep : ∀ i ∈ J, ∀ j ∈ J, i+2 ≤ j → a i+L < a j)
    (kg : ∀ j ∈ J, kernelMass (segment (a j) L) ≤ R)
    (hi : IntegrableOn (fun y => peak (segment y (2*L)) w^2) (Set.Icc 0 Y)) :
    L * ∑ j ∈ J, peak (segment (a j) L) w^2 ≤
      2*R^2 * ∫ y in Set.Icc 0 Y, peak (segment y (2*L)) w^2 := by
  let Z := Set.Icc 0 Y
  let B := fun j => Set.Icc (a j-L) (a j)
  let v := fun j => peak (segment (a j) L) w ^ 2
  let g := fun y => peak (segment y (2*L)) w ^ 2
  let f := fun j => (B j).indicator (fun _ => v j)
  have ib : ∀ j, MeasurableSet (B j) := fun _ => measurableSet_Icc
  have it : ∀ j ∈ J, IntegrableOn (f j) Z := fun j _ =>
    (integrableOn_const (by unfold Z;rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)).indicator (ib j)
  have eq : ∀ j ∈ J, L * v j = ∫ y in Z, f j y := by
    intro j hj
    unfold f
    rw [setIntegral_indicator (ib j), Set.inter_eq_right.mpr (dom j hj), setIntegral_const]
    simp only [volume_real_Icc,smul_eq_mul, sub_sub_cancel,max_eq_left lp.le]
  change L * ∑ j ∈ J, v j ≤ 2*R^2 * ∫ y in Z, g y
  rw [mul_sum,sum_congr rfl eq,←integral_finsetSum J it,←integral_const_mul]
  apply setIntegral_mono_on (integrable_finsetSum J it) (hi.const_mul _) measurableSet_Icc
  intro y _
  let F := J.filter (fun j => y ∈ B j)
  have c : (F.card:ℝ) ≤ 2 := by exact_mod_cast overlap_two J a L y sep
  calc
    _ = ∑ j ∈ F, v j := by
      rw [show F=J.filter (fun j => y ∈ B j) by rfl,sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : y ∈ B j <;> simp [f,h]
    _ ≤ ∑ _j ∈ F, R^2 * g y := by
      apply sum_le_sum
      intro j hj
      obtain ⟨b,z⟩ := mem_filter.mp hj
      exact peak_sub w z (kg j b)
    _ = (F.card:ℝ) * (R^2 * g y) := by simp
    _ ≤ 2*R^2*g y := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right c (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end
end Erdos287PrimeTheory.EbadiLocal

