import Erdos287.Scheme19CartesianWeights
import Erdos287.Scheme19BoundaryMoment
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X j : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}

variable {i : ℕ}

theorem restricted_off_edge (jp : 1 ≤ meshCut X j)
    (u : i < X) (outside : i ∉ stripSites X j) : restrictedHB X j i = hb X (i+1) := by
  by_cases on : i ∈ interior X j
  · have e : selected X j i = live X i := by
      refine filter_true_of_mem ?_
      intro v hv
      by_contra h
      exact outside (mem_filter.mpr ⟨mem_range.mpr u,Or.inr (on_boundary jp hv rfl h)⟩)
    rw [restrictedHB,if_pos on,e,hb_tuple_sum,live,sum_filter]
    exact sum_congr rfl fun v _ => by by_cases h : Scheme18Witness.weight X v = 0 <;> simp [h]
  · have h : hb X (i+1) = 0 := by
      by_contra n
      have keep := mt (edge_contains_cut jp (i:=i)) outside
      exact on (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr u,keep⟩,hb_rough u keep n⟩)
    rw [restrictedHB,if_neg on,h]

theorem site_divisors (fix : 2 ≤ B none*P) (i : ℕ) :
    1 ≤ ((productAt B i).divisors.card:ℝ) ∧
    ((i+1).divisors.card:ℝ) ≤ (productAt B i).divisors.card := by
  have nz := (product_pos fix i).ne'
  have dv : i+1 ∣ productAt B i :=
    (show i+1 ∣ B none*i+B none by rw [←Nat.mul_succ];exact dvd_mul_left _ _).trans
      (dvd_prod_of_mem (fun r => B r*i+B none) (mem_univ none))
  exact ⟨by exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr nz⟩,
    Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd nz dv))⟩

theorem restricted_change (fix : 2 ≤ B none*P) (j : ℕ) (u : i < X) :
    |restrictedHB X j i - hb X (i+1)| ≤ 16*((productAt B i).divisors.card:ℝ)^8 * log X := by
  have lg := log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast (show 1 ≤ X by omega))
  have h : |hb X (i+1)| ≤ log X := by
    rw [hb_eq u,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log (by positivity) (Nat.cast_le.mpr u))
  obtain ⟨one,d⟩ := site_divisors fix i
  have b := (restricted_bound j u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d 8) (by norm_num)) lg)
  apply (abs_sub _ _).trans
  have z := mul_le_mul_of_nonneg_right (one_le_pow₀ one (n:=8)) lg
  linarith

theorem restricted_replacement (sys : System B P) (fix : 2 ≤ B none * P)
    (mx : ∀ x, B x ≤ B none * P) (a : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop, 1 ≤ meshCut X j ∧
      ∀ A : ℕ → ℝ, (∀ i < X, |A (i+1)| ≤ ((productAt B i).divisors.card:ℝ)^4) →
      |(∑ b ∈ strictInteriorBoxes X j, ∑ v ∈ cartesian X j b,
         A (∏ k, v k) * Scheme18Witness.weight X v) -
        ∑ i ∈ range X, A (i+1) * hb X (i+1)| ≤ X/(log X)^a := by
  filter_upwards [edge_log_saving sys fix mx a] with j h
  filter_upwards [h] with X hh
  refine ⟨hh.1,?_⟩
  intro A bd
  rw [strict_cartesian_sum hh.1,←sum_sub_distrib]
  simp_rw [←mul_sub]
  apply hh.2
  · intro i hi out
    rw [restricted_off_edge hh.1 hi out,sub_self,mul_zero]
  intro i hi
  rw [abs_mul]
  exact (mul_le_mul (bd i hi) (restricted_change fix j hi) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

end
end Erdos287.Scheme19Rect
