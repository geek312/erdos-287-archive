import Erdos287.Scheme19CartesianRectangle
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

variable {X i j : ℕ} {v : Tuple}

def selected (X j i : ℕ) :=
  (live X i).filter fun v => core X (meshCut X j) (Scheme18Witness.key (meshCut X j) v)

def restrictedHB (X j i : ℕ) :=
  if i ∈ interior X j then ∑ v ∈ selected X j i, Scheme18Witness.weight X v else 0

theorem strict_partition (hi : i ∈ interior X j) :
    ∑ b ∈ strictInteriorBoxes X j, boxMass X j i b = restrictedHB X j i := by
  unfold boxMass
  simp_rw [sum_filter]
  rw [sum_comm,restrictedHB,if_pos hi,selected,sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have h : Scheme18Witness.key (meshCut X j) v ∈ boxes X j :=
    mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hv⟩
  simp [sum_ite_eq,strictInteriorBoxes,h]

theorem strict_cartesian_sum (jp : 1 ≤ meshCut X j) (A : ℕ → ℝ) :
    (∑ b ∈ strictInteriorBoxes X j,
      ∑ v ∈ cartesian X j b, A (∏ k, v k) * Scheme18Witness.weight X v) =
      ∑ i ∈ range X, A (i+1)*restrictedHB X j i := by
  calc
    _ = ∑ b ∈ strictInteriorBoxes X j,
      ∑ i ∈ interior X j, A (i+1) * boxMass X j i b :=
        sum_congr rfl fun _ hb => cartesian_mass jp hb A
    _ = ∑ i ∈ interior X j, A (i+1)*restrictedHB X j i := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [←mul_sum,strict_partition hi]
    _ = _ := sum_subset (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1)
      (fun i _ hn => by simp [restrictedHB,hn])

theorem profile_unit (ℓ : ℕ) (k : Fin 8) (p : 0 < i) (h : i ≤ X) :
    |profile X ℓ k i| ≤ if k = 4 then log X else 1 := by
  have one : |(1 : ArithmeticFunction ℝ) i| ≤ 1 := by
    rw [ArithmeticFunction.one_apply];split <;> norm_num
  have mu : |muX X i| ≤ 1 := by
    change |if (i:ℝ) ≤ (X:ℝ)^((1:ℝ)/4) then (ArithmeticFunction.moebius i:ℝ) else 0| ≤ 1
    split
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · norm_num
  by_cases eq : k = 4
  · subst k
    rw [profile,if_neg (by decide),if_pos (by decide),if_pos rfl,
      ArithmeticFunction.log_apply,abs_of_nonneg (log_nonneg (by exact_mod_cast p))]
    exact log_le_log (by positivity) (by exact_mod_cast h)
  rw [if_neg eq,profile]
  have ne : k.val ≠ 4 := fun e => eq (Fin.ext e)
  split
  · split <;> assumption
  · split
    · simp [p.ne']
    · exact one

theorem live_weight_bound (u : i < X) (hv : v ∈ live X i) :
    |Scheme18Witness.weight X v| ≤ 15*log X := by
  have bd (r : ℕ) : |term X r v| ≤ log X := by
    rw [term,abs_prod]
    calc
      _ ≤ ∏ k : Fin 8, if k = 4 then log X else 1 := by
        refine prod_le_prod (fun _ _ => abs_nonneg _) (fun k _ => profile_unit _ _ (factor_pos hv k) ?_)
        have d : v k ∣ i+1 := (fact_product (mem_filter.mp hv).1) ▸ dvd_prod_of_mem v (mem_univ k)
        exact (Nat.le_of_dvd (by omega) d).trans u
      _ = _ := by simp
  unfold Scheme18Witness.weight
  have h1 := abs_le.mp (bd 1)
  have h2 := abs_le.mp (bd 2)
  have h3 := abs_le.mp (bd 3)
  have h4 := abs_le.mp (bd 4)
  exact abs_le.mpr (by constructor <;> linarith)

theorem restricted_bound (j : ℕ) (u : i < X) :
    |restrictedHB X j i| ≤ 15*((i+1).divisors.card:ℝ)^8*log X := by
  have ll := log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast (show 1 ≤ X by omega))
  unfold restrictedHB
  split
  · have c : (selected X j i).card ≤ (i+1).divisors.card ^ 8 := by
      let A := Fintype.piFinset (fun _ : Fin 8 => (i+1).divisors)
      have h : selected X j i ⊆ A := by
        intro v hv
        have e := fact_product (mem_filter.mp (mem_filter.mp hv).1).1
        exact Fintype.mem_piFinset.mpr (fun k => Nat.mem_divisors.mpr
          ⟨e ▸ dvd_prod_of_mem v (mem_univ k),by omega⟩)
      simpa [A,Fintype.card_piFinset] using card_le_card h
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun v hv => live_weight_bound u (mem_filter.mp hv).1)).trans
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show ((selected X j i).card:ℝ) ≤ ((i+1).divisors.card:ℝ)^8
      by exact_mod_cast c) (show 0 ≤ 15*log X by positivity)).trans_eq (by ring)
  · rw [abs_zero];positivity

end
end Erdos287.Scheme19Rect
