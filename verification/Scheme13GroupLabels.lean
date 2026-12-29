import verification.Scheme13MangoldtRows
import verification.Scheme13Slack

/-! The auxiliary label and the main coefficient have independent signed
weights. An endpoint estimate for this bilinear sum is sufficient. -/
namespace Erdos287.Scheme13GroupLabels
open Finset Real Erdos287GapTheory.AffineSieve LocalModel Scheme10Far Scheme11Grouped
open Scheme12AuxRows Scheme13Packets Scheme13SignedRows Scheme13MangoldtRows
open Scheme13VectorWeight Scheme13Mertens Scheme13SignedLimit Scheme13Decompose
open Scheme13Slack
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ}
  {P T L U t N X J K : ℕ} {d e : ι → ℕ} {i j : ι} {R : RosserCut}
  {l : (ι → ℕ) → ℝ} {b β δ α H : ℝ}

def total (A : ι → ℕ) (i j : ι) (P X : ℕ) (V : Finset (ι → ℕ))
    (g : (ι → ℕ) → ℝ) (D : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ v ∈ V, g v * ∑ t ∈ Icc 1 ⌊D⌋₊, f t * change A v i j P t X

def bill (A : ι → ℕ) (i j : ι) (P T : ℕ) (l : (ι → ℕ) → ℝ)
    (R : RosserCut) (K X : ℕ) :=
  total A i j P X (labels T P i j) (gamma T P i j l) R.D (aggregate R K)

theorem regrouped (A : ι → ℕ) (i j : ι) (P T : ℕ) (l : (ι → ℕ) → ℝ)
    (R : RosserCut) (K X : ℕ) :
    pairRows l i j P T R K (fun d e t => if compatible (lcms d e) then
      change A (lcms d e) i j P t X else 0) = bill A i j P T l R K X := by
  rw [bill,total,← regroup,pairRows,rows]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  by_cases h : compatible (lcms d e)
  · simp only [if_pos h,Finset.mul_sum,mul_assoc]
  · simp [h]

theorem exact_sum (s : System A P) (ne : i ≠ j) (hu : L ≤ U)
    (l : (ι → ℕ) → ℝ) (T : ℕ) (R : RosserCut) (K : ℕ) :
    weighted A l i j P T L U R K =
      factor (A i) P L U * formSum l i j P T R K +
      (bill A i j P T l R K (A i*U+1) - bill A i j P T l R K (A i*L)) := by
  rw [← regrouped,← regrouped,weighted,formSum]
  unfold pairRows rows
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => sum_congr rfl fun t ht => ?_
  rw [row_identity s ne hd he (mem_Icc.mp ht).1 hu]
  split <;> ring

theorem contraction_support (R : RosserCut) (K : ℕ) (h : aggregate R K t ≠ 0) :
    Squarefree t ∧ (t:ℝ) < R.D := by
  have v : raw R t ≠ 0 := by
    intro bad
    apply h
    rw [recover,Scheme12ContractedRosser.coeff_retain,
      show Chen.LinearSieve.rosserCoefficient R.P R.z true R.D t = 0 from bad,zero_mul]
  exact ⟨Scheme12ContractedRosser.supported_squarefree R v,(Scheme13Packets.support v).2⟩

end
end Erdos287.Scheme13GroupLabels
