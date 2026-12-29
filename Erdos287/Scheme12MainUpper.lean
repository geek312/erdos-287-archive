import Erdos287.Scheme12AuxTail
import Erdos287.Scheme12DoubleBox
import Erdos287.Scheme12PairCost

/-! An actual pair principal-form inequality. The scale X is shared
by the ordinary and auxiliary labels. It need not equal either cutoff. -/
namespace Erdos287.Scheme12MainUpper
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned Ordinary
open Scheme12AuxModel Scheme12Centered Scheme11Projection Scheme12AuxTail
open Scheme12DoubleBox Scheme12AuxRows Maynard.Cube Transfer
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P X T : ℕ} {R B : ℝ}

private theorem drop_compare {u v : (Option ι → ℕ) → ℝ}
    (h : ∀ z, 0 ≤ u z ∧ u z ≤ v z) (a : ι → ℕ) :
    0 ≤ dropY X P u a ∧ dropY X P u a ≤ dropY X P v a := by
  exact ⟨sum_nonneg fun z _ => div_nonneg (h z).1 (Nat.cast_nonneg _),
    sum_le_sum fun z _ => div_le_div_of_nonneg_right (h z).2 (Nat.cast_nonneg _)⟩

theorem padded_diagonal (y : (Sites ι → ℕ) → ℝ) (h : ∀ z, 0 ≤ y z) :
    diagonal (eraseTwo X P (pad T P y)) X P ≤ diagonal (eraseTwo X P y) X P := by
  have u (a : Sites ι → ℕ) : 0 ≤ pad T P y a ∧ pad T P y a ≤ y a := by
    unfold pad
    split <;> simp [h]
  unfold diagonal
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
  have v := drop_compare (X:=X) (P:=P) (drop_compare (X:=X) (P:=P) u) z
  exact pow_le_pow_left₀ v.1 v.2 _

set_option maxHeartbeats 1200000 in
theorem principal_upper {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    (A : Sites ι → ℕ) (r : Roots (Sites ι) X (preMod W (d+1)))
    (law : RootLaw A r) (inj : ∀ p,Function.Injective (r p))
    (ht : T ≤ X) (hr : ⌊R⌋₊ ≤ X) (hR : 1 ≤ R)
    {y : (Sites ι → ℕ) → ℝ} (hb : 0 ≤ B) (hy : ∀ z, 0 ≤ y z ∧ y z ≤ B)
    (cap : 12*((Fintype.card ι:ℝ)+2)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 12*((Fintype.card ι:ℝ)+2)^2
    let G := sieveMass P X
    mainForm (coefficients T P y) none (some none) P T R ≤
      diagonal (eraseTwo X P y) X P / sieveMass P R +
      2*c/d * (diagonal (fun _ : ι → ℕ => B*G*G) X P / sieveMass P R) := by
  intro P c G
  have hg : 0 ≤ G := sum_nonneg fun _ _ => by positivity
  have m : ∀ z ∈ support X P, |pad T P y z| ≤ B := by
    intro z _
    unfold pad
    split
    · rw [abs_of_nonneg (hy z).1]; exact (hy z).2
    · simpa using hb
  have bound : ∀ u∈support (ι:=ι) X P,|eraseTwo X P (pad T P y) u| ≤ B*G*G := by
    intro u _
    exact folded_bound none (mul_nonneg hb hg)
      (fun v _ => folded_bound none hb m (fun o => o.elim 1 v)) _
  rw [centered_main A r law inj ht hr y]
  refine (kernel_upper hW hd r inj hr bound cap).trans (add_le_add ?_ le_rfl)
  exact div_le_div_of_nonneg_right (padded_diagonal y (fun z => (hy z).1))
    (Scheme11SelbergAux.mass_pos P hR).le

end
end Erdos287.Scheme12MainUpper

