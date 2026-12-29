import Erdos287.Scheme13RelativeBoxes
import Erdos287.Scheme13PairModel

namespace Erdos287.Scheme13Double
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve Transfer LocalModel Ordinary PrimeConditioned
open Scheme11Projection Scheme11Grouped Scheme12AuxModel Scheme12Centered Scheme12AuxRows
open Scheme12Relative Scheme12Projection Scheme13Frame Scheme13FarPresieve
open Scheme13System Scheme13BoxLaw Scheme13Normalizers Scheme13Truncation Scheme13RelativeBoxes
open scoped Classical
noncomputable section

variable {k P T J : ℕ} {N h W R : ℝ}

open private extend foldAll drop_bound from Erdos287.Scheme12DoubleBox

theorem fold_tensor {ι : Type*} [Fintype ι] (v : ℕ → ℝ) (u : ι → ℕ) :
    foldAll P N (tensor v) u = total P N v * tensor v u := by
  unfold foldAll total
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  unfold tensor
  rw [Fintype.prod_option]
  simp only [extend,Option.elim_none,Option.elim_some]
  ring

theorem diagonal_limit (v : ℕ → ℝ) (hv : ∀ r, 0 ≤ v r) (P T : ℕ) (N : ℝ) :
    diagonal (ι:=Fin k) (eraseTwo ⌊N⌋₊ P (pad T P (tensor v))) ⌊N⌋₊ P ≤
      (total P N (fun r => v r ^ 2))^k * (total P N v)^4 := by
  let y : (Sites (Fin k) → ℕ) → ℝ := pad T P (tensor v)
  have hp (u) : 0 ≤ y u ∧ y u ≤ tensor v u := by
    have h : 0 ≤ tensor v u := prod_nonneg fun _ _ => hv _
    unfold y pad
    split <;> simp [h]
  have h (u) := drop_bound (P:=P) (R:=N) (y:=y) (z:=tensor v)
    (fun u => (hp u).1) (fun u => (hp u).2) u
  have b (u) := drop_bound (P:=P) (R:=N) (y:=dropY ⌊N⌋₊ P y) (z:=foldAll P N (tensor v))
    (fun r => (h r).1) (fun r => (h r).2) u
  have z (u : Fin k → ℕ) : foldAll P N (foldAll P N (tensor v)) u =
      (total P N v)^2*tensor v u := by
    rw [show foldAll P N (tensor (ι:=Sites (Fin k)) v) =
        fun r => total P N v * tensor v r from funext (fold_tensor v)]
    change (∑ a ∈ sieveAtoms P N, total P N v * tensor v (extend a u) / (a.totient:ℝ)) = _
    simp_rw [mul_div_assoc]
    rw [← mul_sum,sq,mul_assoc]
    exact congrArg (total P N v * ·) (fold_tensor v u)
  let w := fun (r : Fin k → ℕ) => ∏ i, v (r i)^2/((r i).totient:ℝ)
  have eq : ∑ r ∈ atomBox (Fin k) P N, w r = (total P N (fun r => v r^2))^k := by
    unfold atomBox w
    rw [← prod_univ_sum (fun _ : Fin k => sieveAtoms P N)
      (fun _ r => v r^2 / (r.totient:ℝ)),prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [← eq,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show support (ι:=Fin k) ⌊N⌋₊ P ⊆ atomBox (Fin k) P N from fun _ h => (support_box.mp h).1)
    (fun _ _ _ => mul_nonneg
      (prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by positivity)))
  refine sum_le_sum fun u _ => ?_
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (b u).1 (b u).2 2)
    (prod_nonneg fun _ _ => by positivity)) ?_
  rw [z]
  unfold w tensor
  simp only [div_eq_mul_inv,prod_mul_distrib,prod_pow]
  exact le_of_eq (by ring)

theorem pair_limit (hw : J ≠ 0) (f : Frame (k+2) (preMod J (precut (k+2)+1)) N h W)
    {A : Sites (Fin k) → ℕ} (s : System A (preMod J (precut (k+2)+1)))
    (hr : 1 ≤ R) (hu : R ≤ N) :
    let P := preMod J (precut (k+2)+1)
    let T := bound N
    let y := tensor (ι:=Sites (Fin k)) (value N h W)
    mainForm (coefficients T P y) none (some none) P T R ≤
      (1+ε) * (second P N h W ^ k * first P N h W ^ 4 / sieveMass P R) := by
  intro P T y
  obtain ⟨r,law,inj⟩ := roots_exist s ⌊N⌋₊
  obtain ⟨hp,_,h0,cap⟩ := range_cut f.shape.kp
  have e : (Fintype.card (Fin k):ℝ)+2 = ((k+2:ℕ):ℝ) := by simp
  rw [← e] at h0 cap
  have b := relative_principal hw hp A r law inj (cut_le f.hn)
    (Nat.floor_mono hu) hr (f.decreases (ι:=Sites (Fin k))) h0
  refine b.trans (mul_le_mul ?_ ?_ ?_ (by unfold ε; norm_num))
  · exact add_le_add le_rfl (cap.trans (by unfold ε; norm_num))
  · exact div_le_div_of_nonneg_right
      (diagonal_limit _ f.val_nn P T N) (Scheme11SelbergAux.mass_pos P hr).le
  · exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
      (prod_nonneg fun _ _ => by positivity)) (Scheme11SelbergAux.mass_pos P hr).le

end
end Erdos287.Scheme13Double
