import Erdos287.Scheme18PoissonUniform

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory Scheme17Prune
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000

variable {ι : Type} {J D T k : ℕ}



def costCap (F : Fibre) (L W : ℝ) (k : ℕ) := iePrice F ⌊L^(1/3:ℝ)⌋₊ +
      exp (L^(7/12:ℝ)) * (2*decayCost F.f (k+1) / W^k)

def Controlled (F : Fibre) (L W : ℝ) : Prop := Valid F ∧
    (∀ p ∈ F.primes, (p:ℝ) ≤ exp (L^(1/4:ℝ))) ∧
    (∀ t ∈ retained F.primes ⌊L^(1/3:ℝ)⌋₊,
      W * F.modulus * exp (L^(7/12:ℝ)) ≤ F.scale * F.cap t)

/-- Some decompositions carry an additional divisor label. Equal positions
i in distinct divisibility fibres must still be counted separately. -/
theorem labelled_tail (a d : ℤ) (pos : 0 < D) (lt : D ≤ T)
    (cop : ∀ t ∈ Ico D T, (t+1).Coprime d.natAbs)
    (V : ℕ → ℕ → ℂ) (U : ℝ) (un : 0 ≤ U)
    (ub : ∀ t ∈ Ico D T, ∀ i ∈ hits J ((t+1)^2) a d, ‖V t i‖ ≤ U) :
    ‖∑ t ∈ Ico D T, ∑ i ∈ hits J ((t+1)^2) a d, V t i‖ ≤ ((J:ℝ)/D + T)*U := by
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (square_divisor_tail a d pos lt cop) un)
  rw [sum_mul]
  apply sum_le_sum
  intro t ht
  apply (norm_sum_le _ _).trans
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum (ub t ht)

/-- A uniform aggregate bound with both position and divisor-indexed
exceptional contributions. All witness sets are summed before taking the
second moment in the position bound. -/
theorem typeI_uniform [DecidableEq ι] (a d : ℤ) (pos : 0 < D) (lt : D ≤ T)
    (R B : ℕ → Finset ι) (sub : ∀ i ∈ range J, B i ⊆ R i)
    (w : ℕ → ι → ℂ) (F : ℕ → ι → Fibre)
    (forced : ∀ i ∈ range J, ∀ b ∈ B i, ∃ l r s : ℕ, D < l ∧ l ≤ T ∧ l.Coprime d.natAbs ∧
        l ∣ r ∧ l ∣ s ∧ r*s ∣ (a+d*i).natAbs)
    {L W : ℝ} (hl : 1 ≤ L) (hw : 0 < W)
    (h : ∀ i ∈ range J, ∀ b ∈ R i \ B i, Controlled (F i b) L W)
    (cop : ∀ t ∈ Ico D T, (t+1).Coprime d.natAbs)
    (V : ℕ → ℕ → ℂ) (U : ℝ) (un : 0 ≤ U)
    (ub : ∀ t ∈ Ico D T, ∀ i ∈ hits J ((t+1)^2) a d, ‖V t i‖ ≤ U) (hk : 1 ≤ k) :
    let G i := R i \ B i
    let u := ⌊L^(1/3:ℝ)⌋₊
    ‖weighted J R w F raw + (∑ t ∈ Ico D T, ∑ i ∈ hits J ((t+1)^2) a d, V t i)
      - weighted J G w F (fun f => spectral f u)‖ ≤
      (∑ i ∈ range J, ∑ b ∈ G i, ‖w i b‖ * costCap (F i b) L W k) +
      √(((J:ℝ)/D + T) * ∑ i ∈ range J, ‖∑ b ∈ B i, w i b * raw (F i b)‖^2) +
      ((J:ℝ)/D + T)*U := by
  intro G u
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans
    (add_le_add ?_ (labelled_tail a d pos lt cop V U un ub))
  refine (typeI_disintegration a d pos lt R B sub w F forced
    (fun i hi b hb => (h i hi b hb).1) u hk).trans (add_le_add ?_ le_rfl)
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro b hb
  obtain ⟨⟨_,_,_,hq,pr,_⟩,cut,cap⟩ := h i hi b hb
  exact mul_le_mul_of_nonneg_left (price_subpower (F i b) hl hw cut hq pr cap k) (norm_nonneg _)

end
end Erdos287.Scheme18Poisson

