import Erdos287.Scheme18PoissonFibre

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory Scheme17Prune
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000

variable {ι : Type} {J D T k : ℕ}


def weighted (J : ℕ) (R : ℕ → Finset ι) (w : ℕ → ι → ℂ) (F : ℕ → ι → Fibre)
    (g : Fibre → ℂ) :=
  ∑ i ∈ range J, ∑ b ∈ R i, w i b * g (F i b)

def weightedPrice (J : ℕ) (R : ℕ → Finset ι) (w : ℕ → ι → ℂ) (F : ℕ → ι → Fibre)
    (u k : ℕ) :=
  ∑ i ∈ range J, ∑ b ∈ R i, ‖w i b‖ * price (F i b) u k

theorem weighted_poisson (J : ℕ) (R : ℕ → Finset ι) (w : ℕ → ι → ℂ) (F : ℕ → ι → Fibre)
    (h : ∀ i ∈ range J, ∀ b ∈ R i, Valid (F i b)) (u : ℕ) (hk : 1 ≤ k) :
    ‖weighted J R w F raw - weighted J R w F (fun f => spectral f u)‖ ≤
      weightedPrice J R w F u k := by
  unfold weighted weightedPrice
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro b hb
  rw [←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (fibre_poisson _ (h i hi b hb) u hk) (norm_nonneg _)

/-- The cardinality estimate is for positions. The second moment is taken
only after the complete witness sum has been formed at each position. -/
theorem bad_witnesses (a d : ℤ) (pos : 0 < D) (lt : D ≤ T)
    (B : ℕ → Finset ι) (w : ℕ → ι → ℂ) (F : ℕ → ι → Fibre)
    (forced : ∀ i ∈ range J, ∀ b ∈ B i, ∃ l r s : ℕ, D < l ∧ l ≤ T ∧ l.Coprime d.natAbs ∧
        l ∣ r ∧ l ∣ s ∧ r*s ∣ (a+d*i).natAbs) :
    ‖weighted J B w F raw‖ ≤
      √(((J:ℝ)/D + T) * ∑ i ∈ range J, ‖∑ b ∈ B i, w i b * raw (F i b)‖^2) := by
  let S := (range J).filter fun i => (B i).Nonempty
  let v i := ∑ b ∈ B i, w i b * raw (F i b)
  have sub : S ⊆ range J := filter_subset _ _
  have e : weighted J B w F raw = ∑ i ∈ S, v i := by
    symm
    apply sum_subset sub
    intro i hi hn
    have b : B i = ∅ := not_nonempty_iff_eq_empty.mp (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    simp [v,b]
  rw [e]
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  refine (square_weighted a d pos lt S sub ?_ v).trans ?_
  · intro i hi
    obtain ⟨b,hb⟩ := (mem_filter.mp hi).2
    exact forced i (sub hi) b hb
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => sq_nonneg _)) (by positivity)

/-- The discarded witnesses B may occupy the same positions as retained
witnesses. No injectivity of modal, divisor or auxiliary root labels is used. -/
theorem typeI_disintegration [DecidableEq ι] (a d : ℤ) (pos : 0 < D) (lt : D ≤ T)
    (R B : ℕ → Finset ι) (sub : ∀ i ∈ range J, B i ⊆ R i)
    (w : ℕ → ι → ℂ) (F : ℕ → ι → Fibre)
    (forced : ∀ i ∈ range J, ∀ b ∈ B i, ∃ l r s : ℕ, D < l ∧ l ≤ T ∧ l.Coprime d.natAbs ∧
        l ∣ r ∧ l ∣ s ∧ r*s ∣ (a+d*i).natAbs)
    (h : ∀ i ∈ range J, ∀ b ∈ R i \ B i, Valid (F i b)) (u : ℕ) (hk : 1 ≤ k) :
    let G i := R i \ B i
    ‖weighted J R w F raw - weighted J G w F (fun f => spectral f u)‖ ≤
      weightedPrice J G w F u k +
      √(((J:ℝ)/D + T) * ∑ i ∈ range J, ‖∑ b ∈ B i, w i b * raw (F i b)‖^2) := by
  intro G
  have eq : weighted J R w F raw = weighted J G w F raw + weighted J B w F raw := by
    unfold weighted G
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i hi => (sum_sdiff (sub i hi)).symm
  rw [eq,add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add (weighted_poisson J G w F h u hk)
    (bad_witnesses a d pos lt B w F forced))

end
end Erdos287.Scheme18Poisson

