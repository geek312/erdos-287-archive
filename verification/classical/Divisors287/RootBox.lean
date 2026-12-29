import Erdos287.SieveWeights.Weights

/-! The template divisibility law makes the affine values pairwise
coprime at each parameter. This gives one common progression without
an extra determinant factor. -/
namespace Erdos287.Denominator
open Finset
noncomputable section
set_option maxHeartbeats 1300000
variable {k : ℕ} (A : IntegerTemplate k)

theorem forms_coprime {i j : Fin k} (h : i ≠ j) (n : ℕ) :
    (A.primeForm i n).Coprime (A.primeForm j n) := by
  have next (z : ℕ) : z.Coprime (z+1) := by
    rw [Nat.add_comm z,Nat.coprime_add_self_right]
    simp
  rcases lt_or_gt_of_ne h with l | l
  · exact Nat.Coprime.of_dvd (A.primeForm_dvd_edgeLeft l n)
      (A.primeForm_dvd_edgeRight l n) (next _)
  · exact (Nat.Coprime.of_dvd (A.primeForm_dvd_edgeLeft l n)
      (A.primeForm_dvd_edgeRight l n) (next _)).symm

theorem root_step {q : Fin k → ℕ} {n m : ℕ}
    (hn : ∀ i, q i ∣ A.primeForm i n) (hm : ∀ i, q i ∣ A.primeForm i m) :
    (∏ i, q i) ∣ n-m := by
  have all (i : Fin k) : q i ∣ n-m := by
    have hcop : (A.primeSlopes i).Coprime (A.primeForm i n) := by
      change (A.primeSlopes i).Coprime (A.primeSlopes i * n + 1)
      simp
    apply ((hcop.of_dvd_right (hn i)).symm).dvd_of_dvd_mul_left
    have z := Nat.dvd_sub (hn i) (hm i)
    change q i ∣ A.primeSlopes i * n + 1 - (A.primeSlopes i * m + 1) at z
    rwa [Nat.add_sub_add_right,← Nat.mul_sub] at z
  suffices ∀ t : Finset (Fin k), (∏ i ∈ t, q i) ∣ n-m from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_prod_right_iff.mpr ?_) (all i) ih
    exact fun j hj => Nat.Coprime.of_dvd (hn i) (hn j)
      (forms_coprime A (i:=i) (j:=j) (fun e => hi (e.symm ▸ hj)) n)

theorem root_card (q : Fin k → ℕ) (hq : ∀ i, 0 < q i) {t : Finset ℕ}
    {X : ℝ} (ht : ∀ n ∈ t, (n:ℝ) ≤ X) (hQ : ((∏ i, q i:ℕ):ℝ) ≤ X) :
    ((t.filter (fun n => ∀ i, q i ∣ A.primeForm i n)).card:ℝ) ≤
       2 * X / (∏ i, q i:ℕ) := by
  let Q := ∏ i, q i
  have hp : 0 < Q := prod_pos fun i _ => hq i
  have hr : (0:ℝ) < Q := by exact_mod_cast hp
  let T := t.filter (fun n => ∀ i, q i ∣ A.primeForm i n)
  have h : T.card ≤ (range (⌊X/(Q:ℝ)⌋₊ + 1)).card := by
    refine card_le_card_of_injOn (fun n => n/Q) ?_ ?_
    · intro n hn
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
      exact (Nat.cast_div_le).trans (div_le_div_of_nonneg_right
        (ht n (mem_filter.mp hn).1) hr.le)
    · intro n hn m hm e
      have h₁ := (mem_filter.mp (show n ∈ T from hn)).2
      have h₂ := (mem_filter.mp (show m ∈ T from hm)).2
      have d : n % Q = m % Q := by
        cases le_total n m with
        | inl h => exact (Nat.modEq_iff_dvd' h).mpr (root_step A h₂ h₁)
        | inr h => exact ((Nat.modEq_iff_dvd' h).mpr (root_step A h₁ h₂)).symm
      change n / Q = m / Q at e
      exact (Nat.div_add_mod n Q).symm.trans (by rw [e,d,Nat.div_add_mod])
  rw [card_range] at h
  have z : (T.card:ℝ) ≤ (⌊X/(Q:ℝ)⌋₊:ℝ) + 1 := by exact_mod_cast h
  have l : 1 ≤ X / Q := (one_le_div hr).mpr hQ
  change (T.card:ℝ) ≤ 2 * X / Q
  rw [mul_div_assoc]
  linarith only [l,z,Nat.floor_le (by linarith : (0:ℝ) ≤ X/Q)]

end
end Erdos287.Denominator
