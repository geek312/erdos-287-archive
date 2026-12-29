import Erdos287.Scheme2ParityLock

/-! Theorem 1.5(i) and its finite harmonic consequences. -/

namespace Paper287
open Finset Erdos287 Erdos287.Scheme2

/-- Interval form of (1.2). No mass equation is imposed. -/
structure Cover (L M : ℕ) (A : Finset ℕ) : Prop where
  inside : A ⊆ Ioc L M
  left : L + 1 ∈ A
  right : M ∈ A
  hit : ∀ n, L + 1 ≤ n → n < M → n ∈ A ∨ n + 1 ∈ A

variable {L M : ℕ} {A : Finset ℕ}

theorem cover_iff (sub : A ⊆ Ioc L M) (span : L + 1 ≤ M) :
    Cover L M A ↔ L + 1 ∉ Ioc L M \ A ∧ M ∉ Ioc L M \ A ∧
      ∀ n ∈ Ioc L M \ A, n+1 ∉ Ioc L M \ A := by
  simp only [mem_sdiff, mem_Ioc]
  constructor
  · intro h
    refine ⟨fun t => t.2 h.left, fun t => t.2 h.right, fun n a b => ?_⟩
    exact b.2 ((h.hit n a.1.1 b.1.2).resolve_left a.2)
  · rintro ⟨l,r,no⟩
    refine ⟨sub, Classical.byContradiction fun t => l ⟨⟨by omega,span⟩,t⟩,
      Classical.byContradiction fun t => r ⟨⟨by omega,le_rfl⟩,t⟩, ?_⟩
    intro n hn hm
    by_contra! bad
    exact no n ⟨⟨hn,hm.le⟩,bad.1⟩ ⟨⟨by omega,hm⟩,bad.2⟩

/-- Both identities hold even when the sum differs from one. -/
theorem domain_walls_general (h : Cover L M A) :
    let B := Ioc L M \ A
    let W := unitStepFinset A
    ((∑ n ∈ W, (1 : ℚ) / n) + (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) - 1)) =
      (∑ n ∈ A, (1 : ℚ) / n) - 1 / (M : ℚ)) ∧
    (2 * (∑ n ∈ A, (1 : ℚ) / n) = (∑ n ∈ Ioc L M, (1 : ℚ) / n) + 1 / (M : ℚ) +
      (∑ n ∈ W, (1 : ℚ) / n) + (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) * (n - 1)))) := by
  intro B W
  have wsub : W ⊆ A.erase M := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    have lo : n + 1 ≤ M := (mem_Ioc.mp (h.inside hb)).2
    exact mem_erase.mpr ⟨by omega, ha⟩
  have bmem (n : ℕ) (hn : n ∈ B) : L + 1 < n ∧ n ≤ M ∧ n ∉ A := by
    obtain ⟨hn',ha⟩ := mem_sdiff.mp hn
    obtain ⟨g,f⟩ := mem_Ioc.mp hn'
    have ne : n ≠ L + 1 := fun e => ha (e.symm ▸ h.left)
    exact ⟨by omega, f, ha⟩
  have shift : (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) - 1)) =
      ∑ n ∈ A.erase M \ W, (1 : ℚ) / n := by
    refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨a,b,c⟩ := bmem n hn
      have ne : n - 1 + 1 ∉ A := by rwa [Nat.sub_add_cancel (by omega)]
      have ha := (h.hit (n-1) (by omega) (show n - 1 < M by omega)).resolve_right ne
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega,ha⟩, fun hw => ne (mem_filter.mp hw).2⟩
    · intro i hi j hj e
      have ai := (bmem i hi).1
      have aj := (bmem j hj).1
      omega
    · intro i hi
      obtain ⟨hi',hw⟩ := mem_sdiff.mp hi
      obtain ⟨ne,ha⟩ := mem_erase.mp hi'
      obtain ⟨a,b⟩ := mem_Ioc.mp (h.inside ha)
      have no : i + 1 ∉ A := fun hnext => hw (mem_filter.mpr ⟨ha,hnext⟩)
      exact ⟨i+1, mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,no⟩,by omega⟩
    · intro n hn
      have a := (bmem n hn).1
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have first : (∑ n ∈ W, (1 : ℚ) / n) + (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) - 1)) =
      (∑ n ∈ A, (1 : ℚ) / n) - 1 / (M : ℚ) := by
    rw [shift, add_comm, sum_sdiff wsub, sum_erase_eq_sub h.right]
  refine ⟨first, ?_⟩
  have split : (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) * (n - 1))) =
      (∑ n ∈ B, (1 : ℚ) / ((n : ℚ) - 1)) - (∑ n ∈ B, (1 : ℚ) / n) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have an := (bmem n hn).1
    have p : (1 : ℚ) < n := by exact_mod_cast (show 1 < n by omega)
    have a : 0 < (n : ℚ) := by linarith
    have b : 0 < (n : ℚ) - 1 := by linarith
    field_simp
    ring
  have mass : (∑ n ∈ B, (1 : ℚ) / n) = (∑ n ∈ Ioc L M, (1 : ℚ) / n) - (∑ n ∈ A, (1 : ℚ) / n) := by
    rw [show B = Ioc L M \ A from rfl, sum_sdiff_eq_sub h.inside]
  rw [split, mass]
  linarith


/-- Lemma 2.1. No spacing hypothesis is needed. -/
theorem no_large_prime_multiple (hM : 44 < M) (sub : A ⊆ Ioc 0 M)
    (mass : (∑ n ∈ A, (1 : ℚ) / n) = 1)
    {q : ℕ} (hq : q.Prime) (large : M < 4*q) : ∀ n ∈ A, ¬ q ∣ n := by
  apply Erdos287GapTheory.forbiddenPrime_of_quotient_le (M := M) (K := 3) hq
  · exact fun _ hn => mem_Ioc.mp (sub hn)
  · simpa only [one_div] using mass
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq.pos).mpr large)
  · have calcB : Erdos287GapTheory.B 3 = 11 := by decide
    omega

/-- A version of the upper bound in (2.1) with an arbitrary wall subfamily. -/
theorem wall_mass (h : Cover L M A) {W : Finset ℕ} (hw : W ⊆ unitStepFinset A) :
    (∑ n ∈ Ioc L M, (1 : ℚ) / n) + 1 / (M : ℚ) + W.card / (M : ℚ) ≤
      2 * ∑ n ∈ A, (1 : ℚ) / n := by
  have wm : (W.card : ℚ) / M ≤ ∑ n ∈ unitStepFinset A, (1 : ℚ) / n := by
    calc
      _ = ∑ _n ∈ W, (1 : ℚ) / M := by simp [div_eq_mul_inv]
      _ ≤ ∑ n ∈ W, (1 : ℚ) / n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨lo,hi⟩ := mem_Ioc.mp (h.inside (mem_filter.mp (hw hn)).1)
        exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.zero_le L).trans_lt lo)
          (by exact_mod_cast hi)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hw (by intros; positivity)
  rw [(domain_walls_general h).2]
  refine le_trans (add_le_add_right wm _) (le_add_of_nonneg_right ?_)
  apply sum_nonneg
  intro n hn
  have pos := (mem_Ioc.mp (mem_sdiff.mp hn).1).1
  have : 1 ≤ (n : ℚ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this))

/-- The endpoint correction is bracketed by the full telescoping sum. -/
theorem correction_bound (hL : 0 < L) (hLM : L ≤ M) (A : Finset ℕ) :
    (∑ n ∈ Ioc L M \ A, (1 : ℚ) / ((n : ℚ) * (n - 1))) ≤
      1 / (L : ℚ) - 1 / (M : ℚ) := by
  let f (i : ℕ) := -(1 / ((i : ℚ) - 1))
  have eqn : ∀ n ∈ Ioc L M, (1 : ℚ) / ((n : ℚ) * (n - 1)) = f (n+1) - f n := by
    intro n hn
    have t : (1 : ℚ) < n := by exact_mod_cast (show 1 ≤ L from hL).trans_lt (mem_Ioc.mp hn).1
    have a : (0 : ℚ) < n := by linarith
    have b : (0 : ℚ) < n - 1 := by linarith
    simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp
    ring
  calc
    _ ≤ ∑ n ∈ Ioc L M, (1 : ℚ) / ((n : ℚ) * (n - 1)) := by
      refine sum_le_sum_of_subset_of_nonneg sdiff_subset (fun n hn _ => ?_)
      have n1 : 1 ≤ (n : ℚ) := by
        exact_mod_cast (show 1 ≤ L from hL).trans (mem_Ioc.mp hn).1.le
      exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr n1))
    _ = ∑ n ∈ Ioc L M, (f (n+1) - f n) := sum_congr rfl eqn
    _ = _ := by
      rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_sub f (Nat.add_le_add_right hLM 1)]
      simp [f]
      ring

/-- The full logarithmic ceiling (2.1). -/
theorem wall_ceiling (h : Cover L M A) (mass : (∑ n ∈ A, (1 : ℚ) / n) = 1) :
    Real.log (((M : ℝ) + 1) / (L + 1)) ≤ (∑ n ∈ Ioc L M, (1 : ℝ) / n) ∧
    (∑ n ∈ Ioc L M, (1 : ℝ) / n) ≤ 2 - 1 / (M : ℝ) -
      (unitStepFinset A).card / (M : ℝ) := by
  constructor
  · have hLM : L < M := (mem_Ioc.mp (h.inside h.right)).1
    let f (i : ℕ) := Real.log i
    have telescopes : ∑ n ∈ Ioc L M, (f (n+1) - f n) = Real.log (((M : ℝ)+1)/(L+1)) := by
      rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_sub f (Nat.add_le_add_right hLM.le 1),
        Real.log_div (by positivity) (by positivity)]
      simp [f]
    rw [← telescopes]
    apply sum_le_sum
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le L).trans_lt (mem_Ioc.mp hn).1
    have g := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1 : ℝ) / n by positivity)
    rw [Real.log_div (by positivity) hn0.ne', show ((n : ℝ)+1)/n-1=1/(n : ℝ) by
      field_simp; ring] at g
    simpa only [f, Nat.cast_add, Nat.cast_one] using g
  · have z := wall_mass h (W := unitStepFinset A) (Subset.refl _)
    rw [mass] at z
    have u : (∑ n ∈ Ioc L M, (1 : ℚ) / n) ≤ 2 - 1 / (M : ℚ) -
        (unitStepFinset A).card / (M : ℚ) := by linarith
    have e := (Rat.cast_le (K := ℝ)).mpr u
    push_cast at e
    exact e

end Paper287
