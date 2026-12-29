/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib

/-! Selected declarations adapted for the pinned Lean toolchain. See the accompanying NOTICE. -/

namespace Finset

theorem sum_Ioc_eq_sum_range {A : Type*} [AddCommMonoid A] (m n : ℕ) (f : ℕ → A) :
    ∑ i ∈ Ioc m n, f i = ∑ i ∈ range (n - m), f (m + 1 + i) := by
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, Nat.add_sub_add_right]

theorem sum_Ioc_two_pow_mul_eq_sum_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (U J : ℕ) :
    ∑ m ∈ Ioc U (2 ^ J * U), f m =
      ∑ j ∈ range J, ∑ m ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), f m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih, sum_Ioc_consecutive _ (Nat.le_mul_of_pos_left U (by positivity))
      (by omega), pow_succ, mul_comm _ 2, mul_assoc]

theorem sum_Ioc_dist_le {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] {w : ℕ → R}
    (hw : ∀ k, 0 ≤ w k) {n H : ℕ} (hn : n ∈ Ioc 0 H) :
    ∑ n' ∈ Ioc 0 H, w (Nat.dist n n') ≤ 2 * w 0 + 2 * ∑ k ∈ Icc 1 H, w k := by
  have hmaps : ∀ n' ∈ Ioc 0 H, Nat.dist n n' ∈ insert 0 (Icc 1 H) := by
    intro n' hn'
    simp only [mem_Ioc] at hn hn'
    simp only [mem_insert, mem_Icc, Nat.dist]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps, ← mul_add, ← sum_insert (by simp), mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_congr rfl fun n' hn' ↦ by rw [(mem_filter.1 hn').2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw k)
  have hcard : {n' ∈ Ioc 0 H | Nat.dist n n' = k}.card ≤ ({n + k, n - k} : Finset ℕ).card :=
    card_le_card fun n' hn' ↦ by
      obtain ⟨-, hk⟩ := mem_filter.1 hn'
      unfold Nat.dist at hk
      simp only [mem_insert, mem_singleton]
      omega
  simpa using Nat.mono_cast (α := R) (hcard.trans card_le_two)

end Finset

namespace Nat

end Nat
