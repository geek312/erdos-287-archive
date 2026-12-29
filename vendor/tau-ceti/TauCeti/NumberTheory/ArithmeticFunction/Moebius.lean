/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk, The Tau Ceti contributors
-/
import Mathlib
import TauCeti.NumberTheory.ArithmeticFunction.Misc

/-! Selected declarations adapted for the pinned Lean toolchain. See the accompanying NOTICE. -/

open Finset Nat

namespace ArithmeticFunction

open scoped Moebius zeta ArithmeticFunction.sigma

variable {G R : Type*}

open scoped omega in

theorem sum_Ioc_moebius_sq_le [Ring R] [PartialOrder R] [IsOrderedRing R] (L M : ℕ) :
    ∑ m ∈ Ioc L M, (μ m : R) ^ 2 ≤ ((M - L : ℕ) : R) := by
  rw [← Nat.card_Ioc, ← nsmul_one]
  refine sum_le_card_nsmul _ _ _ fun m _ ↦ ?_
  rw [← Int.cast_pow, moebius_sq]
  split_ifs <;> simp

section Totient

variable {K : Type*}

end Totient

end ArithmeticFunction
