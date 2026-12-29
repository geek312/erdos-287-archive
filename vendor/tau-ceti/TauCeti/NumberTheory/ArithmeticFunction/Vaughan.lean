/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib
import TauCeti.NumberTheory.ArithmeticFunction.Misc

/-! Selected declarations adapted for the pinned Lean toolchain. See the accompanying NOTICE. -/

open Finset

namespace ArithmeticFunction

theorem sum_Ioc_sum_Ioc_vonMangoldt_mul_le (M V : ℕ) {g : ℕ → ℝ} (hg : ∀ r, 0 ≤ g r) :
    ∑ m ∈ Ioc 0 M, ∑ d ∈ Ioc 0 V, Λ d * g (m * d) ≤
      ∑ r ∈ Ioc 0 (M * V), Real.log r * g r := by
  rw [← sum_product']
  have hmaps : ∀ x ∈ Ioc 0 M ×ˢ Ioc 0 V, x.1 * x.2 ∈ Ioc 0 (M * V) := fun x hx ↦ by
    simp only [mem_product, mem_Ioc] at hx ⊢
    exact ⟨Nat.mul_pos hx.1.1 hx.2.1, Nat.mul_le_mul hx.1.2 hx.2.2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun r hr ↦ ?_
  calc ∑ x ∈ Ioc 0 M ×ˢ Ioc 0 V with x.1 * x.2 = r, Λ x.2 * g (x.1 * x.2)
      = (∑ x ∈ Ioc 0 M ×ˢ Ioc 0 V with x.1 * x.2 = r, Λ x.2) * g r := by
        rw [sum_mul]
        exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]
    _ ≤ (∑ x ∈ r.divisorsAntidiagonal, Λ x.2) * g r := by
        refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_)
          fun _ _ _ ↦ vonMangoldt_nonneg) (hg r)
        rw [Nat.mem_divisorsAntidiagonal]
        exact ⟨(mem_filter.1 hx).2, (mem_Ioc.1 hr).1.ne'⟩
    _ = Real.log r * g r := by
        rw [Nat.sum_divisorsAntidiagonal' (fun _ d ↦ Λ d), vonMangoldt_sum]

end ArithmeticFunction

namespace TauCeti.SieveVaughan

open ArithmeticFunction

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def incompleteLog (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ∑ d ∈ n.divisors with V < d, Λ d, by simp⟩

variable {U V N L M m n ℓ : ℕ}

theorem incompleteLog_apply : incompleteLog V n = ∑ d ∈ n.divisors with V < d, Λ d :=
  (rfl)

theorem incompleteLog_eq_log_sub :
    incompleteLog V n = Real.log n - ∑ d ∈ n.divisors with d ≤ V, Λ d := by
  rw [incompleteLog_apply, ← vonMangoldt_sum,
    ← sum_filter_add_sum_filter_not n.divisors (fun d ↦ V < d)]
  simp only [not_lt]
  ring

theorem incompleteLog_eq_zero_of_le (h : n ≤ V) : incompleteLog V n = 0 := by
  rw [incompleteLog_apply, sum_filter]
  exact sum_eq_zero fun d hd ↦ if_neg (Nat.not_lt.2 ((Nat.divisor_le hd).trans h))

theorem lt_of_incompleteLog_ne_zero (h : incompleteLog V n ≠ 0) : V < n :=
  Nat.lt_of_not_le fun h' ↦ h (incompleteLog_eq_zero_of_le h')

@[simp]
theorem incompleteLog_nonneg : 0 ≤ incompleteLog V n := by
  rw [incompleteLog_apply]
  exact sum_nonneg fun _ _ ↦ vonMangoldt_nonneg

theorem incompleteLog_le_log : incompleteLog V n ≤ Real.log n := by
  rw [incompleteLog_eq_log_sub]
  exact sub_le_self _ (sum_nonneg fun _ _ ↦ vonMangoldt_nonneg)

theorem moebius_mul_incompleteLog_apply :
    ((μ : ArithmeticFunction ℝ) * incompleteLog V) n = if V < n then Λ n else 0 := by
  let h : ArithmeticFunction ℝ := ⟨fun n ↦ if V < n then Λ n else 0, by simp⟩
  have hh : incompleteLog V = h * ζ := by
    ext n
    rw [coe_mul_zeta_apply, incompleteLog_apply, sum_filter]
    simp only [h, coe_mk]
  rw [hh, mul_left_comm, coe_moebius_mul_coe_zeta, mul_one]
  simp only [h, coe_mk]

theorem vonMangoldt_eq_add_moebius_mul_incompleteLog :
    Λ n = (if n ≤ V then Λ n else 0) + ((μ : ArithmeticFunction ℝ) * incompleteLog V) n := by
  rw [moebius_mul_incompleteLog_apply]
  by_cases h : n ≤ V
  · simp [h, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

theorem le_div_of_incompleteLog_ne_zero (h : incompleteLog V ℓ ≠ 0) (hmℓ : m * ℓ ≤ N) :
    m ≤ N / (V + 1) :=
  (Nat.le_div_iff_mul_le V.succ_pos).2 <|
    (Nat.mul_le_mul_left m (lt_of_incompleteLog_ne_zero h)).trans hmℓ

section Weighted

variable {A : Type*} [AddCommMonoid A] [Module ℝ A]

theorem sum_Ioc_zero_incompleteLog_smul (V L : ℕ) (w : ℕ → A) :
    ∑ ℓ ∈ Ioc 0 L, incompleteLog V ℓ • w ℓ = ∑ ℓ ∈ Ioc V L, incompleteLog V ℓ • w ℓ := by
  refine (sum_subset (Ioc_subset_Ioc_left V.zero_le) fun ℓ hℓ hℓ' ↦ ?_).symm
  simp only [mem_Ioc, not_and] at hℓ hℓ'
  rw [incompleteLog_eq_zero_of_le (Nat.le_of_not_lt fun h ↦ hℓ' h hℓ.2), zero_smul]

theorem sum_Ioc_vonMangoldt_smul_eq_add_sum_sum (V N : ℕ) (w : ℕ → A) :
    ∑ n ∈ Ioc 0 N, Λ n • w n =
      ∑ n ∈ Ioc 0 (min N V), Λ n • w n +
        ∑ m ∈ Ioc 0 N, (μ m : ℝ) • ∑ ℓ ∈ Ioc 0 (N / m), incompleteLog V ℓ • w (m * ℓ) := by
  have hfilter : {n ∈ Ioc 0 N | n ≤ V} = Ioc 0 (min N V) := by
    ext n
    simp only [mem_filter, mem_Ioc, le_min_iff]
    tauto
  have hsplit (n : ℕ) : Λ n • w n = (if n ≤ V then Λ n • w n else 0) +
      ((μ : ArithmeticFunction ℝ) * incompleteLog V) n • w n := by
    conv_lhs => rw [vonMangoldt_eq_add_moebius_mul_incompleteLog (V := V)]
    rw [add_smul, ite_smul, zero_smul]
  rw [sum_congr rfl fun n _ ↦ hsplit n, sum_add_distrib, ← sum_filter, hfilter,
    ArithmeticFunction.sum_Ioc_mul_smul_eq_sum_sum]
  simp only [intCoe_apply]

theorem sum_Ioc_vonMangoldt_smul_eq_typeI_add_typeII (U V N : ℕ) (w : ℕ → A) :
    ∑ n ∈ Ioc 0 N, Λ n • w n =
      ∑ n ∈ Ioc 0 (min N V), Λ n • w n +
        ∑ m ∈ Ioc 0 (min U (N / (V + 1))),
          (μ m : ℝ) • ∑ ℓ ∈ Ioc V (N / m), incompleteLog V ℓ • w (m * ℓ) +
        ∑ m ∈ Ioc U (N / (V + 1)),
          (μ m : ℝ) • ∑ ℓ ∈ Ioc V (N / m), incompleteLog V ℓ • w (m * ℓ) := by
  set B := N / (V + 1)
  -- The terms with `ℓ ≤ V` vanish, so the inner sums start above `V`.
  have hinner (m : ℕ) : ∑ ℓ ∈ Ioc 0 (N / m), incompleteLog V ℓ • w (m * ℓ) =
      ∑ ℓ ∈ Ioc V (N / m), incompleteLog V ℓ • w (m * ℓ) :=
    sum_Ioc_zero_incompleteLog_smul V (N / m) fun ℓ ↦ w (m * ℓ)
  -- The terms with `m > B` vanish, by the support of the bilinear term.
  have houter : ∑ m ∈ Ioc 0 N, (μ m : ℝ) • ∑ ℓ ∈ Ioc V (N / m), incompleteLog V ℓ • w (m * ℓ) =
      ∑ m ∈ Ioc 0 B, (μ m : ℝ) • ∑ ℓ ∈ Ioc V (N / m), incompleteLog V ℓ • w (m * ℓ) := by
    refine (sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N _)) fun m hm hm' ↦ ?_).symm
    simp only [mem_Ioc, not_and, not_le] at hm hm'
    refine smul_eq_zero_of_right _ (sum_eq_zero fun ℓ hℓ ↦ ?_)
    by_cases h : incompleteLog V ℓ = 0
    · rw [h, zero_smul]
    · have hmℓ : m * ℓ ≤ N :=
        mul_comm m ℓ ▸ (Nat.le_div_iff_mul_le hm.1).1 (mem_Ioc.1 hℓ).2
      exact absurd (le_div_of_incompleteLog_ne_zero h hmℓ) (hm' hm.1).not_ge
  rw [sum_Ioc_vonMangoldt_smul_eq_add_sum_sum V, add_assoc]
  simp only [hinner]
  rw [houter, ← sum_Ioc_consecutive _ (Nat.zero_le (min U B)) (min_le_right U B)]
  rcases le_total U B with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Ioc_self, Ioc_eq_empty_of_le h, sum_empty]

end Weighted

section TypeI

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

theorem sum_Ioc_incompleteLog_smul_eq_sub (V L : ℕ) (w : ℕ → A) :
    ∑ ℓ ∈ Ioc V L, incompleteLog V ℓ • w ℓ =
      ∑ ℓ ∈ Ioc 0 L, Real.log ℓ • w ℓ -
        ∑ d ∈ Ioc 0 V, Λ d • ∑ k ∈ Ioc 0 (L / d), w (d * k) := by
  let f : ArithmeticFunction ℝ := ⟨fun d ↦ if d ≤ V then Λ d else 0, by simp⟩
  have hf (ℓ : ℕ) : (f * ζ) ℓ = ∑ d ∈ ℓ.divisors with d ≤ V, Λ d := by
    rw [coe_mul_zeta_apply, sum_filter]
    simp only [f, coe_mk]
  -- The short divisor sum is the Dirichlet convolution `f * ζ`, summed over the hyperbola.
  have hshort : ∑ ℓ ∈ Ioc 0 L, (∑ d ∈ ℓ.divisors with d ≤ V, Λ d) • w ℓ =
      ∑ d ∈ Ioc 0 V, Λ d • ∑ k ∈ Ioc 0 (L / d), w (d * k) := by
    simp_rw [← hf]
    rw [ArithmeticFunction.sum_Ioc_mul_smul_eq_sum_sum, ← sum_filter_add_sum_filter_not
      (Ioc 0 L) (· ≤ V), ← sum_filter_add_sum_filter_not (Ioc 0 V) (· ≤ L)]
    have hζ (d : ℕ) : ∑ k ∈ Ioc 0 (L / d), (ζ : ArithmeticFunction ℝ) k • w (d * k) =
        ∑ k ∈ Ioc 0 (L / d), w (d * k) :=
      sum_congr rfl fun k hk ↦ by
        rw [natCoe_apply, zeta_apply_ne (mem_Ioc.1 hk).1.ne', Nat.cast_one, one_smul]
    simp only [hζ]
    congr 1
    · refine sum_congr (by ext d; simp only [mem_filter, mem_Ioc]; omega) fun d hd ↦ ?_
      simp only [f, coe_mk, (mem_Ioc.1 (mem_filter.1 hd).1).2, ↓reduceIte]
    · rw [sum_eq_zero fun d hd ↦ ?_, sum_eq_zero fun d hd ↦ ?_]
      · simp only [mem_filter, not_le] at hd
        rw [Nat.div_eq_of_lt hd.2, Ioc_self, sum_empty, smul_zero]
      · simp only [mem_filter, not_le] at hd
        simp only [f, coe_mk, hd.2.not_ge, ↓reduceIte, zero_smul]
  rw [← sum_Ioc_zero_incompleteLog_smul, ← hshort, ← sum_sub_distrib]
  exact sum_congr rfl fun ℓ _ ↦ by rw [incompleteLog_eq_log_sub, sub_smul]

end TypeI

theorem sum_Ioc_incompleteLog_sq_le (V L M : ℕ) :
    ∑ ℓ ∈ Ioc L M, incompleteLog V ℓ ^ 2 ≤ ((M - L : ℕ) : ℝ) * Real.log M ^ 2 := by
  rw [← Nat.card_Ioc, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun ℓ hℓ ↦ ?_
  rw [mem_Ioc] at hℓ
  refine pow_le_pow_left₀ incompleteLog_nonneg (incompleteLog_le_log.trans ?_) 2
  exact Real.log_le_log (Nat.cast_pos.2 (hℓ.1.trans_le' L.zero_le)) (Nat.cast_le.2 hℓ.2)

end TauCeti.SieveVaughan
