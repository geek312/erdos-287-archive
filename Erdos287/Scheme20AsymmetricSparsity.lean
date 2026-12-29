import Erdos287.Scheme19CoNumerator

/-!
# Scheme 20 Draft: Asymmetric Zero-Exception Sparse Floor & Endpoint Collapse

This module upgrades the sparse side of `Erdos287.Scheme19Row` (`Scheme19CoNumerator`,
`Scheme19CoSubsetSparsity`) by replacing the shared LCM numerator `cofactorNumerator b S`
with the subset-product numerator `sparseProdNumerator S`, eliminating the sparse
exceptional set entirely (`E_sparse = ∅`) at a **3× larger** radius
`r_sparse = ⌊log M / (2 A log log M)⌋` for all `A ≥ 1` and `M ≥ 16`.

Main declarations:
* `sparse_prod_numerator_zero_iff` — `∑_{j∈S} j⁻¹ = 0` in `ZMod q` iff `q ∣ sparseProdNumerator S`.
* `sparse_prod_numerator_bound` — `sparseProdNumerator S ≤ S.card * B ^ (S.card - 1)`.
* `zero_exception_sparse_floor` — from `s * B ^ (s - 1) < q`, every nonempty zero-sum
  row satisfies `s < S.card` (zero exceptional primes).
* `asymmetric_sparse_floor_threshold` — for `A ≥ 1` and `exp (exp 1) < M`,
  `r_sparse * B ^ (r_sparse - 1) < √M` where `B = ⌊(log M) ^ A⌋₊` and
  `r_sparse = ⌊log M / (2 * A * log (log M))⌋₊`.
* `floor_lower_at_most_two` — for fixed `L < M` and `b = M / q`, the lower index
  `L / q` takes at most two values: `L * b / M` or `L * b / M + 1`.
* `disjoint_sparse_neighbor_pins` — for `q ≥ 3` and `j₁ < j₂`, the neighbor pin sets
  `{q * j₁ - 1, q * j₁ + 1}` and `{q * j₂ - 1, q * j₂ + 1}` are disjoint.
-/

namespace Erdos287.Scheme20Row

open Finset Real
open scoped Classical

noncomputable section

variable {B b q L M s : ℕ} {S : Finset ℕ}

/-- Product of all elements in a cofactor subset `S`. -/
def sparseProd (S : Finset ℕ) : ℕ :=
  ∏ j ∈ S, j

/-- Subset-product numerator `∑_{j ∈ S} ∏_{i ∈ S \ {j}} i`, avoiding LCM inflation. -/
def sparseProdNumerator (S : Finset ℕ) : ℕ :=
  ∑ j ∈ S, ∏ i ∈ S.erase j, i

/-- Zero-exception asymmetric sparse radius `⌊log M / (2 A log log M)⌋`
(3× larger than Scheme 19's `coRadius A M = ⌊log M / (6 A log log M)⌋`). -/
def sparseRadius (A : ℝ) (M : ℕ) : ℕ :=
  ⌊Real.log M / (2 * A * Real.log (Real.log M))⌋₊

theorem sparse_prod_numerator_pos (hne : S.Nonempty) (hsub : S ⊆ Icc 1 B) :
    0 < sparseProdNumerator S := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hterm : 0 < ∏ i ∈ S.erase j₀, i :=
    Finset.prod_pos fun i hi => (mem_Icc.mp (hsub (mem_of_mem_erase hi))).1
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j => ∏ i ∈ S.erase j, i) (fun _ _ => Nat.zero_le _) hj₀)

/-- Clearing denominators by `sparseProd S` equates the reciprocal sum modulo a prime `q`
to divisibility of `sparseProdNumerator S` by `q`. -/
theorem sparse_prod_numerator_zero_iff (hp : q.Prime) (hbq : b < q) (hsub : S ⊆ Icc 1 b) :
    (∑ j ∈ S, (j : ZMod q)⁻¹) = 0 ↔ q ∣ sparseProdNumerator S := by
  have : Fact q.Prime := ⟨hp⟩
  have hne_elem : ∀ j ∈ S, (j : ZMod q) ≠ 0 := by
    intro j hj
    obtain ⟨lo, hi⟩ := mem_Icc.mp (hsub hj)
    exact mt (ZMod.natCast_eq_zero_iff j q).mp (Nat.not_dvd_of_pos_of_lt lo (hi.trans_lt hbq))
  have hP_ne : (sparseProd S : ZMod q) ≠ 0 := by
    rw [sparseProd, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr hne_elem
  have hmul_eq :
      (sparseProd S : ZMod q) * (∑ j ∈ S, (j : ZMod q)⁻¹) = (sparseProdNumerator S : ZMod q) := by
    rw [sparseProdNumerator, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_ne : (j : ZMod q) ≠ 0 := hne_elem j hj
    have hprod_erase : j * (∏ i ∈ S.erase j, i) = sparseProd S := by
      simpa [sparseProd] using Finset.mul_prod_erase S (fun i => i) hj
    have hcast :
        (sparseProd S : ZMod q) = (j : ZMod q) * (↑(∏ i ∈ S.erase j, i) : ZMod q) := by
      simpa [Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod q)) hprod_erase.symm
    rw [hcast, ← div_eq_mul_inv, div_eq_iff hj_ne, mul_comm]
  rw [← ZMod.natCast_eq_zero_iff, ← hmul_eq, mul_eq_zero, or_iff_right hP_ne]

/-- Exact elementary bound `Ñ(S) ≤ |S| · B^(|S| - 1)` for `S ⊆ [1, B]`. -/
theorem sparse_prod_numerator_bound (hsub : S ⊆ Icc 1 B) :
    sparseProdNumerator S ≤ S.card * B ^ (S.card - 1) := by
  calc
    sparseProdNumerator S
        = ∑ j ∈ S, ∏ i ∈ S.erase j, i := rfl
    _ ≤ ∑ j ∈ S, B ^ (S.card - 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        calc
          ∏ i ∈ S.erase j, i
              ≤ ∏ _i ∈ S.erase j, B :=
                Finset.prod_le_prod' fun i hi =>
                  (mem_Icc.mp (hsub (mem_of_mem_erase hi))).2
          _ = B ^ (S.erase j).card := Finset.prod_const B
          _ = B ^ (S.card - 1) := by rw [Finset.card_erase_of_mem hj]
    _ = S.card * B ^ (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Zero-exception sparse floor: if `s * B^(s - 1) < q`, then every nonempty zero-sum
subset `S ⊆ [1, b]` (with `b < q` and `b ≤ B`) has cardinality strictly greater than `s`. -/
theorem zero_exception_sparse_floor (hp : q.Prime) (hbq : b < q) (hbB : b ≤ B)
    (hsub : S ⊆ Icc 1 b) (hne : S.Nonempty)
    (hz : (∑ j ∈ S, (j : ZMod q)⁻¹) = 0)
    (hbound : s * B ^ (s - 1) < q) :
    s < S.card := by
  by_contra hnot
  have hle : S.card ≤ s := Nat.le_of_not_lt hnot
  have hsubB : S ⊆ Icc 1 B := hsub.trans (Icc_subset_Icc_right hbB)
  have hBpos : 1 ≤ B := by
    obtain ⟨j₀, hj₀⟩ := hne
    exact (mem_Icc.mp (hsubB hj₀)).1.trans (mem_Icc.mp (hsubB hj₀)).2
  have hpos : 0 < sparseProdNumerator S := sparse_prod_numerator_pos hne hsubB
  have hlt : sparseProdNumerator S < q :=
    calc
      sparseProdNumerator S
          ≤ S.card * B ^ (S.card - 1) := sparse_prod_numerator_bound hsubB
      _ ≤ s * B ^ (s - 1) :=
          Nat.mul_le_mul hle (Nat.pow_le_pow_right hBpos (Nat.sub_le_sub_right hle 1))
      _ < q := hbound
  have hdvd : q ∣ sparseProdNumerator S :=
    (sparse_prod_numerator_zero_iff hp hbq hsub).mp hz
  exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd

/-- Universal analytic threshold for the 3× zero-exception sparse floor:
for every `A ≥ 1` and every `M` with `log M > e` (i.e., `M ≥ 16`),
`r_sparse * B ^ (r_sparse - 1) < √M` where `B = ⌊(log M) ^ A⌋₊` and
`r_sparse = ⌊log M / (2 A log log M)⌋₊`. -/
theorem asymmetric_sparse_floor_threshold {A : ℝ} (hA : 1 ≤ A) (hM : Real.exp 1 < Real.log M) :
    let B := ⌊(Real.log M) ^ A⌋₊
    let r := sparseRadius A M
    ((r * B ^ (r - 1) : ℕ) : ℝ) < Real.sqrt M := by
  intro B r
  have hx_pos : 0 < Real.log M := lt_trans (Real.exp_pos 1) hM
  have hlx_gt1 : 1 < Real.log (Real.log M) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hM
  have hlx_pos : 0 < Real.log (Real.log M) := lt_trans zero_lt_one hlx_gt1
  have hM_pos : 0 < (M : ℝ) := by
    by_contra h
    push Not at h
    have : M = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg M)
    rw [this, Nat.cast_zero, Real.log_zero] at hx_pos
    exact lt_irrefl 0 hx_pos
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  by_cases hr0 : r = 0
  · simp [hr0, hsqrt_pos]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hr_le : (r : ℝ) ≤ Real.log M / (2 * A * Real.log (Real.log M)) :=
      Nat.floor_le (by positivity)
    have hdenom_gt1 : 1 < 2 * A * Real.log (Real.log M) := by nlinarith
    have hr_lt_x : (r : ℝ) < Real.log M :=
      lt_of_le_of_lt hr_le (div_lt_self hx_pos hdenom_gt1)
    have hB_ge1 : 1 ≤ B := by
      have : (1 : ℝ) ≤ (Real.log M) ^ A :=
        Real.one_le_rpow (le_trans (le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)) hM.le)
          (le_trans zero_le_one hA)
      exact Nat.le_floor (by simpa using this)
    have hB_le : (B : ℝ) ≤ (Real.log M) ^ A := Nat.floor_le (by positivity)
    have hlhs_pos : 0 < ((r * B ^ (r - 1) : ℕ) : ℝ) := by
      have hBpos : 0 < B := hB_ge1
      exact_mod_cast Nat.mul_pos hr_pos (Nat.pow_pos hBpos)
    suffices hlog : Real.log ((r * B ^ (r - 1) : ℕ) : ℝ) < Real.log (Real.sqrt M) by
      exact (Real.log_lt_log_iff hlhs_pos hsqrt_pos).mp hlog
    rw [Real.log_sqrt (le_of_lt hM_pos)]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog_r : Real.log (r : ℝ) < Real.log (Real.log M) :=
      Real.log_lt_log (by positivity) hr_lt_x
    have hlog_B : Real.log (B : ℝ) ≤ A * Real.log (Real.log M) := by
      calc
        Real.log (B : ℝ) ≤ Real.log ((Real.log M) ^ A) :=
          Real.log_le_log (by positivity) hB_le
        _ = A * Real.log (Real.log M) := Real.log_rpow hx_pos A
    have hcast_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub hr_pos
    have hmul_B : ((r - 1 : ℕ) : ℝ) * Real.log (B : ℝ) ≤ ((r : ℝ) - 1) * (A * Real.log (Real.log M)) := by
      rw [hcast_sub]
      have hsub_nn : 0 ≤ (r : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
        linarith
      exact mul_le_mul_of_nonneg_left hlog_B hsub_nn
    have h_rA : (r : ℝ) * (A * Real.log (Real.log M)) ≤ Real.log M / 2 := by
      have hpos_d : 0 < 2 * A * Real.log (Real.log M) := by positivity
      have := (le_div_iff₀ hpos_d).mp hr_le
      linarith
    have h_1mA : (1 - A) * Real.log (Real.log M) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hlx_pos)
    have hcomb :
        Real.log (Real.log M) + ((r : ℝ) - 1) * (A * Real.log (Real.log M)) =
          (r : ℝ) * (A * Real.log (Real.log M)) + (1 - A) * Real.log (Real.log M) := by
      ring
    linarith

/-- Two-value endpoint collapse: for any `L < M`, `q > 0`, and `b = M / q`,
the lower endpoint quotient `L / q` takes at most two integer values,
namely `L * b / M` and `L * b / M + 1`. -/
theorem floor_lower_at_most_two (hLM : L < M) (hq : 0 < q) (hb : M / q = b) :
    L / q = L * b / M ∨ L / q = L * b / M + 1 := by
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le L) hLM
  have hqb : q * b ≤ M := by
    rw [← hb]
    exact Nat.mul_div_le M q
  have hqb_succ : M < q * (b + 1) := by
    rw [← hb]
    exact Nat.lt_mul_div_succ M hq
  have hlo : L * b / M ≤ L / q := by
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
      have hL_lt : L < q * (L / q + 1) := Nat.lt_mul_div_succ L hq
      have hLb_lt : L * b < M * (L / q + 1) :=
        calc
          L * b < (q * (L / q + 1)) * b := Nat.mul_lt_mul_of_pos_right hL_lt hbpos
          _ = (q * b) * (L / q + 1) := by ring
          _ ≤ M * (L / q + 1) := Nat.mul_le_mul_right _ hqb
      have hdiv_lt : L * b / M < L / q + 1 := Nat.div_lt_of_lt_mul hLb_lt
      omega
  have hhi : L / q ≤ L * b / M + 1 := by
    have hLb_succ : L * b < M * (L * b / M + 1) := Nat.lt_mul_div_succ (L * b) hMpos
    have hL_b1 : L * (b + 1) < M * (L * b / M + 2) := by
      calc
        L * (b + 1) = L * b + L := by ring
        _ < M * (L * b / M + 1) + M := Nat.add_lt_add hLb_succ hLM
        _ = M * (L * b / M + 2) := by ring
    have hML : M * L < M * (q * (L * b / M + 2)) :=
      calc
        M * L = L * M := by ring
        _ ≤ L * (q * (b + 1)) := Nat.mul_le_mul_left L (le_of_lt hqb_succ)
        _ = q * (L * (b + 1)) := by ring
        _ < q * (M * (L * b / M + 2)) := Nat.mul_lt_mul_of_pos_left hL_b1 hq
        _ = M * (q * (L * b / M + 2)) := by ring
    have hL_lt_q : L < q * (L * b / M + 2) := Nat.lt_of_mul_lt_mul_left hML
    have hdiv_lt : L / q < L * b / M + 2 := Nat.div_lt_of_lt_mul hL_lt_q
    omega
  omega

/-- Immediate neighbor pins generated by omitting a multiple `q * j`. -/
def neighborPins (q j : ℕ) : Finset ℕ :=
  {q * j - 1, q * j + 1}

/-- For any prime (indeed any integer) `q ≥ 3`, the neighbor pin sets `{q * j₁ - 1, q * j₁ + 1}`
and `{q * j₂ - 1, q * j₂ + 1}` for distinct cofactors `j₁ < j₂` are pairwise disjoint. -/
theorem disjoint_sparse_neighbor_pins {j₁ j₂ : ℕ} (hq : 3 ≤ q) (h12 : j₁ < j₂) :
    Disjoint (neighborPins q j₁) (neighborPins q j₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [neighborPins, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  have hstep : q * j₁ + q ≤ q * j₂ := by
    have hsucc : j₁ + 1 ≤ j₂ := Nat.succ_le_of_lt h12
    calc
      q * j₁ + q = q * (j₁ + 1) := by ring
      _ ≤ q * j₂ := Nat.mul_le_mul_left q hsucc
  omega

end

end Erdos287.Scheme20Row
