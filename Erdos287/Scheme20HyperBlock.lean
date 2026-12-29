import Erdos287.Scheme19RowPrices
import Erdos287.Scheme18HyperResolution
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Scheme 20 Prototype: Multi-Row Block Tensor Projection & High-Prime Diagnostics

Draft Lean 4 / Mathlib4 formalization prepared in Round 2 (Direction 2) of the
Erdős Problem #287 research program (`Project522`).

Contents:
1. `linkView_high_empty` and `netPrice_high_const`: exact proof that `Scheme19Row.linkView`
   is identically empty between high primes `p, q > √M`, reducing `netPrice` to a row-constant.
2. `tTriple_gl2_equiv`: exact `GL₂(ℤ)` matrix equivalence between the minimal forbidden
   triple tensor `T_triple` and `GHZ₂`, with verified unimodular determinants `±1` and
   explicit integer inverses.
3. `blockReduce` and `blockFamilyReduce`: exact multi-row block tensor projection operator
   on finite row blocks `B ⊆ P` and internal edges `EB ⊆ F`, with soundness (`blockReduce_iff`),
   monotonicity (`blockReduce_mono`), finite termination (`blockReduce_fixed_point`), and
   dominance over binary `hyper_unit_propagation` (`blockReduce_unit_propagation`).
-/

namespace Erdos287.Scheme20Block

open Finset Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global Scheme19Row
open scoped Classical
noncomputable section

set_option maxHeartbeats 850000

/-! ## Part 1: Zero High-High Coupling in `Scheme19Row.LinkPrice` -/

/-- For any primes (in fact any naturals) `p, q > √M`, no cofactor `k` can satisfy
`q * k ∈ U ⊆ [L/p + 1, M/p]`, because `p * q > M`. Hence `linkView p q U = ∅`.
(Note: the conclusion holds even without `p ≠ q`.) -/
theorem linkView_high_empty {M L p q : ℕ} {U : Finset ℕ}
    (hp : M.sqrt < p) (hq : M.sqrt < q) (_ne : p ≠ q)
    (sub : U ⊆ Icc (L / p + 1) (M / p)) :
    linkView p q U = ∅ := by
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp
  have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  rw [linkView, mem_cofactorSet hq_pos] at hk
  have hU : k * q ∈ U := (mem_filter.mp hk).1
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (sub hU)
  have hk_pos : 0 < k := by
    by_contra h0
    have hz : k = 0 := Nat.eq_zero_of_not_pos h0
    subst hz
    simp at hlo
  have hprod_le : k * q * p ≤ M := (Nat.le_div_iff_mul_le hp_pos).mp hhi
  have hpq_gt : M < p * q := by
    have hsq : M < (M.sqrt + 1) * (M.sqrt + 1) := by
      have := Nat.lt_succ_sqrt M
      exact this
    have hle : (M.sqrt + 1) * (M.sqrt + 1) ≤ p * q :=
      Nat.mul_le_mul hp hq
    exact lt_of_lt_of_le hsq hle
  have hqp_le : p * q ≤ k * q * p := by
    calc
      p * q = 1 * q * p := by ring
      _ ≤ k * q * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_right q hk_pos)
  exact (lt_of_lt_of_le hpq_gt (hqp_le.trans hprod_le)).false

/-- On any row set `P` consisting purely of high primes `> √M`, `netPrice` is
independent of the chosen pattern `U`, reducing to a zero-sum row constant. -/
theorem netPrice_high_const {M L : ℕ} {P : Finset ℕ} {φ : LinkPrice} {p : ℕ} {U : Finset ℕ}
    (high : ∀ r ∈ P, M.sqrt < r) (hp : p ∈ P)
    (sub : U ⊆ Icc (L / p + 1) (M / p)) :
    netPrice P φ p U = ∑ q ∈ P, (φ p q ∅ - φ q p ∅) := by
  unfold netPrice
  refine sum_congr rfl fun q hq => ?_
  by_cases hne : p = q
  · subst hne
    have : linkView p p U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hp_pos : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (high p hp)
      rw [linkView, mem_cofactorSet hp_pos] at hk
      exact (mem_filter.mp hk).2 (dvd_mul_left p k)
    rw [this]
  · rw [linkView_high_empty (high p hp) (high q hq) hne sub]

/-! ## Part 2: Exact `GL₂(ℤ)` Equivalence Between `T_triple` and `GHZ₂` -/

/-- Indicator tensor of the minimal forbidden triple `{0,1}³ \ {(1,1,1)}`. -/
def tTriple (i₁ i₂ i₃ : Fin 2) : ℤ :=
  if i₁ = 1 ∧ i₂ = 1 ∧ i₃ = 1 then 0 else 1

/-- Indicator tensor of `GHZ₂ = e₀₀₀ + e₁₁₁`. -/
def ghz2 (j₁ j₂ j₃ : Fin 2) : ℤ :=
  if j₁ = j₂ ∧ j₂ = j₃ then 1 else 0

/-- Local unimodular matrices `A₁, A₂, A₃ ∈ GL₂(ℤ)` witnessing
`T_triple = (A₁ ⊗ A₂ ⊗ A₃) · GHZ₂`. -/
def tMat1 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![1, 1]]
def tMat2 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![1, 1]]
def tMat3 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![1, -1]]

def tMat1Inv : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![-1, 1]]
def tMat2Inv : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![-1, 1]]
def tMat3Inv : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![1, -1]]

/-- Action of a triple of `2 × 2` integer matrices on a 3-tensor over `ℤ`. -/
def applyLocal3 (A₁ A₂ A₃ : Matrix (Fin 2) (Fin 2) ℤ)
    (T : Fin 2 → Fin 2 → Fin 2 → ℤ) (i₁ i₂ i₃ : Fin 2) : ℤ :=
  ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ∑ j₃ : Fin 2,
    A₁ i₁ j₁ * A₂ i₂ j₂ * A₃ i₃ j₃ * T j₁ j₂ j₃

/-- Exact `GL₂(ℤ)` equivalence between `T_triple` and `GHZ₂`, including verified
determinants `(+1, +1, -1)` and exact integer inverses. -/
theorem tTriple_gl2_equiv :
    tMat1.det = 1 ∧ tMat2.det = 1 ∧ tMat3.det = -1 ∧
    tMat1 * tMat1Inv = 1 ∧ tMat2 * tMat2Inv = 1 ∧ tMat3 * tMat3Inv = 1 ∧
    ∀ i₁ i₂ i₃ : Fin 2, applyLocal3 tMat1 tMat2 tMat3 ghz2 i₁ i₂ i₃ = tTriple i₁ i₂ i₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Matrix.det (Matrix.of ![![(1 : ℤ), 0], ![1, 1]]) = 1
    rw [Matrix.det_fin_two_of]; norm_num
  · change Matrix.det (Matrix.of ![![(1 : ℤ), 0], ![1, 1]]) = 1
    rw [Matrix.det_fin_two_of]; norm_num
  · change Matrix.det (Matrix.of ![![(1 : ℤ), 0], ![1, -1]]) = -1
    rw [Matrix.det_fin_two_of]; norm_num
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [tMat1, tMat1Inv]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [tMat2, tMat2Inv]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [tMat3, tMat3Inv]
  · intro i₁ i₂ i₃
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
      simp [applyLocal3, tMat1, tMat2, tMat3, ghz2, tTriple, Fin.sum_univ_two]

/-! ## Part 3: Multi-Row Block Tensor Projection (`blockReduce`) -/

variable {E P S : Type*} [DecidableEq P] [DecidableEq S]
    {rows : E → Finset P} {site : E → P → S}
    {B : Finset P} {EB : Finset E}
    {a b : P → Finset (Finset S)}

/-- A pattern `U` at row `p ∈ B` survives exact projection of the block constraint tensor
on `(B, EB)` iff it extends to a simultaneous assignment inside `∏_{q ∈ B} a q` that hits
every internal edge `e ∈ EB` at some row `q ∈ B ∩ rows e`. -/
def BlockExtendable (rows : E → Finset P) (site : E → P → S)
    (B : Finset P) (EB : Finset E) (a : P → Finset (Finset S))
    (p : P) (U : Finset S) : Prop :=
  ∃ f : P → Finset S,
    f p = U ∧
    (∀ q ∈ B, f q ∈ a q) ∧
    (∀ e ∈ EB, ∃ q ∈ B, q ∈ rows e ∧ site e q ∈ f q)

/-- Exact single-block tensor projection operator. Rows outside `B` are left untouched. -/
def blockReduce (rows : E → Finset P) (site : E → P → S)
    (B : Finset P) (EB : Finset E) (a : P → Finset (Finset S))
    (p : P) : Finset (Finset S) :=
  if p ∈ B then (a p).filter (BlockExtendable rows site B EB a p) else a p

omit [DecidableEq S] in
theorem blockReduce_subset (rows : E → Finset P) (site : E → P → S)
    (B : Finset P) (EB : Finset E) (a : P → Finset (Finset S)) :
    blockReduce rows site B EB a ≤ a := by
  intro p
  unfold blockReduce
  split_ifs
  · exact filter_subset _ _
  · exact Subset.rfl

omit [DecidableEq S] in
theorem blockReduce_mono (rows : E → Finset P) (site : E → P → S)
    (B : Finset P) (EB : Finset E) :
    Monotone (blockReduce rows site B EB) := by
  intro x y le p U hU
  unfold blockReduce at hU ⊢
  split_ifs at hU ⊢ with hp
  · obtain ⟨hUx, f, hfp, hfq, hfe⟩ := mem_filter.mp hU
    exact mem_filter.mpr ⟨le p hUx, f, hfp, fun q hq => le q (hfq q hq), hfe⟩
  · exact le p hU

omit [DecidableEq S] in
/-- Exact soundness: `blockReduce` preserves `Realizable` whenever every edge in `EB`
has all of its incident rows inside `B`. -/
theorem blockReduce_iff (internal : ∀ e ∈ EB, rows e ⊆ B) :
    Realizable rows site (blockReduce rows site B EB a) ↔ Realizable rows site a := by
  constructor
  · rintro ⟨f, ok, hits⟩
    exact ⟨f, fun p => blockReduce_subset rows site B EB a p (ok p), hits⟩
  · rintro ⟨f, ok, hits⟩
    refine ⟨f, fun p => ?_, hits⟩
    unfold blockReduce
    split_ifs with hp
    · refine mem_filter.mpr ⟨ok p, f, rfl, fun q _ => ok q, fun e he => ?_⟩
      obtain ⟨q, hq, hsite⟩ := hits e
      exact ⟨q, internal e he hq, hq, hsite⟩
    · exact ok p

omit [DecidableEq S] in
theorem blockReduce_iterate_iff (internal : ∀ e ∈ EB, rows e ⊆ B) (n : ℕ) :
    Realizable rows site ((blockReduce rows site B EB)^[n] a) ↔ Realizable rows site a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', blockReduce_iff internal, ih]

/-- Finite termination at a fixpoint, analogous to `Scheme18Global.hyper_fixed_point`. -/
theorem blockReduce_fixed_point [Fintype P]
    (rows : E → Finset P) (site : E → P → S)
    (B : Finset P) (EB : Finset E) (internal : ∀ e ∈ EB, rows e ⊆ B)
    (a : P → Finset (Finset S)) :
    ∃ n ≤ ∑ p, (a p).card,
      let b := (blockReduce rows site B EB)^[n] a
      blockReduce rows site B EB b = b ∧
      (Realizable rows site b ↔ Realizable rows site a) := by
  suffices more : ∀ N : ℕ, ∀ c : P → Finset (Finset S), (∑ p, (c p).card) ≤ N →
      ∃ n ≤ N, blockReduce rows site B EB ((blockReduce rows site B EB)^[n] c) =
        (blockReduce rows site B EB)^[n] c by
    obtain ⟨n, hn, hfix⟩ := more _ a le_rfl
    exact ⟨n, hn, hfix, blockReduce_iterate_iff internal n⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro c hz
    let d := blockReduce rows site B EB c
    by_cases eq : d = c
    · exact ⟨0, Nat.zero_le _, eq⟩
    have dec : (∑ p, (d p).card) < ∑ p, (c p).card := by
      have ub : d ≤ c := blockReduce_subset rows site B EB c
      obtain ⟨p, hp⟩ := Function.ne_iff.mp eq
      exact sum_lt_sum (fun i _ => card_le_card (ub i))
        ⟨p, mem_univ _, card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ub p, hp⟩)⟩
    obtain ⟨n, hn, hfix⟩ := ih _ (dec.trans_le hz) d le_rfl
    exact ⟨n + 1, by omega, by rw [Function.iterate_succ_apply]; exact hfix⟩

/-- Dominance over 1-site binary unit propagation: whenever an edge `e ∈ EB` has
`rows e = {p, q}` with `p, q ∈ B` and `site e p` is unit-banned on row `p`, every
surviving pattern `V ∈ blockReduce rows site B EB a q` must contain `site e q`. -/
theorem blockReduce_unit_propagation {e : E} {p q : P}
    (pair : rows e = {p, q}) (he : e ∈ EB) (hpB : p ∈ B) (hqB : q ∈ B)
    (ub : UnitBan a p (site e p)) :
    ∀ V ∈ blockReduce rows site B EB a q, site e q ∈ V := by
  intro V hV
  unfold blockReduce at hV
  simp only [hqB, ↓reduceIte, mem_filter] at hV
  obtain ⟨_, f, hfq, hmem, hhits⟩ := hV
  obtain ⟨r, _, hr_rows, hsite⟩ := hhits e he
  rw [pair, mem_insert, mem_singleton] at hr_rows
  rcases hr_rows with rfl | rfl
  · exact (unit_ban_iff.mp ub (f r) (hmem r hpB) hsite).elim
  · rw [← hfq]; exact hsite

/-! ## Part 4: Simultaneous Multi-Block Sweep (`blockFamilyReduce`) -/

/-- Intersect the projections from every block `(B, EB) ∈ blocks`. This formalizes
one simultaneous round of `BT2` / `BT3` in `dir2_r2_block_dual.py`. -/
def blockFamilyReduce (rows : E → Finset P) (site : E → P → S)
    (blocks : Finset (Finset P × Finset E)) (a : P → Finset (Finset S))
    (p : P) : Finset (Finset S) :=
  (a p).filter fun U => ∀ blk ∈ blocks, p ∈ blk.1 →
    BlockExtendable rows site blk.1 blk.2 a p U

omit [DecidableEq S] in
theorem blockFamilyReduce_subset (rows : E → Finset P) (site : E → P → S)
    (blocks : Finset (Finset P × Finset E)) (a : P → Finset (Finset S)) :
    blockFamilyReduce rows site blocks a ≤ a :=
  fun _ => filter_subset _ _

omit [DecidableEq S] in
theorem blockFamilyReduce_mono (rows : E → Finset P) (site : E → P → S)
    (blocks : Finset (Finset P × Finset E)) :
    Monotone (blockFamilyReduce rows site blocks) := by
  intro x y le p U hU
  obtain ⟨hUx, hAll⟩ := mem_filter.mp hU
  refine mem_filter.mpr ⟨le p hUx, fun blk hblk hp => ?_⟩
  obtain ⟨f, hfp, hfq, hfe⟩ := hAll blk hblk hp
  exact ⟨f, hfp, fun q hq => le q (hfq q hq), hfe⟩

omit [DecidableEq S] in
theorem blockFamilyReduce_iff {blocks : Finset (Finset P × Finset E)}
    (internal : ∀ blk ∈ blocks, ∀ e ∈ blk.2, rows e ⊆ blk.1) :
    Realizable rows site (blockFamilyReduce rows site blocks a) ↔ Realizable rows site a := by
  constructor
  · rintro ⟨f, ok, hits⟩
    exact ⟨f, fun p => blockFamilyReduce_subset rows site blocks a p (ok p), hits⟩
  · rintro ⟨f, ok, hits⟩
    refine ⟨f, fun p => mem_filter.mpr ⟨ok p, fun blk hblk _ => ?_⟩, hits⟩
    refine ⟨f, rfl, fun q _ => ok q, fun e he => ?_⟩
    obtain ⟨q, hq, hsite⟩ := hits e
    exact ⟨q, internal blk hblk e he hq, hq, hsite⟩

theorem blockFamilyReduce_fixed_point [Fintype P]
    (rows : E → Finset P) (site : E → P → S)
    (blocks : Finset (Finset P × Finset E))
    (internal : ∀ blk ∈ blocks, ∀ e ∈ blk.2, rows e ⊆ blk.1)
    (a : P → Finset (Finset S)) :
    ∃ n ≤ ∑ p, (a p).card,
      let b := (blockFamilyReduce rows site blocks)^[n] a
      blockFamilyReduce rows site blocks b = b ∧
      (Realizable rows site b ↔ Realizable rows site a) := by
  have iter_iff : ∀ n : ℕ,
      Realizable rows site ((blockFamilyReduce rows site blocks)^[n] a) ↔
        Realizable rows site a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', blockFamilyReduce_iff internal, ih]
  suffices more : ∀ N : ℕ, ∀ c : P → Finset (Finset S), (∑ p, (c p).card) ≤ N →
      ∃ n ≤ N, blockFamilyReduce rows site blocks ((blockFamilyReduce rows site blocks)^[n] c) =
        (blockFamilyReduce rows site blocks)^[n] c by
    obtain ⟨n, hn, hfix⟩ := more _ a le_rfl
    exact ⟨n, hn, hfix, iter_iff n⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro c hz
    let d := blockFamilyReduce rows site blocks c
    by_cases eq : d = c
    · exact ⟨0, Nat.zero_le _, eq⟩
    have dec : (∑ p, (d p).card) < ∑ p, (c p).card := by
      have ub : d ≤ c := blockFamilyReduce_subset rows site blocks c
      obtain ⟨p, hp⟩ := Function.ne_iff.mp eq
      exact sum_lt_sum (fun i _ => card_le_card (ub i))
        ⟨p, mem_univ _, card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ub p, hp⟩)⟩
    obtain ⟨n, hn, hfix⟩ := ih _ (dec.trans_le hz) d le_rfl
    exact ⟨n + 1, by omega, by rw [Function.iterate_succ_apply]; exact hfix⟩

end
end Erdos287.Scheme20Block
