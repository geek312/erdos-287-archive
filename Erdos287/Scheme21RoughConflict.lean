/-
  Scheme21RoughConflict.lean
  ---------------------------------------------------------------------------
  Erdos Problem #287 (Project 522 / Scheme 21, Round 4 Direction R4-B)
  Bipartite rough-prime divisibility structure of nonlinear cross-divisible
  clusters, additive-multiplicative spacing bounds, sharp global span
  thresholds (including the AM-GM refinement), exact prime-power log-sum
  counting inequalities, threshold split lower bounds, sparse-multiplicity
  Omega(m log m) conditional bounds, and pairwise GCD vs gap inequalities.
-/

import Erdos287.Scheme20CrossScale

namespace Erdos287.Scheme21RoughConflict

open scoped BigOperators
open Erdos287.Scheme20Nonlinear
open Erdos287.Scheme20CrossScale

/-! ## 1. Bipartite Divisibility Sets `I(d)`, `J(d)`, and Rectangle Law -/

/-- Row divisibility set `I(d) = {i : Fin m | d ∣ X_i}`. -/
def rowDivSet {m : ℕ} (C : CrossDivisibleCluster m) (d : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => d ∣ C.X i)

/-- Column divisibility set `J(d) = {j : Fin m | d ∣ Y_j}`. -/
def colDivSet {m : ℕ} (C : CrossDivisibleCluster m) (d : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => d ∣ C.Y j)

/-- Gap divisibility set `{(i, j) | d ∣ h_{ij}}`. -/
def gapDivSet {m : ℕ} (C : CrossDivisibleCluster m) (d : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => d ∣ C.gap p.1 p.2)

/-- Exact bipartite membership: `d ∣ h_{ij} ↔ i ∈ I(d) ∧ j ∈ J(d)`. -/
theorem mem_gapDivSet_iff {m : ℕ} (C : CrossDivisibleCluster m) (d : ℕ) (p : Fin m × Fin m) :
    p ∈ gapDivSet C d ↔ p.1 ∈ rowDivSet C d ∧ p.2 ∈ colDivSet C d := by
  simp only [gapDivSet, rowDivSet, colDivSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact C.dvd_gap_iff d p.1 p.2

/-- Exact bipartite product decomposition of the gap divisibility set. -/
theorem gapDivSet_eq_product {m : ℕ} (C : CrossDivisibleCluster m) (d : ℕ) :
    gapDivSet C d = rowDivSet C d ×ˢ colDivSet C d := by
  ext p
  rw [Finset.mem_product]
  exact mem_gapDivSet_iff C d p

/-- The number of gaps divisible by `d` equals `|I(d)| * |J(d)|`. -/
theorem card_gapDivSet {m : ℕ} (C : CrossDivisibleCluster m) (d : ℕ) :
    (gapDivSet C d).card = (rowDivSet C d).card * (colDivSet C d).card := by
  rw [gapDivSet_eq_product, Finset.card_product]

/-- Any two elements `i1 < i2` in `I(d)` satisfy `d ∣ X_{i2} - X_{i1}`. -/
theorem rowDivSet_dvd_diff {m : ℕ} (C : CrossDivisibleCluster m) (d : ℕ)
    {i1 i2 : Fin m} (_hlt : i1 < i2) (h1 : i1 ∈ rowDivSet C d) (h2 : i2 ∈ rowDivSet C d) :
    d ∣ C.X i2 - C.X i1 := by
  have hx1 : d ∣ C.X i1 := (Finset.mem_filter.mp h1).2
  have hx2 : d ∣ C.X i2 := (Finset.mem_filter.mp h2).2
  exact Nat.dvd_sub hx2 hx1

/-- Any two elements `j1 < j2` in `J(d)` satisfy `d ∣ Y_{j2} - Y_{j1}`. -/
theorem colDivSet_dvd_diff {m : ℕ} (C : CrossDivisibleCluster m) (d : ℕ)
    {j1 j2 : Fin m} (_hlt : j1 < j2) (h1 : j1 ∈ colDivSet C d) (h2 : j2 ∈ colDivSet C d) :
    d ∣ C.Y j2 - C.Y j1 := by
  have hy1 : d ∣ C.Y j1 := (Finset.mem_filter.mp h1).2
  have hy2 : d ∣ C.Y j2 := (Finset.mem_filter.mp h2).2
  exact Nat.dvd_sub hy2 hy1

/-! ## 2. Additive-Multiplicative Spacing Bounds -/

/-- General spacing lemma: if pairwise differences of a strictly monotone sequence
    on a finite set `S ⊆ [lo, hi]` are divisible by `d`, then `(|S| - 1) * d ≤ f hi - f lo`. -/
lemma finset_card_sub_one_mul_le {m : ℕ} {S : Finset (Fin m)} {f : Fin m → ℕ} {d : ℕ}
    (hf : StrictMono f)
    (hdiff : ∀ a ∈ S, ∀ b ∈ S, a < b → d ∣ f b - f a) :
    ∀ {lo hi : Fin m}, (∀ x ∈ S, lo ≤ x ∧ x ≤ hi) →
      (S.card - 1) * d ≤ f hi - f lo := by
  induction hn : S.card generalizing S with
  | zero =>
    intro lo hi _
    simp
  | succ k ih =>
    intro lo hi hbnd
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let mx := S.max' hne
    have hmx_mem : mx ∈ S := S.max'_mem hne
    have hmx_le : mx ≤ hi := (hbnd mx hmx_mem).2
    cases k with
    | zero =>
      simp
    | succ k' =>
      let S' := S.erase mx
      have hcard' : S'.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hmx_mem, hn]
        omega
      have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
      let mx' := S'.max' hne'
      have hmx'_mem' : mx' ∈ S' := S'.max'_mem hne'
      have hmx'_mem : mx' ∈ S := Finset.mem_of_mem_erase hmx'_mem'
      have hmx'_ne : mx' ≠ mx := (Finset.mem_erase.mp hmx'_mem').1
      have hmx'_le : mx' ≤ mx := S.le_max' mx' hmx'_mem
      have hmx'_lt : mx' < mx := lt_of_le_of_ne hmx'_le hmx'_ne
      have hdiff' : ∀ a ∈ S', ∀ b ∈ S', a < b → d ∣ f b - f a :=
        fun a ha b hb hab => hdiff a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
      have hbnd' : ∀ x ∈ S', lo ≤ x ∧ x ≤ mx' := fun x hx =>
        ⟨(hbnd x (Finset.mem_of_mem_erase hx)).1, S'.le_max' x hx⟩
      have hrec : (k' + 1 - 1) * d ≤ f mx' - f lo := ih hdiff' hcard' hbnd'
      have hstep_dvd : d ∣ f mx - f mx' := hdiff mx' hmx'_mem mx hmx_mem hmx'_lt
      have hstep_pos : 0 < f mx - f mx' := Nat.sub_pos_of_lt (hf hmx'_lt)
      have hstep : d ≤ f mx - f mx' := Nat.le_of_dvd hstep_pos hstep_dvd
      have hlo_le : f lo ≤ f mx' := hf.monotone (hbnd mx' hmx'_mem).1
      have hmx'_f_le : f mx' ≤ f mx := le_of_lt (hf hmx'_lt)
      have hmx_f_le : f mx ≤ f hi := hf.monotone hmx_le
      have hrec' : k' * d ≤ f mx' - f lo := by simpa using hrec
      have hgoal_eq : (k' + 1 + 1 - 1) * d = k' * d + d := by
        show (k' + 1) * d = k' * d + d
        ring
      rw [hgoal_eq]
      omega

/-- Row spacing bound: `(|I(d)| - 1) * d ≤ X_{m-1} - X_0`. -/
theorem rowDivSet_spacing_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) (d : ℕ) :
    ((rowDivSet C d).card - 1) * d ≤
      C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.X ⟨0, hm⟩ := by
  apply finset_card_sub_one_mul_le C.X_strictMono
  · intro a ha b hb hab
    exact rowDivSet_dvd_diff C d hab ha hb
  · intro x _
    exact ⟨Nat.zero_le x.val, Nat.le_sub_one_of_lt x.isLt⟩

/-- Column spacing bound: `(|J(d)| - 1) * d ≤ Y_{m-1} - Y_0`. -/
theorem colDivSet_spacing_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) (d : ℕ) :
    ((colDivSet C d).card - 1) * d ≤
      C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.Y ⟨0, hm⟩ := by
  apply finset_card_sub_one_mul_le C.Y_strictMono
  · intro a ha b hb hab
    exact colDivSet_dvd_diff C d hab ha hb
  · intro x _
    exact ⟨Nat.zero_le x.val, Nat.le_sub_one_of_lt x.isLt⟩

/-- If `d` divides at least two distinct `X_i`, then `d ≤ X_{m-1} - X_0`. -/
theorem two_le_rowDivSet_le_Xspan {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) {d : ℕ}
    (h2 : 2 ≤ (rowDivSet C d).card) :
    d ≤ C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.X ⟨0, hm⟩ := by
  have hsp := rowDivSet_spacing_le hm C d
  have h1 : 1 * d ≤ ((rowDivSet C d).card - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

/-- If `d` divides at least two distinct `Y_j`, then `d ≤ Y_{m-1} - Y_0`. -/
theorem two_le_colDivSet_le_Yspan {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) {d : ℕ}
    (h2 : 2 ≤ (colDivSet C d).card) :
    d ≤ C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.Y ⟨0, hm⟩ := by
  have hsp := colDivSet_spacing_le hm C d
  have h1 : 1 * d ≤ ((colDivSet C d).card - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

/-! ## 3. Sharp Global Span Bounds and Large-Divisor Thresholds -/

/-- `X_{m-1} - X_0 < h_{0,0} = Y_0 - X_0`. -/
theorem Xspan_lt_gap00 {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.X ⟨0, hm⟩ < C.gap ⟨0, hm⟩ ⟨0, hm⟩ := by
  dsimp [CrossDivisibleCluster.gap]
  have hsep : C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ < C.Y ⟨0, hm⟩ :=
    C.sep ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩
  have hle : C.X ⟨0, hm⟩ ≤ C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
    C.X_strictMono.monotone (Nat.zero_le _)
  omega

/-- `Y_{m-1} - Y_0 < h_{m-1,m-1} = Y_{m-1} - X_{m-1}`. -/
theorem Yspan_lt_gapmm {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.Y ⟨0, hm⟩ <
      C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  dsimp [CrossDivisibleCluster.gap]
  have hsep : C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ < C.Y ⟨0, hm⟩ :=
    C.sep ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩
  have hle : C.Y ⟨0, hm⟩ ≤ C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
    C.Y_strictMono.monotone (Nat.zero_le _)
  omega

/-- `(m + 1) * h_{0,0} ≤ Y_0`. -/
theorem gap00_mul_m_succ_le_Y0 {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    (m + 1) * C.gap ⟨0, hm⟩ ⟨0, hm⟩ ≤ C.Y ⟨0, hm⟩ := by
  let i0 : Fin m := ⟨0, hm⟩
  have hK : m ≤ quotK C i0 i0 := by
    have := quotK_ge_index_bound C i0 i0
    simpa [i0] using this
  have hK1 : m + 1 ≤ quotK C i0 i0 + 1 := Nat.succ_le_succ hK
  calc
    (m + 1) * C.gap i0 i0 ≤ (quotK C i0 i0 + 1) * C.gap i0 i0 := Nat.mul_le_mul_right _ hK1
    _ = C.Y i0 := quotK_succ_mul_gap C i0 i0

/-- `(m + 1) * h_{m-1,m-1} ≤ Y_{m-1}`. -/
theorem gapmm_mul_m_succ_le_Ym {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    (m + 1) * C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤
      C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  let im : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hK : m ≤ quotK C im im := by
    have hidx := quotK_ge_index_bound C im im
    have hval : m + im.val - im.val = m := by omega
    rwa [hval] at hidx
  have hK1 : m + 1 ≤ quotK C im im + 1 := Nat.succ_le_succ hK
  calc
    (m + 1) * C.gap im im ≤ (quotK C im im + 1) * C.gap im im := Nat.mul_le_mul_right _ hK1
    _ = C.Y im := quotK_succ_mul_gap C im im

/-- Unconditional global span bound: `(m + 1) * (X_{m-1} - X_0) < Y_{m-1}`. -/
theorem Xspan_mul_m_succ_lt_Ym {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    (m + 1) * (C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.X ⟨0, hm⟩) <
      C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  have h1 : (m + 1) * (C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.X ⟨0, hm⟩) <
      (m + 1) * C.gap ⟨0, hm⟩ ⟨0, hm⟩ :=
    Nat.mul_lt_mul_of_pos_left (Xspan_lt_gap00 hm C) (Nat.succ_pos m)
  have h2 := gap00_mul_m_succ_le_Y0 hm C
  have h3 : C.Y ⟨0, hm⟩ ≤ C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
    C.Y_strictMono.monotone (Nat.zero_le _)
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

/-- Unconditional global span bound: `(m + 1) * (Y_{m-1} - Y_0) < Y_{m-1}`. -/
theorem Yspan_mul_m_succ_lt_Ym {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    (m + 1) * (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.Y ⟨0, hm⟩) <
      C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  have h1 : (m + 1) * (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.Y ⟨0, hm⟩) <
      (m + 1) * C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
    Nat.mul_lt_mul_of_pos_left (Yspan_lt_gapmm hm C) (Nat.succ_pos m)
  exact lt_of_lt_of_le h1 (gapmm_mul_m_succ_le_Ym hm C)

/-- Exact rational AM-GM precursor: with `t = K_{0, m-1} ≥ 1`,
    `(t + 1) * (t + m - 1) * h_{0,0} ≤ t * Y_{m-1}`. -/
theorem gap00_amgm_bound {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    let i0 : Fin m := ⟨0, hm⟩
    let im : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    let t := quotK C i0 im
    (t + 1) * (t + m - 1) * C.gap i0 i0 ≤ t * C.Y im := by
  intro i0 im t
  have hdiff : ∀ d : ℕ, (hd : d < m) →
      quotK C i0 ⟨m - 1 - d, by omega⟩ ≥ t + d := by
    intro d hd
    induction d with
    | zero =>
      have hj : (⟨m - 1 - 0, by omega⟩ : Fin m) = im := Fin.ext (by simp [im])
      rw [hj]; omega
    | succ d ih =>
      have hprev := ih (Nat.lt_of_succ_lt hd)
      have hlt : (⟨m - 1 - (d + 1), by omega⟩ : Fin m) < ⟨m - 1 - d, by omega⟩ := by
        show m - 1 - (d + 1) < m - 1 - d; omega
      have hstep : quotK C i0 ⟨m - 1 - d, by omega⟩ < quotK C i0 ⟨m - 1 - (d + 1), by omega⟩ :=
        quotK_row_strictAnti C i0 hlt
      omega
  have hK00 : t + m - 1 ≤ quotK C i0 i0 := by
    have hd := hdiff (m - 1) (by omega)
    have hj : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = i0 := Fin.ext (by simp [i0])
    rw [hj] at hd
    omega
  have hX0 : (t + m - 1) * C.gap i0 i0 ≤ C.X i0 := by
    calc
      (t + m - 1) * C.gap i0 i0 ≤ quotK C i0 i0 * C.gap i0 i0 := Nat.mul_le_mul_right _ hK00
      _ = C.X i0 := quotK_mul_gap C i0 i0
  have hY_eq : t * C.Y im = (t + 1) * C.X i0 := by
    have h1 : t * C.gap i0 im = C.X i0 := quotK_mul_gap C i0 im
    have h2 : (t + 1) * C.gap i0 im = C.Y im := quotK_succ_mul_gap C i0 im
    calc
      t * C.Y im = t * ((t + 1) * C.gap i0 im) := by rw [h2]
      _ = (t + 1) * (t * C.gap i0 im) := by ring
      _ = (t + 1) * C.X i0 := by rw [h1]
  rw [hY_eq]
  calc
    (t + 1) * (t + m - 1) * C.gap i0 i0
        = (t + 1) * ((t + m - 1) * C.gap i0 i0) := by ring
    _ ≤ (t + 1) * C.X i0 := Nat.mul_le_mul_left _ hX0

/-- AM-GM corollary in squared integer form (no square roots needed):
    `4 * (m - 1) * h_{0,0}^2 ≤ (Y_{m-1} - m * h_{0,0})^2`, sharpening `Z ≥ (m + 2√(m-1)) h_{0,0}`. -/
theorem gap00_amgm_sq_bound {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    let i0 : Fin m := ⟨0, hm⟩
    let im : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    4 * (m - 1) * (C.gap i0 i0) ^ 2 ≤ (C.Y im - m * C.gap i0 i0) ^ 2 := by
  intro i0 im
  let t : ℕ := quotK C i0 im
  have ht : 1 ≤ t := quotK_pos C i0 im
  have hbound : (t + 1) * (t + m - 1) * C.gap i0 i0 ≤ t * C.Y im := gap00_amgm_bound hm C
  have hm_le : m * C.gap i0 i0 ≤ C.Y im := by
    have h1 := gap00_mul_m_succ_le_Y0 hm C
    have h2 : C.Y i0 ≤ C.Y im := C.Y_strictMono.monotone (Nat.zero_le _)
    have h3 : m * C.gap i0 i0 ≤ (m + 1) * C.gap i0 i0 := Nat.mul_le_mul_right _ (Nat.le_succ m)
    exact le_trans h3 (le_trans h1 h2)
  have hcast : ((t + 1 : ℕ) : ℤ) * ((t + m - 1 : ℕ) : ℤ) * (C.gap i0 i0 : ℤ) ≤
      (t : ℤ) * (C.Y im : ℤ) := by
    exact_mod_cast hbound
  have hsub : ((C.Y im - m * C.gap i0 i0 : ℕ) : ℤ) = (C.Y im : ℤ) - (m : ℤ) * (C.gap i0 i0 : ℤ) := by
    rw [Nat.cast_sub hm_le]
    push_cast
    rfl
  have hkey : (t : ℤ) ^ 2 * (C.gap i0 i0 : ℤ) + ((m : ℤ) - 1) * (C.gap i0 i0 : ℤ) ≤
      (t : ℤ) * ((C.Y im : ℤ) - (m : ℤ) * (C.gap i0 i0 : ℤ)) := by
    have heq : ((t + 1 : ℕ) : ℤ) * ((t + m - 1 : ℕ) : ℤ) =
        (t : ℤ) ^ 2 + (t : ℤ) * (m : ℤ) + ((m : ℤ) - 1) := by
      have hm1 : 1 ≤ t + m := by omega
      rw [Nat.cast_sub hm1]
      push_cast
      ring
    nlinarith
  have hsq : 4 * ((m : ℤ) - 1) * (t : ℤ) ^ 2 * (C.gap i0 i0 : ℤ) ^ 2 ≤
      (t : ℤ) ^ 2 * ((C.Y im : ℤ) - (m : ℤ) * (C.gap i0 i0 : ℤ)) ^ 2 := by
    have hamgm : 4 * ((m : ℤ) - 1) * (t : ℤ) ^ 2 * (C.gap i0 i0 : ℤ) ^ 2 ≤
        ((t : ℤ) ^ 2 * (C.gap i0 i0 : ℤ) + ((m : ℤ) - 1) * (C.gap i0 i0 : ℤ)) ^ 2 := by
      have hsqnn := sq_nonneg ((t : ℤ) ^ 2 * (C.gap i0 i0 : ℤ) - ((m : ℤ) - 1) * (C.gap i0 i0 : ℤ))
      linarith
    have hnn : 0 ≤ (t : ℤ) ^ 2 * (C.gap i0 i0 : ℤ) + ((m : ℤ) - 1) * (C.gap i0 i0 : ℤ) := by
      have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
      nlinarith
    nlinarith
  have ht2_pos : (0 : ℤ) < (t : ℤ) ^ 2 := by
    have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
    nlinarith
  have hcancel : 4 * ((m : ℤ) - 1) * (C.gap i0 i0 : ℤ) ^ 2 ≤
      ((C.Y im : ℤ) - (m : ℤ) * (C.gap i0 i0 : ℤ)) ^ 2 := by
    nlinarith
  rw [← hsub] at hcancel
  have hm1_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by exact_mod_cast Nat.cast_sub hm
  rw [← hm1_cast] at hcancel
  exact_mod_cast hcancel

/-- Threshold multiplicity bound for rows: if `Y_{m-1} ≤ r * (m + 1) * d` (`r ≥ 1`),
    then `|I(d)| ≤ r`. -/
theorem large_div_row_card_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    {r d : ℕ} (_hr : 1 ≤ r) (hd : C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ r * (m + 1) * d) :
    (rowDivSet C d).card ≤ r := by
  by_contra hgt
  push Not at hgt
  have hr_le : r ≤ (rowDivSet C d).card - 1 := by omega
  have hsp := rowDivSet_spacing_le hm C d
  have hspan_lt := Xspan_mul_m_succ_lt_Ym hm C
  have hmul_le : r * (m + 1) * d ≤
      (m + 1) * (C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.X ⟨0, hm⟩) := by
    have h1 : r * d ≤ ((rowDivSet C d).card - 1) * d := Nat.mul_le_mul_right d hr_le
    calc
      r * (m + 1) * d = (m + 1) * (r * d) := by ring
      _ ≤ (m + 1) * (((rowDivSet C d).card - 1) * d) := Nat.mul_le_mul_left _ h1
      _ ≤ (m + 1) * (C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.X ⟨0, hm⟩) :=
        Nat.mul_le_mul_left _ hsp
  exact not_lt_of_ge (le_trans hd hmul_le) hspan_lt

/-- Threshold multiplicity bound for columns: if `Y_{m-1} ≤ r * (m + 1) * d` (`r ≥ 1`),
    then `|J(d)| ≤ r`. -/
theorem large_div_col_card_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    {r d : ℕ} (_hr : 1 ≤ r) (hd : C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ r * (m + 1) * d) :
    (colDivSet C d).card ≤ r := by
  by_contra hgt
  push Not at hgt
  have hr_le : r ≤ (colDivSet C d).card - 1 := by omega
  have hsp := colDivSet_spacing_le hm C d
  have hspan_lt := Yspan_mul_m_succ_lt_Ym hm C
  have hmul_le : r * (m + 1) * d ≤
      (m + 1) * (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.Y ⟨0, hm⟩) := by
    have h1 : r * d ≤ ((colDivSet C d).card - 1) * d := Nat.mul_le_mul_right d hr_le
    calc
      r * (m + 1) * d = (m + 1) * (r * d) := by ring
      _ ≤ (m + 1) * (((colDivSet C d).card - 1) * d) := Nat.mul_le_mul_left _ h1
      _ ≤ (m + 1) * (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ - C.Y ⟨0, hm⟩) :=
        Nat.mul_le_mul_left _ hsp
  exact not_lt_of_ge (le_trans hd hmul_le) hspan_lt

/-- Threshold bound for gaps: if `Y_{m-1} ≤ r * (m + 1) * d`, then `d` divides at most `r^2` gaps. -/
theorem large_div_gap_card_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    {r d : ℕ} (hr : 1 ≤ r) (hd : C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ r * (m + 1) * d) :
    (gapDivSet C d).card ≤ r * r := by
  rw [card_gapDivSet]
  exact Nat.mul_le_mul (large_div_row_card_le hm C hr hd) (large_div_col_card_le hm C hr hd)

/-- Large-divisor uniqueness (`r = 1`): if `Y_{m-1} ≤ (m + 1) * d`, then `d` divides
    at most one `X_i`, at most one `Y_j`, and at most one gap `h_{ij}`. -/
theorem large_div_unique {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) {d : ℕ}
    (hd : C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ (m + 1) * d) :
    (rowDivSet C d).card ≤ 1 ∧ (colDivSet C d).card ≤ 1 ∧ (gapDivSet C d).card ≤ 1 := by
  have hd' : C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ 1 * (m + 1) * d := by simpa using hd
  refine ⟨large_div_row_card_le hm C le_rfl hd',
          large_div_col_card_le hm C le_rfl hd', ?_⟩
  simpa using large_div_gap_card_le hm C le_rfl hd'

/-- If `d` divides at most one `X_i`, then `d` divides at most `m` gaps. -/
theorem card_gapDivSet_le_m_of_row_le_one {m : ℕ} (C : CrossDivisibleCluster m) {d : ℕ}
    (h1 : (rowDivSet C d).card ≤ 1) :
    (gapDivSet C d).card ≤ m := by
  rw [card_gapDivSet]
  have hcol : (colDivSet C d).card ≤ m := by
    calc
      (colDivSet C d).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  calc
    (rowDivSet C d).card * (colDivSet C d).card ≤ 1 * m := Nat.mul_le_mul h1 hcol
    _ = m := one_mul m

/-- If `d` divides at most one `Y_j`, then `d` divides at most `m` gaps. -/
theorem card_gapDivSet_le_m_of_col_le_one {m : ℕ} (C : CrossDivisibleCluster m) {d : ℕ}
    (h1 : (colDivSet C d).card ≤ 1) :
    (gapDivSet C d).card ≤ m := by
  rw [card_gapDivSet]
  have hrow : (rowDivSet C d).card ≤ m := by
    calc
      (rowDivSet C d).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  calc
    (rowDivSet C d).card * (colDivSet C d).card ≤ m * 1 := Nat.mul_le_mul hrow h1
    _ = m := mul_one m

/-! ## 4. Exact Counting Inequalities and Log-Sum Budget Bounds -/

/-- Elementary multiplicity bound: `min a b ≤ k → a * b ≤ k * (a + b)`. -/
lemma mul_le_mul_add_of_min_le {a b k : ℕ} (h : min a b ≤ k) :
    a * b ≤ k * (a + b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at h
    calc
      a * b ≤ k * b := Nat.mul_le_mul_right b h
      _ ≤ k * (a + b) := Nat.mul_le_mul_left k (Nat.le_add_left b a)
  · rw [min_eq_right hba] at h
    calc
      a * b = b * a := mul_comm a b
      _ ≤ k * a := Nat.mul_le_mul_right a h
      _ ≤ k * (a + b) := Nat.mul_le_mul_left k (Nat.le_add_right a b)

/-- Symmetric threshold bound: `a ≤ r ∧ b ≤ r → 2 * (a * b) ≤ r * (a + b)`. -/
lemma two_mul_le_mul_add_of_le {a b r : ℕ} (ha : a ≤ r) (hb : b ≤ r) :
    2 * (a * b) ≤ r * (a + b) := by
  calc
    2 * (a * b) = a * b + a * b := by ring
    _ ≤ r * b + a * r := Nat.add_le_add (Nat.mul_le_mul_right b ha) (Nat.mul_le_mul_left a hb)
    _ = r * (a + b) := by ring

/-- Algebraic Cauchy-bipartite identity:
    `2ab + (a - b)^2 = a(a - 1) + b(b - 1) + (a + b)` in `ℤ`. -/
theorem cauchy_ab_identity (a b : ℤ) :
    2 * (a * b) + (a - b) ^ 2 = a * (a - 1) + b * (b - 1) + (a + b) := by
  ring

/-- For any positive `n` and finite set `Q` of prime-power pairs `(p, e)` with `p.Prime` and
    `1 ≤ e`, the log sum of `p` over `(p, e) ∈ Q` with `p^e ∣ n` is at most `Real.log n`. -/
lemma sum_log_prime_pow_dvd_le {n : ℕ} (hn : 0 < n) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2) :
    (∑ pe ∈ Q, if pe.1 ^ pe.2 ∣ n then Real.log (pe.1 : ℝ) else 0) ≤ Real.log (n : ℝ) := by
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
  let Qp := Q.filter (fun pe => pe.1 ^ pe.2 ∣ n)
  have hrewrite : (∑ pe ∈ Q, if pe.1 ^ pe.2 ∣ n then Real.log (pe.1 : ℝ) else 0) =
      ∑ pe ∈ Qp, Real.log (pe.1 : ℝ) := by
    rw [Finset.sum_filter]
  rw [hrewrite]
  have hmaps : ∀ pe ∈ Qp, pe.1 ∈ n.primeFactors := by
    intro pe hpe
    rcases Finset.mem_filter.mp hpe with ⟨hmem, hdvd⟩
    obtain ⟨hp, he⟩ := hQ pe hmem
    have hpdvd : pe.1 ∣ n := dvd_trans (dvd_pow_self pe.1 (by omega)) hdvd
    exact Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn_ne⟩
  have hgroup : ∑ pe ∈ Qp, Real.log (pe.1 : ℝ) =
      ∑ p ∈ n.primeFactors, ((Qp.filter (fun pe => pe.1 = p)).card : ℝ) * Real.log (p : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun pe => Real.log (pe.1 : ℝ))]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc
      ∑ pe ∈ Qp.filter (fun pe => pe.1 = p), Real.log (pe.1 : ℝ)
          = ∑ _pe ∈ Qp.filter (fun pe => pe.1 = p), Real.log (p : ℝ) := by
            refine Finset.sum_congr rfl fun pe hpe => by rw [(Finset.mem_filter.mp hpe).2]
      _ = ((Qp.filter (fun pe => pe.1 = p)).card : ℝ) * Real.log (p : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  rw [hgroup]
  have hcard_le : ∀ p ∈ n.primeFactors,
      (Qp.filter (fun pe => pe.1 = p)).card ≤ n.factorization p := by
    intro p hp
    have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hsub : (Qp.filter (fun pe => pe.1 = p)).image Prod.snd ⊆
        (Finset.Icc 1 (n.factorization p)) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨pe, hpe, rfl⟩
      rcases Finset.mem_filter.mp hpe with ⟨hpeQp, hfst⟩
      rcases Finset.mem_filter.mp hpeQp with ⟨hpeQ, hdvd⟩
      have he1 : 1 ≤ pe.2 := (hQ pe hpeQ).2
      rw [hfst] at hdvd
      have hele : pe.2 ≤ n.factorization p := (hpr.pow_dvd_iff_le_factorization hn_ne).mp hdvd
      exact Finset.mem_Icc.mpr ⟨he1, hele⟩
    have hinj : Set.InjOn Prod.snd (Qp.filter (fun pe => pe.1 = p) : Set (ℕ × ℕ)) := by
      intro a ha b hb hab
      have hfa : a.1 = p := (Finset.mem_filter.mp ha).2
      have hfb : b.1 = p := (Finset.mem_filter.mp hb).2
      exact Prod.ext (hfa.trans hfb.symm) hab
    calc
      (Qp.filter (fun pe => pe.1 = p)).card
          = ((Qp.filter (fun pe => pe.1 = p)).image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (n.factorization p)).card := Finset.card_le_card hsub
      _ = n.factorization p := by simp [Nat.card_Icc]
  have hlog_eq : Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
      have hnat : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
        (Nat.prod_factorization_pow_eq_self hn_ne).symm
      exact_mod_cast hnat
    conv_lhs => rw [hprod]
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (n.factorization p)
    · intro p hp
      have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hpr.ne_zero)
  rw [hlog_eq]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hpr.one_le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le p hp) hlog_nn

/-- Row log-sum budget: `∑_{(p,e)∈Q} |I(p^e)| ln p ≤ m ln Y_{m-1}`. -/
theorem sum_rowDivSet_log_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    (Q : Finset (ℕ × ℕ)) (hQ : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2) :
    (∑ pe ∈ Q, ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) ≤
      (m : ℝ) * Real.log (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) := by
  let im : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hswap : (∑ pe ∈ Q, ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) =
      ∑ i : Fin m, (∑ pe ∈ Q, (if pe.1 ^ pe.2 ∣ C.X i then Real.log (pe.1 : ℝ) else (0 : ℝ))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pe _ => ?_
    rw [← Finset.sum_filter]
    simp [rowDivSet, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  calc
    ∑ i : Fin m, (∑ pe ∈ Q, (if pe.1 ^ pe.2 ∣ C.X i then Real.log (pe.1 : ℝ) else (0 : ℝ)))
        ≤ ∑ i : Fin m, Real.log (C.X i : ℝ) :=
          Finset.sum_le_sum fun i _ => sum_log_prime_pow_dvd_le (C.X_pos i) Q hQ
    _ ≤ ∑ _i : Fin m, Real.log (C.Y im : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Real.log_le_log (by exact_mod_cast C.X_pos i)
            (by exact_mod_cast le_of_lt (C.sep i im))
    _ = (m : ℝ) * Real.log (C.Y im : ℝ) := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

/-- Column log-sum budget: `∑_{(p,e)∈Q} |J(p^e)| ln p ≤ m ln Y_{m-1}`. -/
theorem sum_colDivSet_log_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    (Q : Finset (ℕ × ℕ)) (hQ : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2) :
    (∑ pe ∈ Q, ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) ≤
      (m : ℝ) * Real.log (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) := by
  let im : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hswap : (∑ pe ∈ Q, ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) =
      ∑ j : Fin m, (∑ pe ∈ Q, (if pe.1 ^ pe.2 ∣ C.Y j then Real.log (pe.1 : ℝ) else (0 : ℝ))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pe _ => ?_
    rw [← Finset.sum_filter]
    simp [colDivSet, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  calc
    ∑ j : Fin m, (∑ pe ∈ Q, (if pe.1 ^ pe.2 ∣ C.Y j then Real.log (pe.1 : ℝ) else (0 : ℝ)))
        ≤ ∑ j : Fin m, Real.log (C.Y j : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact sum_log_prime_pow_dvd_le (lt_trans (C.X_pos j) (C.sep j j)) Q hQ
    _ ≤ ∑ _j : Fin m, Real.log (C.Y im : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hYpos : 0 < C.Y j := lt_trans (C.X_pos j) (C.sep j j)
          exact Real.log_le_log (by exact_mod_cast hYpos)
            (by exact_mod_cast C.Y_strictMono.monotone (Nat.le_sub_one_of_lt j.isLt))
    _ = (m : ℝ) * Real.log (C.Y im : ℝ) := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

/-- Combined global log-sum budget: `∑_{(p,e)∈Q} (|I(p^e)| + |J(p^e)|) ln p ≤ 2m ln Y_{m-1}`. -/
theorem sum_row_add_col_log_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    (Q : Finset (ℕ × ℕ)) (hQ : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2) :
    (∑ pe ∈ Q, (((rowDivSet C (pe.1 ^ pe.2)).card + (colDivSet C (pe.1 ^ pe.2)).card : ℕ) : ℝ)
        * Real.log (pe.1 : ℝ)) ≤
      2 * (m : ℝ) * Real.log (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) := by
  have hsplit : (∑ pe ∈ Q, (((rowDivSet C (pe.1 ^ pe.2)).card +
      (colDivSet C (pe.1 ^ pe.2)).card : ℕ) : ℝ) * Real.log (pe.1 : ℝ)) =
      (∑ pe ∈ Q, ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) +
      (∑ pe ∈ Q, ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun pe _ => by push_cast; ring
  rw [hsplit]
  have h1 := sum_rowDivSet_log_le hm C Q hQ
  have h2 := sum_colDivSet_log_le hm C Q hQ
  linarith

/-- Large prime-power gap log bound: for any `r ≥ 1` and any finite set `Q` of prime powers
    satisfying `Y_{m-1} ≤ r * (m + 1) * p^e`,
    `∑_{(p,e)∈Q} |I(p^e)| |J(p^e)| ln p ≤ r * m * ln Y_{m-1}`. -/
theorem log_gap_large_prime_pow_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    {r : ℕ} (hr : 1 ≤ r) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2 ∧
      C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ r * (m + 1) * (pe.1 ^ pe.2)) :
    (∑ pe ∈ Q, ((gapDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) ≤
      (r : ℝ) * (m : ℝ) * Real.log (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) := by
  have hQ' : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2 := fun pe hpe => ⟨(hQ pe hpe).1, (hQ pe hpe).2.1⟩
  have hpw : 2 * (∑ pe ∈ Q, ((gapDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) ≤
      (r : ℝ) * (∑ pe ∈ Q, (((rowDivSet C (pe.1 ^ pe.2)).card +
        (colDivSet C (pe.1 ^ pe.2)).card : ℕ) : ℝ) * Real.log (pe.1 : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun pe hpe => ?_
    obtain ⟨hp, _, hsz⟩ := hQ pe hpe
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hnat : 2 * (gapDivSet C (pe.1 ^ pe.2)).card ≤
        r * ((rowDivSet C (pe.1 ^ pe.2)).card + (colDivSet C (pe.1 ^ pe.2)).card) := by
      rw [card_gapDivSet]
      exact two_mul_le_mul_add_of_le
        (large_div_row_card_le hm C hr hsz) (large_div_col_card_le hm C hr hsz)
    have hreal : (2 : ℝ) * ((gapDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤
        (r : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card +
          (colDivSet C (pe.1 ^ pe.2)).card : ℕ) : ℝ) := by exact_mod_cast hnat
    have := mul_le_mul_of_nonneg_right hreal hlog_nn
    linarith
  have hbud := sum_row_add_col_log_le hm C Q hQ'
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have := mul_le_mul_of_nonneg_left hbud hr_nn
  linarith

/-- Sparse-multiplicity bound: if every `(p, e) ∈ Q` satisfies `min(|I(p^e)|, |J(p^e)|) ≤ k0`,
    then `∑_{(p,e)∈Q} |I(p^e)| |J(p^e)| ln p ≤ 2 * k0 * m * ln Y_{m-1}`. -/
theorem log_gap_sparse_prime_pow_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    (k0 : ℕ) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2 ∧
      min (rowDivSet C (pe.1 ^ pe.2)).card (colDivSet C (pe.1 ^ pe.2)).card ≤ k0) :
    (∑ pe ∈ Q, ((gapDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) ≤
      2 * (k0 : ℝ) * (m : ℝ) * Real.log (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) := by
  have hQ' : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2 := fun pe hpe => ⟨(hQ pe hpe).1, (hQ pe hpe).2.1⟩
  have hpw : (∑ pe ∈ Q, ((gapDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) ≤
      (k0 : ℝ) * (∑ pe ∈ Q, (((rowDivSet C (pe.1 ^ pe.2)).card +
        (colDivSet C (pe.1 ^ pe.2)).card : ℕ) : ℝ) * Real.log (pe.1 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun pe hpe => ?_
    obtain ⟨hp, _, hmn⟩ := hQ pe hpe
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hnat : (gapDivSet C (pe.1 ^ pe.2)).card ≤
        k0 * ((rowDivSet C (pe.1 ^ pe.2)).card + (colDivSet C (pe.1 ^ pe.2)).card) := by
      rw [card_gapDivSet]
      exact mul_le_mul_add_of_min_le hmn
    have hreal : ((gapDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤
        (k0 : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card +
          (colDivSet C (pe.1 ^ pe.2)).card : ℕ) : ℝ) := by exact_mod_cast hnat
    have := mul_le_mul_of_nonneg_right hreal hlog_nn
    linarith
  have hbud := sum_row_add_col_log_le hm C Q hQ'
  have hk0_nn : (0 : ℝ) ≤ k0 := Nat.cast_nonneg k0
  have := mul_le_mul_of_nonneg_left hbud hk0_nn
  linarith

/-- Singleton prime-power bound (`|I| = 1`): `∑_{(p,e)∈Q} ln p ≤ m * ln Y_{m-1}`. -/
theorem log_gap_singleton_prime_pow_le {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    (Q : Finset (ℕ × ℕ))
    (hQ : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2 ∧ (rowDivSet C (pe.1 ^ pe.2)).card = 1) :
    (∑ pe ∈ Q, Real.log (pe.1 : ℝ)) ≤
      (m : ℝ) * Real.log (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) := by
  have hQ' : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2 := fun pe hpe => ⟨(hQ pe hpe).1, (hQ pe hpe).2.1⟩
  have heq : (∑ pe ∈ Q, Real.log (pe.1 : ℝ)) =
      ∑ pe ∈ Q, ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ) := by
    refine Finset.sum_congr rfl fun pe hpe => by rw [(hQ pe hpe).2.2]; simp
  rw [heq]
  exact sum_rowDivSet_log_le hm C Q hQ'

/-- Total log-gap lower bound from the minimum gap:
    `m^2 * ln h_{m-1,0} ≤ ∑_{i,j} ln h_{ij}`. -/
theorem sum_log_gap_ge_m2_mul_min {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    (m : ℝ) ^ 2 * Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ) ≤
      ∑ i : Fin m, ∑ j : Fin m, Real.log (C.gap i j : ℝ) := by
  let hmin := C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩
  have hmin_pos : 0 < hmin := C.gap_pos ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩
  calc
    (m : ℝ) ^ 2 * Real.log (hmin : ℝ)
        = ∑ _i : Fin m, ∑ _j : Fin m, Real.log (hmin : ℝ) := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, Real.log (C.gap i j : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact Real.log_le_log (by exact_mod_cast hmin_pos)
            (by exact_mod_cast gap_ge_min_gap hm C i j)

/-! ## 5. Pairwise GCD vs Gap Bounds -/

/-- For any `i1 < i2`, `gcd(X_{i1}, X_{i2}) < h_{i1, 0}`. -/
theorem gcd_X_pair_lt_gap0 {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    {i1 i2 : Fin m} (hlt : i1 < i2) :
    Nat.gcd (C.X i1) (C.X i2) < C.gap i1 ⟨0, hm⟩ := by
  have hdvd : Nat.gcd (C.X i1) (C.X i2) ∣ C.X i2 - C.X i1 :=
    Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hpos : 0 < C.X i2 - C.X i1 := Nat.sub_pos_of_lt (C.X_strictMono hlt)
  have hle : Nat.gcd (C.X i1) (C.X i2) ≤ C.X i2 - C.X i1 := Nat.le_of_dvd hpos hdvd
  have hlt_gap : C.X i2 - C.X i1 < C.gap i1 ⟨0, hm⟩ := by
    dsimp [CrossDivisibleCluster.gap]
    have hX : C.X i1 < C.X i2 := C.X_strictMono hlt
    have hsep : C.X i2 < C.Y ⟨0, hm⟩ := C.sep i2 ⟨0, hm⟩
    omega
  exact lt_of_le_of_lt hle hlt_gap

/-- Dual bound: for any `j1 < j2`, `gcd(Y_{j1}, Y_{j2}) < h_{m-1, j2}`. -/
theorem gcd_Y_pair_lt_gapm {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    {j1 j2 : Fin m} (hlt : j1 < j2) :
    Nat.gcd (C.Y j1) (C.Y j2) < C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ j2 := by
  have hdvd : Nat.gcd (C.Y j1) (C.Y j2) ∣ C.Y j2 - C.Y j1 :=
    Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hpos : 0 < C.Y j2 - C.Y j1 := Nat.sub_pos_of_lt (C.Y_strictMono hlt)
  have hle : Nat.gcd (C.Y j1) (C.Y j2) ≤ C.Y j2 - C.Y j1 := Nat.le_of_dvd hpos hdvd
  have hlt_gap : C.Y j2 - C.Y j1 < C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ j2 := by
    dsimp [CrossDivisibleCluster.gap]
    have hY : C.Y j1 < C.Y j2 := C.Y_strictMono hlt
    have hsep : C.X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ < C.Y j1 :=
      C.sep ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ j1
    omega
  exact lt_of_le_of_lt hle hlt_gap

end Erdos287.Scheme21RoughConflict
