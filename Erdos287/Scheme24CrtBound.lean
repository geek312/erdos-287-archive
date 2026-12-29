/-
  Scheme24CrtBound.lean
  ---------------------------------------------------------------------------
  Erdos Problem #287 (Project 522 / Scheme 24, Round 7 Direction R7-A)
  Track D advancement beyond Scheme23EscapeHatches:
    1. Exact p-adic ultrametric law on CrossDivisibleCluster gaps, p-adic
       level residue disjointness, 2-adic valuation disjointness, 2-adic
       staircase / degree-drop disjointness, exact L_gap valuation formula
       v_p(L_gap) = min(sup v_p(X), sup v_p(Y)), and p-adic level pigeonhole.
    2. Exact CRT-compatibility necessary conditions via row and column LCMs
       (rowLcm, colLcm), including the exact LCM ultrametric identity
       v_p(gap i j) = min(v_p(rowLcm i), v_p(colLcm j)) and strict 2-adic
       disjointness of rowLcm / colLcm below v_2(L_gap).
    3. 3-band degree split (low / middle / high) of lgapPP C for Escape
       Hatch A, combining small-degree gap_log_sum bounds with path-graph
       adjacency pigeonhole bounds on the high band, plus a delta-parameterized
       strict high band master bound isolating the middle band log-mass.
-/

import Erdos287.Scheme23EscapeHatches

namespace Erdos287.Scheme24CrtBound

open scoped BigOperators
open Erdos287.Scheme20Nonlinear
open Erdos287.Scheme20CrossScale
open Erdos287.Scheme21RoughConflict
open Erdos287.Scheme22AdditiveConflict
open Erdos287.Scheme23EscapeHatches

/-! ## 1. p-adic Ultrametric, 2-adic Disjointness & Level Pigeonhole -/

/-- Row indices `i : Fin m` whose `X_i` has exact `p`-adic valuation `e`. -/
def rowValSet {m : ℕ} (C : CrossDivisibleCluster m) (p e : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => padicValNat p (C.X i) = e)

/-- Column indices `j : Fin m` whose `Y_j` has exact `p`-adic valuation `e`. -/
def colValSet {m : ℕ} (C : CrossDivisibleCluster m) (p e : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => padicValNat p (C.Y j) = e)

/-- Helper: `padicValNat p (s.lcm f)` is bounded by `k` when every member has valuation `≤ k`. -/
lemma factorization_lcm_le {α : Type*} (s : Finset α) (f : α → ℕ) (p k : ℕ)
    (hnz : ∀ a ∈ s, f a ≠ 0) (hle : ∀ a ∈ s, (f a).factorization p ≤ k) :
    (s.lcm f).factorization p ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    have ha_ne : f a ≠ 0 := hnz a (Finset.mem_insert_self a s)
    have hs_ne : s.lcm f ≠ 0 :=
      Finset.lcm_ne_zero_iff.mpr fun b hb => hnz b (Finset.mem_insert_of_mem hb)
    have hflcm : (lcm (f a) (s.lcm f)).factorization p =
        max ((f a).factorization p) ((s.lcm f).factorization p) := by
      change (Nat.lcm (f a) (s.lcm f)).factorization p = _
      rw [Nat.factorization_lcm ha_ne hs_ne, Finsupp.sup_apply]
    rw [hflcm]
    exact max_le (hle a (Finset.mem_insert_self a s))
      (ih (fun b hb => hnz b (Finset.mem_insert_of_mem hb))
          (fun b hb => hle b (Finset.mem_insert_of_mem hb)))

/-- Exact `p`-adic ultrametric law for every gap entry:
    `v_p(Y_j - X_i) = min(v_p(X_i), v_p(Y_j))`. -/
theorem gap_padicVal_eq_min {m p : ℕ} (hp : Nat.Prime p) (C : CrossDivisibleCluster m)
    (i j : Fin m) :
    padicValNat p (C.gap i j) = min (padicValNat p (C.X i)) (padicValNat p (C.Y j)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hXne : C.X i ≠ 0 := Nat.ne_of_gt (C.X_pos i)
  have hYpos : 0 < C.Y j := lt_trans (C.X_pos i) (C.sep i j)
  have hYne : C.Y j ≠ 0 := Nat.ne_of_gt hYpos
  have hGne : C.gap i j ≠ 0 := Nat.ne_of_gt (C.gap_pos i j)
  have hdvdX : C.gap i j ∣ C.X i := C.cross_dvd i j
  have hdvdY : C.gap i j ∣ C.Y j := by
    have hYeq : C.Y j = C.X i + C.gap i j := by
      dsimp [CrossDivisibleCluster.gap]
      have hlt := C.sep i j
      omega
    rw [hYeq]
    exact dvd_add hdvdX (dvd_refl _)
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact (padicValNat_dvd_iff_le hXne).mp (dvd_trans pow_padicValNat_dvd hdvdX)
    · exact (padicValNat_dvd_iff_le hYne).mp (dvd_trans pow_padicValNat_dvd hdvdY)
  · set e := min (padicValNat p (C.X i)) (padicValNat p (C.Y j))
    have heX : p ^ e ∣ C.X i := (padicValNat_dvd_iff_le hXne).mpr (min_le_left _ _)
    have heY : p ^ e ∣ C.Y j := (padicValNat_dvd_iff_le hYne).mpr (min_le_right _ _)
    have heG : p ^ e ∣ C.gap i j := by
      dsimp [CrossDivisibleCluster.gap]
      exact Nat.dvd_sub heY heX
    exact (padicValNat_dvd_iff_le hGne).mp heG

/-- Helper: if `v_p(n) = e` and `n ≠ 0`, then `p` does not divide `n / p ^ e`. -/
lemma not_dvd_div_pow_padicVal {p n e : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0)
    (he : padicValNat p n = e) : ¬ p ∣ n / p ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hpe : p ^ e ∣ n := by rw [← he]; exact pow_padicValNat_dvd
  have hsucc : p ^ (e + 1) ∣ n := by
    rw [pow_succ]
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul := Nat.mul_div_cancel' hpe
    rw [hk] at hmul
    linarith
  have hle : e + 1 ≤ padicValNat p n := (padicValNat_dvd_iff_le hn).mp hsucc
  omega

/-- Helper: if `p ^ e ∣ a`, `p ^ e ∣ b`, `a < b`, and `(a / p ^ e) % p = (b / p ^ e) % p`,
    then `p ^ (e + 1) ∣ b - a`. -/
lemma pow_succ_dvd_sub_of_mod_eq {p a b e : ℕ}
    (ha : p ^ e ∣ a) (hb : p ^ e ∣ b) (hlt : a < b)
    (hmod : (a / p ^ e) % p = (b / p ^ e) % p) :
    p ^ (e + 1) ∣ b - a := by
  have hsub_dvd : p ∣ b / p ^ e - a / p ^ e := by
    have h1 : p ∣ b / p ^ e - (b / p ^ e) % p := by
      have := Nat.div_add_mod (b / p ^ e) p
      exact ⟨(b / p ^ e) / p, by omega⟩
    have h2 : p ∣ a / p ^ e - (a / p ^ e) % p := by
      have := Nat.div_add_mod (a / p ^ e) p
      exact ⟨(a / p ^ e) / p, by omega⟩
    have hqa : (a / p ^ e) % p ≤ a / p ^ e := Nat.mod_le _ _
    have hqb : (b / p ^ e) % p ≤ b / p ^ e := Nat.mod_le _ _
    have hle : a / p ^ e ≤ b / p ^ e := Nat.div_le_div_right (le_of_lt hlt)
    have heq : (b / p ^ e - (b / p ^ e) % p) - (a / p ^ e - (a / p ^ e) % p) =
        b / p ^ e - a / p ^ e := by
      rw [hmod]
      omega
    rw [← heq]
    exact Nat.dvd_sub h1 h2
  rcases hsub_dvd with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hma := Nat.mul_div_cancel' ha
  have hmb := Nat.mul_div_cancel' hb
  have hdiff : b - a = p ^ e * (b / p ^ e - a / p ^ e) := by
    rw [Nat.mul_sub_left_distrib, hmb, hma]
  rw [hdiff, hk, pow_succ]
  ring

/-- `p`-adic level residue disjointness: if `v_p(X_i) = e` and `v_p(Y_j) = e`, then
    the leading `p`-adic digits `(X_i / p^e) % p` and `(Y_j / p^e) % p` must differ. -/
theorem padic_level_residue_disjoint {m p e : ℕ} (hp : Nat.Prime p)
    (C : CrossDivisibleCluster m) (i j : Fin m)
    (hi : padicValNat p (C.X i) = e) (hj : padicValNat p (C.Y j) = e) :
    (C.X i / p ^ e) % p ≠ (C.Y j / p ^ e) % p := by
  have : Fact p.Prime := ⟨hp⟩
  intro heq
  have hpeX : p ^ e ∣ C.X i := by rw [← hi]; exact pow_padicValNat_dvd
  have hpeY : p ^ e ∣ C.Y j := by rw [← hj]; exact pow_padicValNat_dvd
  have hsucc : p ^ (e + 1) ∣ C.gap i j := by
    dsimp [CrossDivisibleCluster.gap]
    exact pow_succ_dvd_sub_of_mod_eq hpeX hpeY (C.sep i j) heq
  have hGne : C.gap i j ≠ 0 := Nat.ne_of_gt (C.gap_pos i j)
  have hle : e + 1 ≤ padicValNat p (C.gap i j) := (padicValNat_dvd_iff_le hGne).mp hsucc
  rw [gap_padicVal_eq_min hp C i j, hi, hj, min_self] at hle
  omega

/-- Exact 2-adic valuation disjointness: NO row entry `X_i` and column entry `Y_j`
    can share the same 2-adic valuation. -/
theorem two_adic_val_disjoint {m : ℕ} (C : CrossDivisibleCluster m) (i j : Fin m) :
    padicValNat 2 (C.X i) ≠ padicValNat 2 (C.Y j) := by
  intro heq
  set e := padicValNat 2 (C.X i)
  have hi : padicValNat 2 (C.X i) = e := rfl
  have hj : padicValNat 2 (C.Y j) = e := heq.symm
  have hXnd : ¬ 2 ∣ C.X i / 2 ^ e :=
    not_dvd_div_pow_padicVal Nat.prime_two (Nat.ne_of_gt (C.X_pos i)) hi
  have hYnd : ¬ 2 ∣ C.Y j / 2 ^ e :=
    not_dvd_div_pow_padicVal Nat.prime_two
      (Nat.ne_of_gt (lt_trans (C.X_pos i) (C.sep i j))) hj
  have hXmod : (C.X i / 2 ^ e) % 2 = 1 := by
    have hlt := Nat.mod_lt (C.X i / 2 ^ e) (by norm_num : 0 < 2)
    have hne : (C.X i / 2 ^ e) % 2 ≠ 0 := fun h0 => hXnd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hYmod : (C.Y j / 2 ^ e) % 2 = 1 := by
    have hlt := Nat.mod_lt (C.Y j / 2 ^ e) (by norm_num : 0 < 2)
    have hne : (C.Y j / 2 ^ e) % 2 ≠ 0 := fun h0 => hYnd (Nat.dvd_of_mod_eq_zero h0)
    omega
  exact padic_level_residue_disjoint Nat.prime_two C i j hi hj (by rw [hXmod, hYmod])

/-- 2-adic staircase corollary (level-set form): at every level `e`, either no `X_i`
    has `v_2(X_i) = e` or no `Y_j` has `v_2(Y_j) = e`. -/
theorem two_adic_level_sets_disjoint {m : ℕ} (C : CrossDivisibleCluster m) (e : ℕ) :
    rowValSet C 2 e = ∅ ∨ colValSet C 2 e = ∅ := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := h.1
  obtain ⟨j, hj⟩ := h.2
  have hvi : padicValNat 2 (C.X i) = e := (Finset.mem_filter.mp hi).2
  have hvj : padicValNat 2 (C.Y j) = e := (Finset.mem_filter.mp hj).2
  exact two_adic_val_disjoint C i j (hvi.trans hvj.symm)

/-- 2-adic valuation image disjointness: the sets `{v_2(X_i)}` and `{v_2(Y_j)}` are disjoint. -/
theorem two_adic_level_image_disjoint {m : ℕ} (C : CrossDivisibleCluster m) :
    Disjoint (Finset.univ.image (fun i : Fin m => padicValNat 2 (C.X i)))
             (Finset.univ.image (fun j : Fin m => padicValNat 2 (C.Y j))) := by
  refine Finset.disjoint_left.mpr fun e hX hY => ?_
  rcases Finset.mem_image.mp hX with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hY with ⟨j, _, hj⟩
  exact two_adic_val_disjoint C i j hj.symm

/-- 2-adic degree-drop disjointness: at every level `e`, `rowDivSet C (2^e)` and
    `colDivSet C (2^e)` never both shrink when stepping from `2^e` to `2^(e+1)`. -/
theorem two_adic_deg_drop_disjoint {m : ℕ} (C : CrossDivisibleCluster m) (e : ℕ) :
    rowDivSet C (2 ^ (e + 1)) = rowDivSet C (2 ^ e) ∨
    colDivSet C (2 ^ (e + 1)) = colDivSet C (2 ^ e) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases two_adic_level_sets_disjoint C e with hX | hY
  · left
    ext i
    simp only [rowDivSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdvd
      exact dvd_trans (pow_dvd_pow 2 (Nat.le_succ e)) hdvd
    · intro hdvd
      have hne : C.X i ≠ 0 := Nat.ne_of_gt (C.X_pos i)
      have hle : e ≤ padicValNat 2 (C.X i) := (padicValNat_dvd_iff_le hne).mp hdvd
      have hnoteq : padicValNat 2 (C.X i) ≠ e := fun heq => by
        have hmem : i ∈ rowValSet C 2 e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rw [hX] at hmem
        exact Finset.notMem_empty i hmem
      exact (padicValNat_dvd_iff_le hne).mpr (by omega)
  · right
    ext j
    simp only [colDivSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdvd
      exact dvd_trans (pow_dvd_pow 2 (Nat.le_succ e)) hdvd
    · intro hdvd
      have hne : C.Y j ≠ 0 := Nat.ne_of_gt (lt_trans (C.X_pos j) (C.sep j j))
      have hle : e ≤ padicValNat 2 (C.Y j) := (padicValNat_dvd_iff_le hne).mp hdvd
      have hnoteq : padicValNat 2 (C.Y j) ≠ e := fun heq => by
        have hmem : j ∈ colValSet C 2 e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rw [hY] at hmem
        exact Finset.notMem_empty j hmem
      exact (padicValNat_dvd_iff_le hne).mpr (by omega)

/-- Exact `p`-adic valuation of `L_gap`:
    `v_p(L_gap) = min(max_i v_p(X_i), max_j v_p(Y_j))`. -/
theorem Lgap_padicVal_eq_min_sup {m p : ℕ} (hm : 0 < m) (hp : Nat.Prime p)
    (C : CrossDivisibleCluster m) :
    padicValNat p C.L_gap =
      min (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i : Fin m => padicValNat p (C.X i)))
          (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m => padicValNat p (C.Y j))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set sX := Finset.univ.sup' hne (fun i : Fin m => padicValNat p (C.X i))
  set sY := Finset.univ.sup' hne (fun j : Fin m => padicValNat p (C.Y j))
  have hLne : C.L_gap ≠ 0 := lgap_ne_zero C
  apply le_antisymm
  · rw [← Nat.factorization_def C.L_gap hp]
    refine factorization_lcm_le Finset.univ (fun q : Fin m × Fin m => C.gap q.1 q.2) p (min sX sY)
      (fun q _ => Nat.ne_of_gt (C.gap_pos q.1 q.2)) ?_
    intro q _
    rw [Nat.factorization_def _ hp, gap_padicVal_eq_min hp C q.1 q.2]
    exact min_le_min
      (Finset.le_sup' (f := fun i => padicValNat p (C.X i)) (Finset.mem_univ q.1))
      (Finset.le_sup' (f := fun j => padicValNat p (C.Y j)) (Finset.mem_univ q.2))
  · obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin m => padicValNat p (C.X i))
    obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin m => padicValNat p (C.Y j))
    have hdvd : C.gap i0 j0 ∣ C.L_gap := by
      dsimp [CrossDivisibleCluster.L_gap]
      exact Finset.dvd_lcm (Finset.mem_univ (i0, j0))
    have hle : padicValNat p (C.gap i0 j0) ≤ padicValNat p C.L_gap :=
      (padicValNat_dvd_iff_le hLne).mp (dvd_trans pow_padicValNat_dvd hdvd)
    rw [gap_padicVal_eq_min hp C i0 j0] at hle
    change sX = padicValNat p (C.X i0) at hi0
    change sY = padicValNat p (C.Y j0) at hj0
    rw [← hi0, ← hj0] at hle
    exact hle

/-- 2-adic asymmetry at `v_2(L_gap)`: strictly one side is capped at `v_2(L_gap)`
    while the opposite side contains an element with strictly larger 2-adic valuation. -/
theorem two_adic_Lgap_val_one_side_exceeds {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m) :
    ((∀ i : Fin m, padicValNat 2 (C.X i) ≤ padicValNat 2 C.L_gap) ∧
     (∃ j : Fin m, padicValNat 2 C.L_gap < padicValNat 2 (C.Y j))) ∨
    ((∀ j : Fin m, padicValNat 2 (C.Y j) ≤ padicValNat 2 C.L_gap) ∧
     (∃ i : Fin m, padicValNat 2 C.L_gap < padicValNat 2 (C.X i))) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set sX := Finset.univ.sup' hne (fun i : Fin m => padicValNat 2 (C.X i))
  set sY := Finset.univ.sup' hne (fun j : Fin m => padicValNat 2 (C.Y j))
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin m => padicValNat 2 (C.X i))
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin m => padicValNat 2 (C.Y j))
  change sX = padicValNat 2 (C.X i0) at hi0
  change sY = padicValNat 2 (C.Y j0) at hj0
  have hneq : sX ≠ sY := fun heq =>
    two_adic_val_disjoint C i0 j0 (hi0.symm.trans (heq.trans hj0))
  have hL := Lgap_padicVal_eq_min_sup hm Nat.prime_two C
  change padicValNat 2 C.L_gap = min sX sY at hL
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · left
    rw [hL, min_eq_left (le_of_lt hlt)]
    exact ⟨fun i => Finset.le_sup' (f := fun i => padicValNat 2 (C.X i)) (Finset.mem_univ i),
           ⟨j0, by rw [← hj0]; exact hlt⟩⟩
  · right
    rw [hL, min_eq_right (le_of_lt hgt)]
    exact ⟨fun j => Finset.le_sup' (f := fun j => padicValNat 2 (C.Y j)) (Finset.mem_univ j),
           ⟨i0, by rw [← hi0]; exact hgt⟩⟩

/-- Counting constraint on active 2-adic levels up to `v_2(L_gap)`:
    the disjoint row and column level sets in `[0, v_2(L_gap)]` have total size
    at most `v_2(L_gap) + 1`. -/
theorem two_adic_level_count_le_Lgap_val {m : ℕ} (C : CrossDivisibleCluster m) :
    ((Finset.univ.image (fun i : Fin m => padicValNat 2 (C.X i))).filter
      (fun e => e ≤ padicValNat 2 C.L_gap)).card +
    ((Finset.univ.image (fun j : Fin m => padicValNat 2 (C.Y j))).filter
      (fun e => e ≤ padicValNat 2 C.L_gap)).card ≤
      padicValNat 2 C.L_gap + 1 := by
  let EX := (Finset.univ.image (fun i : Fin m => padicValNat 2 (C.X i))).filter
    (fun e => e ≤ padicValNat 2 C.L_gap)
  let EY := (Finset.univ.image (fun j : Fin m => padicValNat 2 (C.Y j))).filter
    (fun e => e ≤ padicValNat 2 C.L_gap)
  have hdisj : Disjoint EX EY :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (two_adic_level_image_disjoint C)
  have hsub : EX ∪ EY ⊆ Finset.range (padicValNat 2 C.L_gap + 1) := by
    intro e he
    refine Finset.mem_range.mpr ?_
    rcases Finset.mem_union.mp he with hx | hy
    · have := (Finset.mem_filter.mp hx).2; omega
    · have := (Finset.mem_filter.mp hy).2; omega
  calc
    EX.card + EY.card = (EX ∪ EY).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.range (padicValNat 2 C.L_gap + 1)).card := Finset.card_le_card hsub
    _ = padicValNat 2 C.L_gap + 1 := Finset.card_range _

/-- `p`-adic level pigeonhole (rows): if at least `p` rows share the same valuation
    `v_p(X_i) = e`, then some pair `i < i'` in `rowValSet C p e` satisfies
    `p ^ (e + 1) ∣ X_{i'} - X_i`. (Tight: only `p` rows needed since digit `0` is excluded.) -/
theorem padic_level_pigeonhole_row {m p e : ℕ} (hp : Nat.Prime p)
    (C : CrossDivisibleCluster m) (hcard : p ≤ (rowValSet C p e).card) :
    ∃ i ∈ rowValSet C p e, ∃ i' ∈ rowValSet C p e,
      i < i' ∧ p ^ (e + 1) ∣ C.X i' - C.X i := by
  have : Fact p.Prime := ⟨hp⟩
  let digits := (Finset.range p).erase 0
  have hdcard : digits.card < (rowValSet C p e).card := by
    have hmem0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have : digits.card = p - 1 := by
      rw [Finset.card_erase_of_mem hmem0, Finset.card_range]
    have := hp.two_le
    omega
  have hmaps : ∀ i ∈ rowValSet C p e, (C.X i / p ^ e) % p ∈ digits := by
    intro i hi
    have hve : padicValNat p (C.X i) = e := (Finset.mem_filter.mp hi).2
    have hnd : ¬ p ∣ C.X i / p ^ e :=
      not_dvd_div_pow_padicVal hp (Nat.ne_of_gt (C.X_pos i)) hve
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
    intro h0
    exact hnd (Nat.dvd_of_mod_eq_zero h0)
  obtain ⟨i1, h1, i2, h2, hne, hmeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hdcard hmaps
  have hve1 : padicValNat p (C.X i1) = e := (Finset.mem_filter.mp h1).2
  have hve2 : padicValNat p (C.X i2) = e := (Finset.mem_filter.mp h2).2
  have hd1 : p ^ e ∣ C.X i1 := by rw [← hve1]; exact pow_padicValNat_dvd
  have hd2 : p ^ e ∣ C.X i2 := by rw [← hve2]; exact pow_padicValNat_dvd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i1, h1, i2, h2, hlt, pow_succ_dvd_sub_of_mod_eq hd1 hd2 (C.X_strictMono hlt) hmeq⟩
  · exact ⟨i2, h2, i1, h1, hgt, pow_succ_dvd_sub_of_mod_eq hd2 hd1 (C.X_strictMono hgt) hmeq.symm⟩

/-- `p`-adic level pigeonhole (columns): symmetric statement for `Y_j`. -/
theorem padic_level_pigeonhole_col {m p e : ℕ} (hp : Nat.Prime p)
    (C : CrossDivisibleCluster m) (hcard : p ≤ (colValSet C p e).card) :
    ∃ j ∈ colValSet C p e, ∃ j' ∈ colValSet C p e,
      j < j' ∧ p ^ (e + 1) ∣ C.Y j' - C.Y j := by
  have : Fact p.Prime := ⟨hp⟩
  let digits := (Finset.range p).erase 0
  have hdcard : digits.card < (colValSet C p e).card := by
    have hmem0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have : digits.card = p - 1 := by
      rw [Finset.card_erase_of_mem hmem0, Finset.card_range]
    have := hp.two_le
    omega
  have hmaps : ∀ j ∈ colValSet C p e, (C.Y j / p ^ e) % p ∈ digits := by
    intro j hj
    have hve : padicValNat p (C.Y j) = e := (Finset.mem_filter.mp hj).2
    have hYpos : 0 < C.Y j := lt_trans (C.X_pos j) (C.sep j j)
    have hnd : ¬ p ∣ C.Y j / p ^ e :=
      not_dvd_div_pow_padicVal hp (Nat.ne_of_gt hYpos) hve
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
    intro h0
    exact hnd (Nat.dvd_of_mod_eq_zero h0)
  obtain ⟨j1, h1, j2, h2, hne, hmeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hdcard hmaps
  have hve1 : padicValNat p (C.Y j1) = e := (Finset.mem_filter.mp h1).2
  have hve2 : padicValNat p (C.Y j2) = e := (Finset.mem_filter.mp h2).2
  have hd1 : p ^ e ∣ C.Y j1 := by rw [← hve1]; exact pow_padicValNat_dvd
  have hd2 : p ^ e ∣ C.Y j2 := by rw [← hve2]; exact pow_padicValNat_dvd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨j1, h1, j2, h2, hlt, pow_succ_dvd_sub_of_mod_eq hd1 hd2 (C.Y_strictMono hlt) hmeq⟩
  · exact ⟨j2, h2, j1, h1, hgt, pow_succ_dvd_sub_of_mod_eq hd2 hd1 (C.Y_strictMono hgt) hmeq.symm⟩

/-- For `p = 2`, EVERY pair `i < i'` in the same 2-adic row level satisfies
    `2 ^ (e + 1) ∣ X_{i'} - X_i`. -/
theorem two_adic_level_all_pairs_dvd_row {m e : ℕ} (C : CrossDivisibleCluster m)
    {i i' : Fin m} (hi : i ∈ rowValSet C 2 e) (hi' : i' ∈ rowValSet C 2 e) (hlt : i < i') :
    2 ^ (e + 1) ∣ C.X i' - C.X i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hve1 : padicValNat 2 (C.X i) = e := (Finset.mem_filter.mp hi).2
  have hve2 : padicValNat 2 (C.X i') = e := (Finset.mem_filter.mp hi').2
  have hnd1 := not_dvd_div_pow_padicVal Nat.prime_two (Nat.ne_of_gt (C.X_pos i)) hve1
  have hnd2 := not_dvd_div_pow_padicVal Nat.prime_two (Nat.ne_of_gt (C.X_pos i')) hve2
  have hm1 : (C.X i / 2 ^ e) % 2 = 1 := by
    have := Nat.mod_lt (C.X i / 2 ^ e) (by norm_num : 0 < 2)
    have hne : (C.X i / 2 ^ e) % 2 ≠ 0 := fun h0 => hnd1 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hm2 : (C.X i' / 2 ^ e) % 2 = 1 := by
    have := Nat.mod_lt (C.X i' / 2 ^ e) (by norm_num : 0 < 2)
    have hne : (C.X i' / 2 ^ e) % 2 ≠ 0 := fun h0 => hnd2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hd1 : 2 ^ e ∣ C.X i := by rw [← hve1]; exact pow_padicValNat_dvd
  have hd2 : 2 ^ e ∣ C.X i' := by rw [← hve2]; exact pow_padicValNat_dvd
  exact pow_succ_dvd_sub_of_mod_eq hd1 hd2 (C.X_strictMono hlt) (by rw [hm1, hm2])

/-- For `p = 2`, EVERY pair `j < j'` in the same 2-adic column level satisfies
    `2 ^ (e + 1) ∣ Y_{j'} - Y_j`. -/
theorem two_adic_level_all_pairs_dvd_col {m e : ℕ} (C : CrossDivisibleCluster m)
    {j j' : Fin m} (hj : j ∈ colValSet C 2 e) (hj' : j' ∈ colValSet C 2 e) (hlt : j < j') :
    2 ^ (e + 1) ∣ C.Y j' - C.Y j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hve1 : padicValNat 2 (C.Y j) = e := (Finset.mem_filter.mp hj).2
  have hve2 : padicValNat 2 (C.Y j') = e := (Finset.mem_filter.mp hj').2
  have hY1 : 0 < C.Y j := lt_trans (C.X_pos j) (C.sep j j)
  have hY2 : 0 < C.Y j' := lt_trans (C.X_pos j') (C.sep j' j')
  have hnd1 := not_dvd_div_pow_padicVal Nat.prime_two (Nat.ne_of_gt hY1) hve1
  have hnd2 := not_dvd_div_pow_padicVal Nat.prime_two (Nat.ne_of_gt hY2) hve2
  have hm1 : (C.Y j / 2 ^ e) % 2 = 1 := by
    have := Nat.mod_lt (C.Y j / 2 ^ e) (by norm_num : 0 < 2)
    have hne : (C.Y j / 2 ^ e) % 2 ≠ 0 := fun h0 => hnd1 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hm2 : (C.Y j' / 2 ^ e) % 2 = 1 := by
    have := Nat.mod_lt (C.Y j' / 2 ^ e) (by norm_num : 0 < 2)
    have hne : (C.Y j' / 2 ^ e) % 2 ≠ 0 := fun h0 => hnd2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hd1 : 2 ^ e ∣ C.Y j := by rw [← hve1]; exact pow_padicValNat_dvd
  have hd2 : 2 ^ e ∣ C.Y j' := by rw [← hve2]; exact pow_padicValNat_dvd
  exact pow_succ_dvd_sub_of_mod_eq hd1 hd2 (C.Y_strictMono hlt) (by rw [hm1, hm2])

/-! ## 2. Exact CRT-Compatibility Necessary Conditions via Row/Column LCMs -/

/-- Row LCM `L_i = lcm_j (Y_j - X_i)`. -/
def rowLcm {m : ℕ} (C : CrossDivisibleCluster m) (i : Fin m) : ℕ :=
  (Finset.univ : Finset (Fin m)).lcm (fun j => C.gap i j)

/-- Column LCM `R_j = lcm_i (Y_j - X_i)`. -/
def colLcm {m : ℕ} (C : CrossDivisibleCluster m) (j : Fin m) : ℕ :=
  (Finset.univ : Finset (Fin m)).lcm (fun i => C.gap i j)

/-- Row LCM divides `X_i`. -/
theorem rowLcm_dvd_X {m : ℕ} (C : CrossDivisibleCluster m) (i : Fin m) :
    rowLcm C i ∣ C.X i :=
  Finset.lcm_dvd fun j _ => C.cross_dvd i j

/-- Column LCM divides `Y_j`. -/
theorem colLcm_dvd_Y {m : ℕ} (C : CrossDivisibleCluster m) (j : Fin m) :
    colLcm C j ∣ C.Y j := by
  refine Finset.lcm_dvd fun i _ => ?_
  have hYeq : C.Y j = C.X i + C.gap i j := by
    dsimp [CrossDivisibleCluster.gap]
    have hlt := C.sep i j
    omega
  rw [hYeq]
  exact dvd_add (C.cross_dvd i j) (dvd_refl _)

/-- Every row LCM divides the global gap LCM `L_gap`. -/
theorem rowLcm_dvd_Lgap {m : ℕ} (C : CrossDivisibleCluster m) (i : Fin m) :
    rowLcm C i ∣ C.L_gap :=
  Finset.lcm_dvd fun j _ => Finset.dvd_lcm (Finset.mem_univ (i, j))

/-- Every column LCM divides the global gap LCM `L_gap`. -/
theorem colLcm_dvd_Lgap {m : ℕ} (C : CrossDivisibleCluster m) (j : Fin m) :
    colLcm C j ∣ C.L_gap :=
  Finset.lcm_dvd fun i _ => Finset.dvd_lcm (Finset.mem_univ (i, j))

/-- Exact row CRT-compatibility condition: for `i ≤ i'`,
    `gcd(L_i, L_{i'}) ∣ X_{i'} - X_i`. -/
theorem gcd_rowLcm_dvd_X_diff {m : ℕ} (C : CrossDivisibleCluster m)
    {i i' : Fin m} (_hi : i ≤ i') :
    Nat.gcd (rowLcm C i) (rowLcm C i') ∣ C.X i' - C.X i := by
  have h1 : Nat.gcd (rowLcm C i) (rowLcm C i') ∣ C.X i :=
    dvd_trans (Nat.gcd_dvd_left _ _) (rowLcm_dvd_X C i)
  have h2 : Nat.gcd (rowLcm C i) (rowLcm C i') ∣ C.X i' :=
    dvd_trans (Nat.gcd_dvd_right _ _) (rowLcm_dvd_X C i')
  exact Nat.dvd_sub h2 h1

/-- Exact column CRT-compatibility condition: for `j ≤ j'`,
    `gcd(R_j, R_{j'}) ∣ Y_{j'} - Y_j`. -/
theorem gcd_colLcm_dvd_Y_diff {m : ℕ} (C : CrossDivisibleCluster m)
    {j j' : Fin m} (_hj : j ≤ j') :
    Nat.gcd (colLcm C j) (colLcm C j') ∣ C.Y j' - C.Y j := by
  have h1 : Nat.gcd (colLcm C j) (colLcm C j') ∣ C.Y j :=
    dvd_trans (Nat.gcd_dvd_left _ _) (colLcm_dvd_Y C j)
  have h2 : Nat.gcd (colLcm C j) (colLcm C j') ∣ C.Y j' :=
    dvd_trans (Nat.gcd_dvd_right _ _) (colLcm_dvd_Y C j')
  exact Nat.dvd_sub h2 h1

/-- Exact row-column CRT-compatibility condition:
    `gcd(L_i, R_j) ∣ Y_j - X_i`. -/
theorem gcd_rowLcm_colLcm_dvd_gap {m : ℕ} (C : CrossDivisibleCluster m) (i j : Fin m) :
    Nat.gcd (rowLcm C i) (colLcm C j) ∣ C.gap i j := by
  have h1 : Nat.gcd (rowLcm C i) (colLcm C j) ∣ C.X i :=
    dvd_trans (Nat.gcd_dvd_left _ _) (rowLcm_dvd_X C i)
  have h2 : Nat.gcd (rowLcm C i) (colLcm C j) ∣ C.Y j :=
    dvd_trans (Nat.gcd_dvd_right _ _) (colLcm_dvd_Y C j)
  dsimp [CrossDivisibleCluster.gap]
  exact Nat.dvd_sub h2 h1

/-- Exact LCM ultrametric identity: for every prime `p` and every entry `(i, j)`,
    `v_p(gap i j) = min(v_p(rowLcm i), v_p(colLcm j))`. -/
theorem gap_padicVal_eq_min_lcm {m p : ℕ} (hp : Nat.Prime p) (C : CrossDivisibleCluster m)
    (i j : Fin m) :
    padicValNat p (C.gap i j) =
      min (padicValNat p (rowLcm C i)) (padicValNat p (colLcm C j)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hXne : C.X i ≠ 0 := Nat.ne_of_gt (C.X_pos i)
  have hYne : C.Y j ≠ 0 := Nat.ne_of_gt (lt_trans (C.X_pos i) (C.sep i j))
  have hLne : rowLcm C i ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun j' _ => Nat.ne_of_gt (C.gap_pos i j')
  have hRne : colLcm C j ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun i' _ => Nat.ne_of_gt (C.gap_pos i' j)
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact (padicValNat_dvd_iff_le hLne).mp
        (dvd_trans pow_padicValNat_dvd (Finset.dvd_lcm (Finset.mem_univ j)))
    · exact (padicValNat_dvd_iff_le hRne).mp
        (dvd_trans pow_padicValNat_dvd (Finset.dvd_lcm (Finset.mem_univ i)))
  · rw [gap_padicVal_eq_min hp C i j]
    exact min_le_min
      ((padicValNat_dvd_iff_le hXne).mp (dvd_trans pow_padicValNat_dvd (rowLcm_dvd_X C i)))
      ((padicValNat_dvd_iff_le hYne).mp (dvd_trans pow_padicValNat_dvd (colLcm_dvd_Y C j)))

/-- Strict 2-adic disjointness of `rowLcm` and `colLcm` below `v_2(L_gap)`:
    if `v_2(rowLcm i) < v_2(L_gap)`, then `v_2(rowLcm i) ≠ v_2(colLcm j)` for all `j`.
    (This justifies the exact `e < M_max` matrix staircase condition.) -/
theorem two_adic_rowLcm_colLcm_disjoint_below_Lgap {m : ℕ} (hm : 0 < m)
    (C : CrossDivisibleCluster m) (i j : Fin m)
    (hi : padicValNat 2 (rowLcm C i) < padicValNat 2 C.L_gap) :
    padicValNat 2 (rowLcm C i) ≠ padicValNat 2 (colLcm C j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hL := Lgap_padicVal_eq_min_sup hm Nat.prime_two C
  obtain ⟨iM, _, hiM⟩ := Finset.exists_mem_eq_sup' hne (fun r : Fin m => padicValNat 2 (C.X r))
  obtain ⟨jM, _, hjM⟩ := Finset.exists_mem_eq_sup' hne (fun c : Fin m => padicValNat 2 (C.Y c))
  have hXne : C.X i ≠ 0 := Nat.ne_of_gt (C.X_pos i)
  have hYne : C.Y j ≠ 0 := Nat.ne_of_gt (lt_trans (C.X_pos i) (C.sep i j))
  have hLne : rowLcm C i ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun j' _ => Nat.ne_of_gt (C.gap_pos i j')
  have hRne : colLcm C j ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun i' _ => Nat.ne_of_gt (C.gap_pos i' j)
  -- Show v_2(rowLcm i) = v_2(X_i)
  have hL_eq_X : padicValNat 2 (rowLcm C i) = padicValNat 2 (C.X i) := by
    apply le_antisymm
    · exact (padicValNat_dvd_iff_le hXne).mp (dvd_trans pow_padicValNat_dvd (rowLcm_dvd_X C i))
    · have hjM_gt : padicValNat 2 (rowLcm C i) < padicValNat 2 (C.Y jM) := by
        have h1 : padicValNat 2 C.L_gap ≤ padicValNat 2 (C.Y jM) := by
          rw [hL, hjM]; exact min_le_right _ _
        omega
      have hg_le : padicValNat 2 (C.gap i jM) ≤ padicValNat 2 (rowLcm C i) :=
        (padicValNat_dvd_iff_le hLne).mp
          (dvd_trans pow_padicValNat_dvd (Finset.dvd_lcm (Finset.mem_univ jM)))
      rw [gap_padicVal_eq_min Nat.prime_two C i jM] at hg_le
      omega
  intro heq
  -- Then v_2(colLcm j) < v_2(L_gap) as well, so v_2(colLcm j) = v_2(Y_j)
  have hj : padicValNat 2 (colLcm C j) < padicValNat 2 C.L_gap := by rwa [← heq]
  have hR_eq_Y : padicValNat 2 (colLcm C j) = padicValNat 2 (C.Y j) := by
    apply le_antisymm
    · exact (padicValNat_dvd_iff_le hYne).mp (dvd_trans pow_padicValNat_dvd (colLcm_dvd_Y C j))
    · have hiM_gt : padicValNat 2 (colLcm C j) < padicValNat 2 (C.X iM) := by
        have h1 : padicValNat 2 C.L_gap ≤ padicValNat 2 (C.X iM) := by
          rw [hL, hiM]; exact min_le_left _ _
        omega
      have hg_le : padicValNat 2 (C.gap iM j) ≤ padicValNat 2 (colLcm C j) :=
        (padicValNat_dvd_iff_le hRne).mp
          (dvd_trans pow_padicValNat_dvd (Finset.dvd_lcm (Finset.mem_univ iM)))
      rw [gap_padicVal_eq_min Nat.prime_two C iM j] at hg_le
      omega
  exact two_adic_val_disjoint C i j (hL_eq_X.symm.trans (heq.trans hR_eq_Y))

/-! ## 3. 3-Band Degree Split for Escape Hatch A -/

/-- Log-mass `∑_{pe ∈ Q} ln p` of a prime-power set `Q`. -/
noncomputable def bandLogMass (Q : Finset (ℕ × ℕ)) : ℝ :=
  ∑ pe ∈ Q, Real.log (pe.1 : ℝ)

/-- Contribution `∑_{pe ∈ Q} a_pe * b_pe * ln p` of a prime-power band to `gapLogSum C`. -/
noncomputable def bandGapSum {m : ℕ} (C : CrossDivisibleCluster m) (Q : Finset (ℕ × ℕ)) : ℝ :=
  ∑ pe ∈ Q,
    ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
    ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)

/-- Sum of adjacent row-pair log-GCDs `∑_{t < m - 1} ln gcd(X_t, X_{t+1})`. -/
noncomputable def adjGcdXSum {m : ℕ} (C : CrossDivisibleCluster m) : ℝ :=
  ∑ t : Fin (m - 1),
    Real.log (Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩) : ℝ)

/-- Sum of adjacent column-pair log-GCDs `∑_{t < m - 1} ln gcd(Y_t, Y_{t+1})`. -/
noncomputable def adjGcdYSum {m : ℕ} (C : CrossDivisibleCluster m) : ℝ :=
  ∑ t : Fin (m - 1),
    Real.log (Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩) : ℝ)

/-- Low-degree band: both row and column degrees are `≤ k`. -/
noncomputable def lowBand {m : ℕ} (C : CrossDivisibleCluster m) (k : ℕ) : Finset (ℕ × ℕ) :=
  (lgapPP C).filter (fun pe =>
    (rowDivSet C (pe.1 ^ pe.2)).card ≤ k ∧ (colDivSet C (pe.1 ^ pe.2)).card ≤ k)

/-- Row high-degree band: `a_pe > (m + 1) / 2` (forcing adjacent row pairs). -/
noncomputable def rowHighBand {m : ℕ} (C : CrossDivisibleCluster m) : Finset (ℕ × ℕ) :=
  (lgapPP C).filter (fun pe => (m + 1) / 2 < (rowDivSet C (pe.1 ^ pe.2)).card)

/-- Column high-degree band: `b_pe > (m + 1) / 2` (forcing adjacent column pairs). -/
noncomputable def colHighBand {m : ℕ} (C : CrossDivisibleCluster m) : Finset (ℕ × ℕ) :=
  (lgapPP C).filter (fun pe => (m + 1) / 2 < (colDivSet C (pe.1 ^ pe.2)).card)

/-- Combined high-degree band: `a_pe > (m + 1) / 2 ∨ b_pe > (m + 1) / 2`. -/
noncomputable def highBand {m : ℕ} (C : CrossDivisibleCluster m) : Finset (ℕ × ℕ) :=
  (lgapPP C).filter (fun pe =>
    (m + 1) / 2 < (rowDivSet C (pe.1 ^ pe.2)).card ∨
    (m + 1) / 2 < (colDivSet C (pe.1 ^ pe.2)).card)

/-- Middle-degree band: neither low nor high. -/
noncomputable def midBand {m : ℕ} (C : CrossDivisibleCluster m) (k : ℕ) : Finset (ℕ × ℕ) :=
  lgapPP C \ (lowBand C k ∪ highBand C)

/-- Disjointness of `lowBand C k` and `highBand C` whenever `k ≤ (m + 1) / 2`. -/
theorem lowBand_highBand_disjoint {m k : ℕ} (C : CrossDivisibleCluster m)
    (hk : k ≤ (m + 1) / 2) :
    Disjoint (lowBand C k) (highBand C) := by
  refine Finset.disjoint_left.mpr fun pe hL hH => ?_
  have h1 := (Finset.mem_filter.mp hL).2
  have h2 := (Finset.mem_filter.mp hH).2
  rcases h2 with hr | hc <;> omega

/-- Exact partition of `ln L_gap` across the low, middle, and high bands. -/
theorem band_partition_log_Lgap {m k : ℕ} (C : CrossDivisibleCluster m)
    (hk : k ≤ (m + 1) / 2) :
    Real.log (C.L_gap : ℝ) =
      bandLogMass (lowBand C k) + bandLogMass (midBand C k) + bandLogMass (highBand C) := by
  have hdLH := lowBand_highBand_disjoint C hk
  have hsub : lowBand C k ∪ highBand C ⊆ lgapPP C :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hunion : (lowBand C k ∪ highBand C) ∪ midBand C k = lgapPP C := by
    ext pe
    simp only [midBand, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact hsub (Finset.mem_union.mpr h)
      · exact h.1
    · intro h
      by_cases hLH : pe ∈ lowBand C k ∪ highBand C
      · exact Or.inl (Finset.mem_union.mp hLH)
      · exact Or.inr ⟨h, fun hor => hLH (Finset.mem_union.mpr hor)⟩
  have hdM : Disjoint (lowBand C k ∪ highBand C) (midBand C k) :=
    Finset.disjoint_sdiff
  rw [← sum_lgapPP_log_eq_log_Lgap]
  change bandLogMass (lgapPP C) = _
  unfold bandLogMass
  rw [← hunion, Finset.sum_union hdM, Finset.sum_union hdLH]
  ring

/-- Exact partition of `gapLogSum C` across the low, middle, and high bands. -/
theorem band_partition_gapLogSum {m k : ℕ} (C : CrossDivisibleCluster m)
    (hk : k ≤ (m + 1) / 2) :
    gapLogSum C =
      bandGapSum C (lowBand C k) + bandGapSum C (midBand C k) + bandGapSum C (highBand C) := by
  have hdLH := lowBand_highBand_disjoint C hk
  have hsub : lowBand C k ∪ highBand C ⊆ lgapPP C :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hunion : (lowBand C k ∪ highBand C) ∪ midBand C k = lgapPP C := by
    ext pe
    simp only [midBand, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact hsub (Finset.mem_union.mpr h)
      · exact h.1
    · intro h
      by_cases hLH : pe ∈ lowBand C k ∪ highBand C
      · exact Or.inl (Finset.mem_union.mp hLH)
      · exact Or.inr ⟨h, fun hor => hLH (Finset.mem_union.mpr hor)⟩
  have hdM : Disjoint (lowBand C k ∪ highBand C) (midBand C k) :=
    Finset.disjoint_sdiff
  rw [gapLogSum_eq_sum_lgapPP]
  change bandGapSum C (lgapPP C) = _
  unfold bandGapSum
  rw [← hunion, Finset.sum_union hdM, Finset.sum_union hdLH]
  ring

/-- Low-band bound: `bandGapSum C (lowBand C k) ≤ k^2 * bandLogMass (lowBand C k)`. -/
theorem lowBand_gapSum_le {m k : ℕ} (C : CrossDivisibleCluster m) :
    bandGapSum C (lowBand C k) ≤ (k : ℝ) ^ 2 * bandLogMass (lowBand C k) := by
  unfold bandGapSum bandLogMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun pe hpe => ?_
  have hmem := Finset.mem_filter.mp hpe
  have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hmem.1).1.one_le)
  have ha : ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmem.2.1
  have hb : ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmem.2.2
  have ha_nn : (0 : ℝ) ≤ ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
  have hb_nn : (0 : ℝ) ≤ ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn

/-- Middle-band bound: `bandGapSum C (midBand C k) ≤ ((m + 1) / 2)^2 * bandLogMass (midBand C k)`. -/
theorem midBand_gapSum_le {m k : ℕ} (C : CrossDivisibleCluster m) :
    bandGapSum C (midBand C k) ≤
      (((m + 1) / 2 : ℕ) : ℝ) ^ 2 * bandLogMass (midBand C k) := by
  unfold bandGapSum bandLogMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun pe hpe => ?_
  have hmem := Finset.mem_sdiff.mp hpe
  have hnotH : pe ∉ highBand C := fun hh => hmem.2 (Finset.mem_union_right _ hh)
  have hbounds : (rowDivSet C (pe.1 ^ pe.2)).card ≤ (m + 1) / 2 ∧
      (colDivSet C (pe.1 ^ pe.2)).card ≤ (m + 1) / 2 := by
    by_contra h
    push Not at h
    apply hnotH
    refine Finset.mem_filter.mpr ⟨hmem.1, ?_⟩
    by_cases ha : (rowDivSet C (pe.1 ^ pe.2)).card ≤ (m + 1) / 2
    · exact Or.inr (h ha)
    · exact Or.inl (Nat.lt_of_not_ge ha)
  have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hmem.1).1.one_le)
  have ha : ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hbounds.1
  have hb : ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hbounds.2
  have ha_nn : (0 : ℝ) ≤ ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
  have hb_nn : (0 : ℝ) ≤ ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn

/-- Trivial high-band bound: `bandGapSum C (highBand C) ≤ m^2 * bandLogMass (highBand C)`. -/
theorem highBand_gapSum_le {m : ℕ} (C : CrossDivisibleCluster m) :
    bandGapSum C (highBand C) ≤ (m : ℝ) ^ 2 * bandLogMass (highBand C) := by
  unfold bandGapSum bandLogMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun pe hpe => ?_
  have hmem := (Finset.mem_filter.mp hpe).1
  have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hmem).1.one_le)
  have ha : ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (rowDivSet C (pe.1 ^ pe.2))).trans_eq (Fintype.card_fin m)
  have hb : ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (colDivSet C (pe.1 ^ pe.2))).trans_eq (Fintype.card_fin m)
  have ha_nn : (0 : ℝ) ≤ ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
  have hb_nn : (0 : ℝ) ≤ ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn

/-- Row high-band excess bound via `path_adj_pairs_ge`:
    `∑_{pe ∈ rowHighBand C} (2 a_pe - (m + 1)) ln p ≤ adjGcdXSum C`. -/
theorem rowHighBand_excess_le_adjGcdX {m : ℕ} (hm : 1 ≤ m) (C : CrossDivisibleCluster m) :
    (∑ pe ∈ rowHighBand C,
      ((2 * (rowDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) * Real.log (pe.1 : ℝ)) ≤
      adjGcdXSum C := by
  have hQ : ∀ pe ∈ rowHighBand C, Nat.Prime pe.1 ∧ 1 ≤ pe.2 :=
    fun pe hpe => lgapPP_spec C pe (Finset.mem_filter.mp hpe).1
  have h1 : (∑ pe ∈ rowHighBand C,
      ((2 * (rowDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) * Real.log (pe.1 : ℝ)) ≤
      ∑ pe ∈ rowHighBand C,
        (((Finset.univ : Finset (Fin (m - 1))).filter
          (fun t => pe.1 ^ pe.2 ∣
            Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩))).card : ℝ) *
        Real.log (pe.1 : ℝ) := by
    refine Finset.sum_le_sum fun pe hpe => ?_
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (hQ pe hpe).1.one_le)
    have hpath := path_adj_pairs_ge hm (rowDivSet C (pe.1 ^ pe.2))
    have hfilt_eq :
        (Finset.univ : Finset (Fin (m - 1))).filter
          (fun t => (⟨t.val, by omega⟩ : Fin m) ∈ rowDivSet C (pe.1 ^ pe.2) ∧
                    (⟨t.val + 1, by omega⟩ : Fin m) ∈ rowDivSet C (pe.1 ^ pe.2)) =
        (Finset.univ : Finset (Fin (m - 1))).filter
          (fun t => pe.1 ^ pe.2 ∣
            Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩)) := by
      ext t
      simp [rowDivSet, Nat.dvd_gcd_iff]
    rw [hfilt_eq] at hpath
    have hnat : 2 * (rowDivSet C (pe.1 ^ pe.2)).card - (m + 1) ≤
        ((Finset.univ : Finset (Fin (m - 1))).filter
          (fun t => pe.1 ^ pe.2 ∣
            Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩))).card := by
      omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hlog_nn
  have h2 : (∑ pe ∈ rowHighBand C,
      (((Finset.univ : Finset (Fin (m - 1))).filter
        (fun t => pe.1 ^ pe.2 ∣
          Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩))).card : ℝ) *
      Real.log (pe.1 : ℝ)) ≤ adjGcdXSum C := by
    have hswap : (∑ pe ∈ rowHighBand C,
        (((Finset.univ : Finset (Fin (m - 1))).filter
          (fun t => pe.1 ^ pe.2 ∣
            Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩))).card : ℝ) *
        Real.log (pe.1 : ℝ)) =
        ∑ t : Fin (m - 1), ∑ pe ∈ rowHighBand C,
          if pe.1 ^ pe.2 ∣ Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩)
          then Real.log (pe.1 : ℝ) else 0 := by
      calc
        _ = ∑ pe ∈ rowHighBand C, ∑ t : Fin (m - 1),
              (if pe.1 ^ pe.2 ∣ Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩)
               then Real.log (pe.1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun pe _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = _ := Finset.sum_comm
    rw [hswap]
    unfold adjGcdXSum
    refine Finset.sum_le_sum fun t _ => ?_
    have hgpos : 0 < Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + 1, by omega⟩) :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.X_pos _)))
    exact sum_log_prime_pow_dvd_le hgpos (rowHighBand C) hQ
  exact le_trans h1 h2

/-- Column high-band excess bound via `path_adj_pairs_ge`:
    `∑_{pe ∈ colHighBand C} (2 b_pe - (m + 1)) ln p ≤ adjGcdYSum C`. -/
theorem colHighBand_excess_le_adjGcdY {m : ℕ} (hm : 1 ≤ m) (C : CrossDivisibleCluster m) :
    (∑ pe ∈ colHighBand C,
      ((2 * (colDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) * Real.log (pe.1 : ℝ)) ≤
      adjGcdYSum C := by
  have hQ : ∀ pe ∈ colHighBand C, Nat.Prime pe.1 ∧ 1 ≤ pe.2 :=
    fun pe hpe => lgapPP_spec C pe (Finset.mem_filter.mp hpe).1
  have hYpos : ∀ j : Fin m, 0 < C.Y j := fun j => lt_trans (C.X_pos j) (C.sep j j)
  have h1 : (∑ pe ∈ colHighBand C,
      ((2 * (colDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) * Real.log (pe.1 : ℝ)) ≤
      ∑ pe ∈ colHighBand C,
        (((Finset.univ : Finset (Fin (m - 1))).filter
          (fun t => pe.1 ^ pe.2 ∣
            Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩))).card : ℝ) *
        Real.log (pe.1 : ℝ) := by
    refine Finset.sum_le_sum fun pe hpe => ?_
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (hQ pe hpe).1.one_le)
    have hpath := path_adj_pairs_ge hm (colDivSet C (pe.1 ^ pe.2))
    have hfilt_eq :
        (Finset.univ : Finset (Fin (m - 1))).filter
          (fun t => (⟨t.val, by omega⟩ : Fin m) ∈ colDivSet C (pe.1 ^ pe.2) ∧
                    (⟨t.val + 1, by omega⟩ : Fin m) ∈ colDivSet C (pe.1 ^ pe.2)) =
        (Finset.univ : Finset (Fin (m - 1))).filter
          (fun t => pe.1 ^ pe.2 ∣
            Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩)) := by
      ext t
      simp [colDivSet, Nat.dvd_gcd_iff]
    rw [hfilt_eq] at hpath
    have hnat : 2 * (colDivSet C (pe.1 ^ pe.2)).card - (m + 1) ≤
        ((Finset.univ : Finset (Fin (m - 1))).filter
          (fun t => pe.1 ^ pe.2 ∣
            Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩))).card := by
      omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hlog_nn
  have h2 : (∑ pe ∈ colHighBand C,
      (((Finset.univ : Finset (Fin (m - 1))).filter
        (fun t => pe.1 ^ pe.2 ∣
          Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩))).card : ℝ) *
      Real.log (pe.1 : ℝ)) ≤ adjGcdYSum C := by
    have hswap : (∑ pe ∈ colHighBand C,
        (((Finset.univ : Finset (Fin (m - 1))).filter
          (fun t => pe.1 ^ pe.2 ∣
            Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩))).card : ℝ) *
        Real.log (pe.1 : ℝ)) =
        ∑ t : Fin (m - 1), ∑ pe ∈ colHighBand C,
          if pe.1 ^ pe.2 ∣ Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩)
          then Real.log (pe.1 : ℝ) else 0 := by
      calc
        _ = ∑ pe ∈ colHighBand C, ∑ t : Fin (m - 1),
              (if pe.1 ^ pe.2 ∣ Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩)
               then Real.log (pe.1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun pe _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = _ := Finset.sum_comm
    rw [hswap]
    unfold adjGcdYSum
    refine Finset.sum_le_sum fun t _ => ?_
    have hgpos : 0 < Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + 1, by omega⟩) :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (hYpos _)))
    exact sum_log_prime_pow_dvd_le hgpos (colHighBand C) hQ
  exact le_trans h1 h2

/-- Every prime power in `highBand C` contributes at least `ln p` to `adjGcdXSum + adjGcdYSum`. -/
theorem highBand_logMass_le_adjGcd {m : ℕ} (hm : 1 ≤ m) (C : CrossDivisibleCluster m) :
    bandLogMass (highBand C) ≤ adjGcdXSum C + adjGcdYSum C := by
  have hunion : highBand C = rowHighBand C ∪ colHighBand C := by
    ext pe; simp [highBand, rowHighBand, colHighBand, and_or_left]
  have hle_u : bandLogMass (highBand C) ≤
      bandLogMass (rowHighBand C) + bandLogMass (colHighBand C) := by
    rw [hunion]
    unfold bandLogMass
    have hui := Finset.sum_union_inter (s₁ := rowHighBand C) (s₂ := colHighBand C)
      (f := fun pe : ℕ × ℕ => Real.log (pe.1 : ℝ))
    have hi_nn : 0 ≤ ∑ pe ∈ rowHighBand C ∩ colHighBand C, Real.log (pe.1 : ℝ) :=
      Finset.sum_nonneg fun pe hpe =>
        Real.log_nonneg (by
          exact_mod_cast (lgapPP_spec C pe (Finset.mem_filter.mp (Finset.mem_inter.mp hpe).1).1).1.one_le)
    linarith
  have hR : bandLogMass (rowHighBand C) ≤ adjGcdXSum C := by
    refine le_trans ?_ (rowHighBand_excess_le_adjGcdX hm C)
    unfold bandLogMass
    refine Finset.sum_le_sum fun pe hpe => ?_
    have hmem := Finset.mem_filter.mp hpe
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hmem.1).1.one_le)
    have hge1 : 1 ≤ 2 * (rowDivSet C (pe.1 ^ pe.2)).card - (m + 1) := by omega
    have hge1_r : (1 : ℝ) ≤ ((2 * (rowDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hge1
    nlinarith
  have hC : bandLogMass (colHighBand C) ≤ adjGcdYSum C := by
    refine le_trans ?_ (colHighBand_excess_le_adjGcdY hm C)
    unfold bandLogMass
    refine Finset.sum_le_sum fun pe hpe => ?_
    have hmem := Finset.mem_filter.mp hpe
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hmem.1).1.one_le)
    have hge1 : 1 ≤ 2 * (colDivSet C (pe.1 ^ pe.2)).card - (m + 1) := by omega
    have hge1_r : (1 : ℝ) ≤ ((2 * (colDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hge1
    nlinarith
  linarith

/-- 3-band degree-split master theorem for Escape Hatch A:
    isolating the exact middle-band log-mass contribution to `gapLogSum C` while
    controlling the low band by `k^2` and the high band by `adjGcdXSum + adjGcdYSum`. -/
theorem degree_split_hatch_A_master {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ (m + 1) / 2)
    (C : CrossDivisibleCluster m) :
    gapLogSum C ≤
      (k : ℝ) ^ 2 * Real.log (C.L_gap : ℝ) +
      ((((m + 1) / 2 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) * bandLogMass (midBand C k) +
      ((m : ℝ) ^ 2 - (k : ℝ) ^ 2) * bandLogMass (highBand C) ∧
    bandLogMass (highBand C) ≤ adjGcdXSum C + adjGcdYSum C := by
  have hL := band_partition_log_Lgap C hk
  have hG := band_partition_gapLogSum C hk
  have hlow := lowBand_gapSum_le (k := k) C
  have hmid := midBand_gapSum_le (k := k) C
  have hhigh := highBand_gapSum_le C
  refine ⟨by rw [hL]; linarith, highBand_logMass_le_adjGcd hm C⟩

/-- Parameterized strict high band: prime powers with degree excess at least `δ`
    above `(m + 1) / 2`, i.e., `m + 1 + δ ≤ 2 a_pe ∨ m + 1 + δ ≤ 2 b_pe`. -/
noncomputable def strictHighBand {m : ℕ} (C : CrossDivisibleCluster m) (δ : ℕ) : Finset (ℕ × ℕ) :=
  (lgapPP C).filter (fun pe =>
    m + 1 + δ ≤ 2 * (rowDivSet C (pe.1 ^ pe.2)).card ∨
    m + 1 + δ ≤ 2 * (colDivSet C (pe.1 ^ pe.2)).card)

/-- Strict middle band between low threshold `k` and strict high threshold `(m + δ) / 2`. -/
noncomputable def strictMidBand {m : ℕ} (C : CrossDivisibleCluster m) (k δ : ℕ) : Finset (ℕ × ℕ) :=
  lgapPP C \ (lowBand C k ∪ strictHighBand C δ)

/-- Strict high-band log-mass bound:
    `δ * bandLogMass (strictHighBand C δ) ≤ adjGcdXSum C + adjGcdYSum C`. -/
theorem strictHighBand_logMass_le_adjGcd {m δ : ℕ} (hm : 1 ≤ m)
    (C : CrossDivisibleCluster m) :
    (δ : ℝ) * bandLogMass (strictHighBand C δ) ≤ adjGcdXSum C + adjGcdYSum C := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    simp only [Nat.cast_zero, zero_mul]
    have hX_nn : 0 ≤ adjGcdXSum C := Finset.sum_nonneg fun t _ =>
      Real.log_nonneg (by
        exact_mod_cast Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.X_pos _))))
    have hY_nn : 0 ≤ adjGcdYSum C := Finset.sum_nonneg fun t _ =>
      Real.log_nonneg (by
        have hYpos : 0 < C.Y ⟨t.val, by omega⟩ := lt_trans (C.X_pos ⟨t.val, by omega⟩) (C.sep _ _)
        exact_mod_cast Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt hYpos)))
    linarith
  let sR := (lgapPP C).filter (fun pe => m + 1 + δ ≤ 2 * (rowDivSet C (pe.1 ^ pe.2)).card)
  let sC := (lgapPP C).filter (fun pe => m + 1 + δ ≤ 2 * (colDivSet C (pe.1 ^ pe.2)).card)
  have hunion : strictHighBand C δ = sR ∪ sC := by
    ext pe; simp [strictHighBand, sR, sC, and_or_left]
  have hsubR : sR ⊆ rowHighBand C := by
    intro pe hpe
    have hmem := Finset.mem_filter.mp hpe
    exact Finset.mem_filter.mpr ⟨hmem.1, by omega⟩
  have hsubC : sC ⊆ colHighBand C := by
    intro pe hpe
    have hmem := Finset.mem_filter.mp hpe
    exact Finset.mem_filter.mpr ⟨hmem.1, by omega⟩
  have hR : (δ : ℝ) * bandLogMass sR ≤ adjGcdXSum C := by
    have h1 : (δ : ℝ) * bandLogMass sR ≤
        ∑ pe ∈ sR, ((2 * (rowDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) *
          Real.log (pe.1 : ℝ) := by
      unfold bandLogMass
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun pe hpe => ?_
      have hmem := Finset.mem_filter.mp hpe
      have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hmem.1).1.one_le)
      have hge : δ ≤ 2 * (rowDivSet C (pe.1 ^ pe.2)).card - (m + 1) := by omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hlog_nn
    have h2 : (∑ pe ∈ sR, ((2 * (rowDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) *
          Real.log (pe.1 : ℝ)) ≤
        ∑ pe ∈ rowHighBand C, ((2 * (rowDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) *
          Real.log (pe.1 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubR fun pe hpe _ =>
        mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe (Finset.mem_filter.mp hpe).1).1.one_le))
    exact le_trans h1 (le_trans h2 (rowHighBand_excess_le_adjGcdX hm C))
  have hC : (δ : ℝ) * bandLogMass sC ≤ adjGcdYSum C := by
    have h1 : (δ : ℝ) * bandLogMass sC ≤
        ∑ pe ∈ sC, ((2 * (colDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) *
          Real.log (pe.1 : ℝ) := by
      unfold bandLogMass
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun pe hpe => ?_
      have hmem := Finset.mem_filter.mp hpe
      have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hmem.1).1.one_le)
      have hge : δ ≤ 2 * (colDivSet C (pe.1 ^ pe.2)).card - (m + 1) := by omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hlog_nn
    have h2 : (∑ pe ∈ sC, ((2 * (colDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) *
          Real.log (pe.1 : ℝ)) ≤
        ∑ pe ∈ colHighBand C, ((2 * (colDivSet C (pe.1 ^ pe.2)).card - (m + 1) : ℕ) : ℝ) *
          Real.log (pe.1 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubC fun pe hpe _ =>
        mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe (Finset.mem_filter.mp hpe).1).1.one_le))
    exact le_trans h1 (le_trans h2 (colHighBand_excess_le_adjGcdY hm C))
  have hle_u : bandLogMass (strictHighBand C δ) ≤ bandLogMass sR + bandLogMass sC := by
    rw [hunion]
    unfold bandLogMass
    have hui := Finset.sum_union_inter (s₁ := sR) (s₂ := sC)
      (f := fun pe : ℕ × ℕ => Real.log (pe.1 : ℝ))
    have hi_nn : 0 ≤ ∑ pe ∈ sR ∩ sC, Real.log (pe.1 : ℝ) :=
      Finset.sum_nonneg fun pe hpe =>
        Real.log_nonneg (by
          exact_mod_cast (lgapPP_spec C pe (Finset.mem_filter.mp (Finset.mem_inter.mp hpe).1).1).1.one_le)
    linarith
  have hδ_nn : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
  nlinarith

/-- Parameterized strict 3-band degree-split master theorem:
    for `δ ≥ 1` and `2k ≤ m + δ`, sets `T = (m + δ) / 2` so that the strict high band
    has log-mass at most `(adjGcdXSum + adjGcdYSum) / δ`, sharply isolating the
    strict middle band `strictMidBand C k δ`. -/
theorem strict_degree_split_hatch_A_master {m k δ : ℕ} (hm : 1 ≤ m) (hδ : 1 ≤ δ)
    (hk : 2 * k ≤ m + δ) (C : CrossDivisibleCluster m) :
    gapLogSum C ≤
      (k : ℝ) ^ 2 * Real.log (C.L_gap : ℝ) +
      ((((m + δ) / 2 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) * bandLogMass (strictMidBand C k δ) +
      ((m : ℝ) ^ 2 - (k : ℝ) ^ 2) * bandLogMass (strictHighBand C δ) ∧
    (δ : ℝ) * bandLogMass (strictHighBand C δ) ≤ adjGcdXSum C + adjGcdYSum C := by
  have hdLH : Disjoint (lowBand C k) (strictHighBand C δ) := by
    refine Finset.disjoint_left.mpr fun pe hL hH => ?_
    have h1 := (Finset.mem_filter.mp hL).2
    have h2 := (Finset.mem_filter.mp hH).2
    rcases h2 with hr | hc <;> omega
  have hsub : lowBand C k ∪ strictHighBand C δ ⊆ lgapPP C :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hunion : (lowBand C k ∪ strictHighBand C δ) ∪ strictMidBand C k δ = lgapPP C := by
    ext pe
    simp only [strictMidBand, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact hsub (Finset.mem_union.mpr h)
      · exact h.1
    · intro h
      by_cases hLH : pe ∈ lowBand C k ∪ strictHighBand C δ
      · exact Or.inl (Finset.mem_union.mp hLH)
      · exact Or.inr ⟨h, fun hor => hLH (Finset.mem_union.mpr hor)⟩
  have hdM : Disjoint (lowBand C k ∪ strictHighBand C δ) (strictMidBand C k δ) :=
    Finset.disjoint_sdiff
  have hL : Real.log (C.L_gap : ℝ) =
      bandLogMass (lowBand C k) + bandLogMass (strictMidBand C k δ) +
      bandLogMass (strictHighBand C δ) := by
    rw [← sum_lgapPP_log_eq_log_Lgap]
    change bandLogMass (lgapPP C) = _
    unfold bandLogMass
    rw [← hunion, Finset.sum_union hdM, Finset.sum_union hdLH]
    ring
  have hG : gapLogSum C =
      bandGapSum C (lowBand C k) + bandGapSum C (strictMidBand C k δ) +
      bandGapSum C (strictHighBand C δ) := by
    rw [gapLogSum_eq_sum_lgapPP]
    change bandGapSum C (lgapPP C) = _
    unfold bandGapSum
    rw [← hunion, Finset.sum_union hdM, Finset.sum_union hdLH]
    ring
  have hlow := lowBand_gapSum_le (k := k) C
  have hmid : bandGapSum C (strictMidBand C k δ) ≤
      (((m + δ) / 2 : ℕ) : ℝ) ^ 2 * bandLogMass (strictMidBand C k δ) := by
    unfold bandGapSum bandLogMass
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun pe hpe => ?_
    have hmem := Finset.mem_sdiff.mp hpe
    have hnotH : pe ∉ strictHighBand C δ := fun hh => hmem.2 (Finset.mem_union_right _ hh)
    have hbounds : (rowDivSet C (pe.1 ^ pe.2)).card ≤ (m + δ) / 2 ∧
        (colDivSet C (pe.1 ^ pe.2)).card ≤ (m + δ) / 2 := by
      by_contra h
      push Not at h
      apply hnotH
      refine Finset.mem_filter.mpr ⟨hmem.1, ?_⟩
      by_cases ha : (rowDivSet C (pe.1 ^ pe.2)).card ≤ (m + δ) / 2
      · have hb : (m + δ) / 2 < (colDivSet C (pe.1 ^ pe.2)).card := h ha
        exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hmem.1).1.one_le)
    have ha : ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (((m + δ) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hbounds.1
    have hb : ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (((m + δ) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hbounds.2
    have ha_nn : (0 : ℝ) ≤ ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
    have hb_nn : (0 : ℝ) ≤ ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn
  have hhigh : bandGapSum C (strictHighBand C δ) ≤
      (m : ℝ) ^ 2 * bandLogMass (strictHighBand C δ) := by
    unfold bandGapSum bandLogMass
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun pe hpe => ?_
    have hmem := (Finset.mem_filter.mp hpe).1
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hmem).1.one_le)
    have ha : ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (rowDivSet C (pe.1 ^ pe.2))).trans_eq (Fintype.card_fin m)
    have hb : ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (colDivSet C (pe.1 ^ pe.2))).trans_eq (Fintype.card_fin m)
    have ha_nn : (0 : ℝ) ≤ ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
    have hb_nn : (0 : ℝ) ≤ ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn
  have _ := hδ
  refine ⟨by rw [hL]; linarith, strictHighBand_logMass_le_adjGcd hm C⟩

end Erdos287.Scheme24CrtBound
