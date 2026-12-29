/-
  Scheme20NonlinearHeight.lean
  ---------------------------------------------------------------------------
  Erdos Problem #287 (Project 522 / Scheme 19 -> Scheme 20)
  Round 2, Direction 1: Nonlinear Cross-Divisible Cluster Structure,
  Minimal CRT Translate Bound, Odd-Order Bonferroni Inequality, and
  Inductive CRT Compatibility Step for the Unconditional O(m^3 ln m) Theorem.
-/

import Mathlib

namespace Erdos287.Scheme20Nonlinear

open scoped BigOperators

/-! ## 1. Nonlinear Cross-Divisible Cluster Structure -/

/-- A nonlinear cross-divisible cluster of order `m`:
    `0 < X 0 < ... < X (m-1) < Y 0 < ... < Y (m-1)` with `(Y j - X i) ∣ X i`
    for all `i, j : Fin m`. -/
structure CrossDivisibleCluster (m : ℕ) where
  X : Fin m → ℕ
  Y : Fin m → ℕ
  X_pos : ∀ i, 0 < X i
  X_strictMono : StrictMono X
  Y_strictMono : StrictMono Y
  sep : ∀ i j, X i < Y j
  cross_dvd : ∀ i j, (Y j - X i) ∣ X i

end Erdos287.Scheme20Nonlinear

namespace Erdos287.Scheme20Nonlinear.CrossDivisibleCluster

open scoped BigOperators

variable {m : ℕ} (C : CrossDivisibleCluster m)

/-- The gap matrix entry `h i j = Y j - X i`. -/
def gap (i j : Fin m) : ℕ := C.Y j - C.X i

lemma gap_pos (i j : Fin m) : 0 < C.gap i j :=
  Nat.sub_pos_of_lt (C.sep i j)

lemma gap_dvd_X (i j : Fin m) : C.gap i j ∣ C.X i :=
  C.cross_dvd i j

lemma gap_dvd_Y (i j : Fin m) : C.gap i j ∣ C.Y j := by
  have hY : C.Y j = C.X i + C.gap i j := (Nat.add_sub_cancel' (le_of_lt (C.sep i j))).symm
  rw [hY]
  exact dvd_add (C.cross_dvd i j) (dvd_refl _)

/-- General divisor rectangle law: `d ∣ (Y j - X i) ↔ d ∣ X i ∧ d ∣ Y j`. -/
theorem dvd_gap_iff (d : ℕ) (i j : Fin m) :
    d ∣ C.gap i j ↔ d ∣ C.X i ∧ d ∣ C.Y j := by
  constructor
  · intro hd
    exact ⟨dvd_trans hd (C.gap_dvd_X i j), dvd_trans hd (C.gap_dvd_Y i j)⟩
  · rintro ⟨hX, hY⟩
    exact Nat.dvd_sub hY hX

/-- Prime-power rectangle law (Theorem 2):
    for every prime power `q = p ^ e`, `q ∣ h_{ij} ↔ (q ∣ X_i ∧ q ∣ Y_j)`. -/
theorem prime_pow_rect_law (p e : ℕ) (_hp : Nat.Prime p) (_he : 1 ≤ e) (i j : Fin m) :
    p ^ e ∣ C.gap i j ↔ p ^ e ∣ C.X i ∧ p ^ e ∣ C.Y j :=
  C.dvd_gap_iff (p ^ e) i j

/-- Disjoint nonzero residue law (Corollary 3.2):
    for every `d ≥ 1` (in particular every prime power `q = p ^ e`),
    if `¬ d ∣ X_i` and `¬ d ∣ Y_j`, then `X_i ≢ Y_j [MOD d]`. -/
theorem disjoint_nonzero_residues (d : ℕ) (i j : Fin m)
    (hX : ¬ d ∣ C.X i) (_hY : ¬ d ∣ C.Y j) :
    ¬ (C.X i ≡ C.Y j [MOD d]) := by
  intro hmod
  have hsub : d ∣ C.Y j - C.X i :=
    (Nat.modEq_iff_dvd' (le_of_lt (C.sep i j))).mp hmod
  exact hX ((C.dvd_gap_iff d i j).mp hsub).1

/-- Strict gap injectivity / Sidon property (Theorem 4):
    all `m^2` gaps `h_{ij} = Y_j - X_i` are pairwise distinct. -/
theorem gap_strict_injective :
    Function.Injective (fun p : Fin m × Fin m => C.gap p.1 p.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ heq
  dsimp [gap] at heq
  have h_eq : ∀ {a b a' b' : Fin m}, C.Y b - C.X a = C.Y b' - C.X a' → a < a' → False := by
    intro a b a' b' h lt
    have hXa : C.X a < C.X a' := C.X_strictMono lt
    have hdvd1 : C.gap a b ∣ C.X a := C.gap_dvd_X a b
    have hdvd2 : C.gap a b ∣ C.X a' := by
      have : C.gap a b = C.gap a' b' := h
      rw [this]
      exact C.gap_dvd_X a' b'
    have hdvd_diff : C.gap a b ∣ C.X a' - C.X a := Nat.dvd_sub hdvd2 hdvd1
    have hle : C.gap a b ≤ C.X a' - C.X a :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hXa) hdvd_diff
    have hlt : C.X a' - C.X a < C.gap a b := by
      dsimp [gap]
      have hsep' : C.X a' < C.Y b := C.sep a' b
      omega
    exact not_lt_of_ge hle hlt
  have hi : i = i' := by
    rcases lt_trichotomy i i' with hlt | h | hgt
    · exact False.elim (h_eq heq hlt)
    · exact h
    · exact False.elim (h_eq heq.symm hgt)
  subst hi
  have hj : j = j' := by
    have hYeq : C.Y j = C.Y j' := by
      have h1 : C.X i ≤ C.Y j := le_of_lt (C.sep i j)
      have h2 : C.X i ≤ C.Y j' := le_of_lt (C.sep i j')
      omega
    exact C.Y_strictMono.injective hYeq
  subst hj
  rfl

/-- Gap LCM `L_gap = lcm_{i, j} (Y_j - X_i)`. -/
def L_gap : ℕ :=
  Finset.univ.lcm (fun p : Fin m × Fin m => C.gap p.1 p.2)

/-- `L_gap` divides `lcm_i X_i` and `lcm_j Y_j`. -/
theorem L_gap_dvd_L_site_X : C.L_gap ∣ Finset.univ.lcm C.X := by
  apply Finset.lcm_dvd
  intro p _
  exact dvd_trans (C.gap_dvd_X p.1 p.2) (Finset.dvd_lcm (Finset.mem_univ p.1))

theorem L_gap_dvd_L_site_Y : C.L_gap ∣ Finset.univ.lcm C.Y := by
  apply Finset.lcm_dvd
  intro p _
  exact dvd_trans (C.gap_dvd_Y p.1 p.2) (Finset.dvd_lcm (Finset.mem_univ p.2))

end Erdos287.Scheme20Nonlinear.CrossDivisibleCluster

namespace Erdos287.Scheme20Nonlinear

open scoped BigOperators

/-! ## 2. Exact Difference-Table CRT Minimal Translate Bound (Theorem 1) -/

/-- A positive integer `x` in `(u0, u0 + L]` matching any residue class `r0 [MOD L]`. -/
lemma exists_modEq_in_interval (r0 u0 L : ℕ) (hL : 0 < L) :
    ∃ x : ℕ, x ≡ r0 [MOD L] ∧ u0 < x ∧ x ≤ u0 + L := by
  let off := (r0 % L + L - (u0 + 1) % L) % L
  refine ⟨u0 + 1 + off, ?_, ?_, ?_⟩
  · dsimp [Nat.ModEq, off]
    have h1 : (u0 + 1) % L < L := Nat.mod_lt _ hL
    have h2 : (u0 + 1 + (r0 % L + L - (u0 + 1) % L) % L) % L
            = ((u0 + 1) % L + (r0 % L + L - (u0 + 1) % L)) % L := by
      simp [Nat.add_mod]
    rw [h2]
    have h3 : (u0 + 1) % L + (r0 % L + L - (u0 + 1) % L) = r0 % L + L := by omega
    rw [h3]
    simp
  · omega
  · have hoff : off < L := Nat.mod_lt _ hL
    omega

/-- Minimal translate upper bound (Theorem 1):
    Given a difference table `(u, v)` (`u` strictly decreasing with `u_{m-1} = 0`,
    `v` strictly increasing with `v_0 > 0`) and a common CRT solution `r0` satisfying
    `(u i + v j) ∣ (r0 - u i)` (in `ℤ`, equivalently `r0 ≡ u i [MOD L_gap_i]`),
    there exists a `CrossDivisibleCluster m` with `Y ⟨m-1, _⟩ ≤ 2 * L_gap`. -/
theorem crt_minimal_translate_bound {m : ℕ} (hm : 0 < m)
    (u v : Fin m → ℕ)
    (hu_dec : StrictAnti u)
    (_hu_last : u ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = 0)
    (hv_inc : StrictMono v)
    (hv_pos : ∀ j, 0 < v j)
    (r0 : ℕ)
    (hcompat : ∀ i j, r0 ≡ u i [MOD (u i + v j)]) :
    let L_gap := Finset.univ.lcm (fun p : Fin m × Fin m => u p.1 + v p.2)
    ∃ C : CrossDivisibleCluster m,
      (∀ i j, C.gap i j = u i + v j) ∧
      C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ 2 * L_gap := by
  intro L_gap
  let i0 : Fin m := ⟨0, hm⟩
  let im : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hpos_gap : ∀ i j, 0 < u i + v j := fun i j => Nat.add_pos_right _ (hv_pos j)
  have hL_pos : 0 < L_gap := by
    refine Nat.pos_of_ne_zero ?_
    exact Finset.lcm_ne_zero_iff.mpr fun p _ => Nat.ne_of_gt (hpos_gap p.1 p.2)
  obtain ⟨x, hx_mod, hx_gt, hx_le⟩ := exists_modEq_in_interval r0 (u i0) L_gap hL_pos
  have hu_le_u0 : ∀ i, u i ≤ u i0 := fun i => by
    rcases eq_or_lt_of_le (show i0 ≤ i from Nat.zero_le i.val) with h | h
    · rw [← h]
    · exact le_of_lt (hu_dec h)
  refine ⟨{
    X := fun i => x - u i
    Y := fun j => x + v j
    X_pos := fun i => by
      have := hu_le_u0 i
      omega
    X_strictMono := fun a b hab => by
      have h1 : u b < u a := hu_dec hab
      have h2 : u a ≤ u i0 := hu_le_u0 a
      dsimp; omega
    Y_strictMono := fun a b hab => by
      have := hv_inc hab
      dsimp; omega
    sep := fun i j => by
      have h1 : u i ≤ u i0 := hu_le_u0 i
      have h2 : 0 < v j := hv_pos j
      omega
    cross_dvd := fun i j => by
      have hgap_eq : x + v j - (x - u i) = u i + v j := by
        have h1 : u i ≤ u i0 := hu_le_u0 i
        omega
      rw [hgap_eq]
      have hdvd_L : (u i + v j) ∣ L_gap :=
        Finset.dvd_lcm (Finset.mem_univ (i, j))
      have hx_mod_ij : x ≡ u i [MOD (u i + v j)] :=
        Nat.ModEq.trans (Nat.ModEq.of_dvd hdvd_L hx_mod) (hcompat i j)
      have hle_x : u i ≤ x := by
        have := hu_le_u0 i
        omega
      exact (Nat.modEq_iff_dvd' hle_x).mp hx_mod_ij.symm
  }, ?_, ?_⟩
  · intro i j
    dsimp [CrossDivisibleCluster.gap]
    have h1 : u i ≤ u i0 := hu_le_u0 i
    omega
  · dsimp
    have hdvd_max : (u i0 + v im) ∣ L_gap :=
      Finset.dvd_lcm (Finset.mem_univ (i0, im))
    have hmax_le : u i0 + v im ≤ L_gap := Nat.le_of_dvd hL_pos hdvd_max
    dsimp [im] at hmax_le
    omega

/-! ## 3. Elementary Odd-Order Bonferroni Inequality -/

/-- Exact telescoping identity:
    `∑_{t=0}^{k} (-1)^t C(n, t) = (-1)^k C(n-1, k)` for `n ≥ 1`. -/
lemma alt_choose_sum_succ (n k : ℕ) :
    (∑ t ∈ Finset.range (k + 1), (-1 : ℤ) ^ t * (Nat.choose (n + 1) t : ℤ))
      = (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Nat.choose_succ_succ]
    push_cast
    ring

/-- Odd-order Bonferroni inequality:
    for all `n, r : ℕ` with `1 ≤ r`,
    `∑_{t=0}^{2r-1} (-1)^t C(n, t) ≤ 1_{n = 0}`. -/
theorem bonferroni_odd_ineq (n r : ℕ) (hr : 1 ≤ r) :
    (∑ t ∈ Finset.range (2 * r), (-1 : ℤ) ^ t * (Nat.choose n t : ℤ))
      ≤ (if n = 0 then (1 : ℤ) else 0) := by
  cases n with
  | zero =>
    have hsplit : 2 * r = 1 + (2 * r - 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hrest : ∑ x ∈ Finset.range (2 * r - 1),
        (-1 : ℤ) ^ (1 + x) * (Nat.choose 0 (1 + x) : ℤ) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have : Nat.choose 0 (1 + x) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    simp [hrest]
  | succ m =>
    have hpos : 2 * r = (2 * r - 1) + 1 := by omega
    rw [hpos, alt_choose_sum_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hodd : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
    rw [hodd.neg_one_pow]
    have hnn : (0 : ℤ) ≤ (Nat.choose m (2 * r - 1) : ℤ) := Nat.cast_nonneg _
    linarith

/-! ## 4. Inductive CRT Compatibility Step for the O(m^3 ln m) Theorem -/

/-- Exact pairwise divisibility invariant for a rectangular difference table `(u, v)`:
    for all distinct row indices `a ≠ a'` and all column indices `b, b'`,
    `gcd (u a + v b) (u a' + v b') ∣ (u a - u a')` (in `ℤ`).
    Note: this is equivalent to `gcd(L_a, L_{a'}) ∣ (u a - u a')` for all `a ≠ a'`. -/
def CRTCompatibleRect {r c : ℕ} (u : Fin r → ℤ) (v : Fin c → ℤ) : Prop :=
  ∀ (a a' : Fin r) (b b' : Fin c), a ≠ a' →
    (Int.gcd (u a + v b) (u a' + v b') : ℤ) ∣ (u a - u a')

/-- Every prime divisor `p` of `1 + Q * t` satisfies `¬ (p ∣ Q)`,
    hence if `Q = ∏_{p ≤ R0} p`, then `p > R0`. -/
lemma prime_dvd_one_add_mul_not_dvd {p Q t : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ 1 + Q * t) : ¬ (p ∣ Q) := by
  intro hQ
  have h1 : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_left hQ t)).mp hd
  exact hp.not_dvd_one h1

lemma prime_dvd_one_add_primorial_gt {p R0 t : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ 1 + (∏ q ∈ (Finset.range (R0 + 1)).filter Nat.Prime, q) * t) :
    R0 < p := by
  by_contra hle
  push Not at hle
  have hmem : p ∈ (Finset.range (R0 + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hp⟩
  have hQ : p ∣ ∏ q ∈ (Finset.range (R0 + 1)).filter Nat.Prime, q :=
    Finset.dvd_prod_of_mem _ hmem
  exact prime_dvd_one_add_mul_not_dvd hp hd hQ

/-- Key inductive CRT row-extension step:
    if `(u, v)` is `CRTCompatibleRect` and `u_new` satisfies
    `gcd (u_new + v b) (u a + v b') = 1` for all `a, b, b'`,
    then appending `u_new` preserves `CRTCompatibleRect`. -/
theorem pairwise_coprime_crt_row_step {r c : ℕ}
    (u : Fin r → ℤ) (v : Fin c → ℤ) (u_new : ℤ)
    (hprev : CRTCompatibleRect u v)
    (hcop : ∀ (a : Fin r) (b b' : Fin c),
      Int.gcd (u_new + v b) (u a + v b') = 1) :
    CRTCompatibleRect (Fin.snoc u u_new) v := by
  intro a a' b b' hne
  induction a using Fin.lastCases with
  | last =>
    induction a' using Fin.lastCases with
    | last => exact (hne rfl).elim
    | cast a0 =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hcop a0 b b']
      exact one_dvd _
  | cast a0 =>
    induction a' using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [Int.gcd_comm, hcop a0 b' b]
      exact one_dvd _
    | cast a1 =>
      simp only [Fin.snoc_castSucc]
      have hne' : a0 ≠ a1 := fun h => hne (by rw [h])
      exact hprev a0 a1 b b' hne'

/-- Key inductive CRT column-extension step:
    if `(u, v)` is `CRTCompatibleRect` and `v_new` satisfies
    `gcd (u a + v_new) (u a' + v b) = 1` for all `a, a', b`,
    then appending `v_new` preserves `CRTCompatibleRect`.
    Crucially, same-column pairs `(a, new)` and `(a', new)` satisfy
    `gcd (u a + v_new) (u a' + v_new) ∣ (u a - u a')` automatically by subtraction! -/
theorem pairwise_coprime_crt_col_step {r c : ℕ}
    (u : Fin r → ℤ) (v : Fin c → ℤ) (v_new : ℤ)
    (hprev : CRTCompatibleRect u v)
    (hcop : ∀ (a a' : Fin r) (b : Fin c),
      Int.gcd (u a + v_new) (u a' + v b) = 1) :
    CRTCompatibleRect u (Fin.snoc v v_new) := by
  intro a a' b b' hne
  induction b using Fin.lastCases with
  | last =>
    induction b' using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      have h1 : (Int.gcd (u a + v_new) (u a' + v_new) : ℤ) ∣ (u a + v_new) :=
        Int.gcd_dvd_left _ _
      have h2 : (Int.gcd (u a + v_new) (u a' + v_new) : ℤ) ∣ (u a' + v_new) :=
        Int.gcd_dvd_right _ _
      have hsub := dvd_sub h1 h2
      have hsimp : (u a + v_new) - (u a' + v_new) = u a - u a' := by ring
      rwa [hsimp] at hsub
    | cast b0 =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hcop a a' b0]
      exact one_dvd _
  | cast b0 =>
    induction b' using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [Int.gcd_comm, hcop a' a b0]
      exact one_dvd _
    | cast b1 =>
      simp only [Fin.snoc_castSucc]
      exact hprev a a' b0 b1 hne

/-- Reversing rows (`u_rev i := u (Fin.rev i)`) preserves `CRTCompatibleRect`. -/
theorem crt_compatible_rev {r c : ℕ} (u : Fin r → ℤ) (v : Fin c → ℤ)
    (h : CRTCompatibleRect u v) :
    CRTCompatibleRect (fun i => u i.rev) v := by
  intro a a' b b' hne
  exact h a.rev a'.rev b b' (fun heq => hne (Fin.rev_injective heq))

/-- For a prime `p` and `e ≥ 1`, `p ^ e ∣ Nat.lcm a b ↔ p ^ e ∣ a ∨ p ^ e ∣ b` (when `a, b ≠ 0`). -/
lemma prime_pow_dvd_lcm_iff {p e a b : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    p ^ e ∣ Nat.lcm a b ↔ p ^ e ∣ a ∨ p ^ e ∣ b := by
  have hlab : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  rw [hp.pow_dvd_iff_le_factorization hlab,
      hp.pow_dvd_iff_le_factorization ha,
      hp.pow_dvd_iff_le_factorization hb,
      Nat.factorization_lcm ha hb,
      Finsupp.sup_apply, le_sup_iff]

/-- For a prime `p` and `e ≥ 1`, `p ^ e ∣ Finset.lcm s f → ∃ x ∈ s, p ^ e ∣ f x`. -/
lemma exists_of_prime_pow_dvd_finset_lcm {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℕ} {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (hf : ∀ x ∈ s, f x ≠ 0) (hd : p ^ e ∣ s.lcm f) :
    ∃ x ∈ s, p ^ e ∣ f x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hd
    exact False.elim ((Nat.not_dvd_of_pos_of_lt Nat.one_pos (Nat.one_lt_pow (by omega) hp.one_lt)) hd)
  | @insert a t hat ih =>
    rw [Finset.lcm_insert] at hd
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht_all : ∀ x ∈ t, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have ht_ne : t.lcm f ≠ 0 := Finset.lcm_ne_zero_iff.mpr ht_all
    rcases (prime_pow_dvd_lcm_iff hp ha ht_ne).mp hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨x, hx, hxd⟩ := ih ht_all h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩

/-- Equivalence of pairwise gap coprimality condition with row-LCM CRT condition:
    `CRTCompatibleRect u v ↔ ∀ a ≠ a', gcd(L_a, L_{a'}) ∣ (u a - u a')`.
    Uses `exists_of_prime_pow_dvd_finset_lcm` (complete factorization proof). -/
theorem crt_compatible_iff_row_lcm_gcd {r c : ℕ}
    (u : Fin r → ℕ) (v : Fin c → ℕ)
    (hpos : ∀ a b, 0 < u a + v b) :
    CRTCompatibleRect (fun a => (u a : ℤ)) (fun b => (v b : ℤ)) ↔
      ∀ a a' : Fin r, a ≠ a' →
        (Nat.gcd (Finset.univ.lcm (fun b => u a + v b))
                 (Finset.univ.lcm (fun b => u a' + v b)) : ℤ)
          ∣ ((u a : ℤ) - (u a' : ℤ)) := by
  constructor
  · intro h a a' hne
    let La := Finset.univ.lcm (fun b => u a + v b)
    let La' := Finset.univ.lcm (fun b => u a' + v b)
    have hLa_ne : La ≠ 0 :=
      Finset.lcm_ne_zero_iff.mpr fun b _ => Nat.ne_of_gt (hpos a b)
    have hLa'_ne : La' ≠ 0 :=
      Finset.lcm_ne_zero_iff.mpr fun b _ => Nat.ne_of_gt (hpos a' b)
    let d : ℕ := ((u a : ℤ) - (u a' : ℤ)).natAbs
    rw [← Int.natAbs_dvd_natAbs]
    have hnat : Nat.gcd La La' ∣ d := by
      by_cases hd0 : d = 0
      · rw [hd0]; exact dvd_zero _
      · rw [← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hLa_ne) hd0]
        intro p
        by_cases hp : p.Prime
        · set e := (Nat.gcd La La').factorization p
          by_cases he0 : e = 0
          · rw [he0]; exact Nat.zero_le _
          · have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
            have hpe_gcd : p ^ e ∣ Nat.gcd La La' :=
              (hp.pow_dvd_iff_le_factorization (Nat.gcd_ne_zero_left hLa_ne)).mpr le_rfl
            have hpe_La : p ^ e ∣ La := dvd_trans hpe_gcd (Nat.gcd_dvd_left _ _)
            have hpe_La' : p ^ e ∣ La' := dvd_trans hpe_gcd (Nat.gcd_dvd_right _ _)
            obtain ⟨b, _, hb⟩ := exists_of_prime_pow_dvd_finset_lcm hp he1
              (fun x _ => Nat.ne_of_gt (hpos a x)) hpe_La
            obtain ⟨b', _, hb'⟩ := exists_of_prime_pow_dvd_finset_lcm hp he1
              (fun x _ => Nat.ne_of_gt (hpos a' x)) hpe_La'
            have hpe_pair : p ^ e ∣ Nat.gcd (u a + v b) (u a' + v b') :=
              Nat.dvd_gcd hb hb'
            have hpair_d : Nat.gcd (u a + v b) (u a' + v b') ∣ d := by
              have hZ := h a a' b b' hne
              rw [← Int.natAbs_dvd_natAbs] at hZ
              have hgcd : Int.gcd ((u a : ℤ) + (v b : ℤ)) ((u a' : ℤ) + (v b' : ℤ)) =
                  Nat.gcd (u a + v b) (u a' + v b') := by
                rw [← Int.natCast_add, ← Int.natCast_add, Int.gcd_natCast_natCast]
              simpa [d, hgcd] using hZ
            exact (hp.pow_dvd_iff_le_factorization hd0).mp (dvd_trans hpe_pair hpair_d)
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    simpa [d] using hnat
  · intro h a a' b b' hne
    have h1 : u a + v b ∣ Finset.univ.lcm (fun x : Fin c => u a + v x) :=
      Finset.dvd_lcm (Finset.mem_univ b)
    have h2 : u a' + v b' ∣ Finset.univ.lcm (fun x : Fin c => u a' + v x) :=
      Finset.dvd_lcm (Finset.mem_univ b')
    have hg : Nat.gcd (u a + v b) (u a' + v b') ∣
        Nat.gcd (Finset.univ.lcm (fun x : Fin c => u a + v x))
                (Finset.univ.lcm (fun x : Fin c => u a' + v x)) :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) h1)
                  (dvd_trans (Nat.gcd_dvd_right _ _) h2)
    have hgZ : (Int.gcd ((u a : ℤ) + (v b : ℤ)) ((u a' : ℤ) + (v b' : ℤ)) : ℤ) ∣
        (Nat.gcd (Finset.univ.lcm (fun x : Fin c => u a + v x))
                 (Finset.univ.lcm (fun x : Fin c => u a' + v x)) : ℤ) := by
      have hcast : Int.gcd ((u a : ℤ) + (v b : ℤ)) ((u a' : ℤ) + (v b' : ℤ))
          = Nat.gcd (u a + v b) (u a' + v b') := by
        rw [← Int.natCast_add, ← Int.natCast_add, Int.gcd_natCast_natCast]
      rw [hcast]
      exact Int.natCast_dvd_natCast.mpr hg
    exact dvd_trans hgZ (h a a' hne)

/-- Base case `k = 1`: every `1 × 1` table is vacuously `CRTCompatibleRect`. -/
theorem crt_compatible_base (u0 v0 : ℤ) :
    CRTCompatibleRect (fun _ : Fin 1 => u0) (fun _ : Fin 1 => v0) := by
  intro a a' _ _ hne
  exact (hne (Subsingleton.elim a a')).elim

end Erdos287.Scheme20Nonlinear
