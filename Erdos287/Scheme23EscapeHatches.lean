/-
  Scheme23EscapeHatches.lean
  ---------------------------------------------------------------------------
  Erdos Problem #287 (Project 522 / Scheme 23, Round 6 Direction R6-A)
  Escape hatch analysis for the unconditional ln L_gap >= Omega(m ln m) target
  left open by Scheme22AdditiveConflict:
    1. CrossDivisibleCluster.subcluster (preserving L_gap divisibility and
       height bounds) and trimmed quadratic 2H' - G_X' - G_Y' bounds.
    2. Anti-diagonal oscillation pigeonhole subclusters controlling Escape
       Hatch B (corner blow-up ln h_{0,0} + ln h_{m-1,m-1} - 2H) and closing
       it conditionally whenever ln h_{0,m-1} = O(ln m), plus the unified
       Escape Hatch A+B master lower bound on ln L_gap.
    3. Escape Hatch A tools: stride-d AM-GM telescoping bounds, clique-threshold
       row-pair GCD budget, small-degree L_gap blow-up (explaining Turan T(m,k)),
       path-graph adjacency pigeonhole, monotonicity pinning against k-color
       periodic families, and elementary Popoviciu-Vandermonde log-capacity.
    4. Exact tightening of Scheme22AdditiveConflict.quad_Z_bound from Y_{m-1}
       to the row geometric mean via the triangular-pair identity
       2ab - a(a-1) - b(b-1) = 2a - (a-b)(a-b+1) <= 2a, yielding a direct
       three-line proof of ln det(K) >= 0 for the scaled Cauchy matrix K.
-/

import Erdos287.Scheme22AdditiveConflict

namespace Erdos287.Scheme23EscapeHatches

open scoped BigOperators
open Erdos287.Scheme20Nonlinear
open Erdos287.Scheme20CrossScale
open Erdos287.Scheme21RoughConflict
open Erdos287.Scheme22AdditiveConflict

/-! ## 1. Subclusters and Trimmed Quadratic Bounds (Escape Hatch B Base) -/

/-- Passing to any strictly monotone row and column index embeddings yields a
    valid subcluster of order `m'`. -/
def subcluster {m m' : ℕ} (C : CrossDivisibleCluster m)
    (f g : Fin m' → Fin m) (hf : StrictMono f) (hg : StrictMono g) :
    CrossDivisibleCluster m' where
  X := fun i => C.X (f i)
  Y := fun j => C.Y (g j)
  X_pos := fun i => C.X_pos (f i)
  X_strictMono := C.X_strictMono.comp hf
  Y_strictMono := C.Y_strictMono.comp hg
  sep := fun i j => C.sep (f i) (g j)
  cross_dvd := fun i j => C.cross_dvd (f i) (g j)

/-- Exact gap-entry formula for a subcluster. -/
theorem subcluster_gap {m m' : ℕ} (C : CrossDivisibleCluster m)
    (f g : Fin m' → Fin m) (hf : StrictMono f) (hg : StrictMono g) (i j : Fin m') :
    (subcluster C f g hf hg).gap i j = C.gap (f i) (g j) := rfl

/-- The gap LCM of any subcluster divides the parent cluster's gap LCM. -/
theorem subcluster_L_gap_dvd {m m' : ℕ} (C : CrossDivisibleCluster m)
    (f g : Fin m' → Fin m) (hf : StrictMono f) (hg : StrictMono g) :
    (subcluster C f g hf hg).L_gap ∣ C.L_gap := by
  dsimp [CrossDivisibleCluster.L_gap]
  refine Finset.lcm_dvd fun p _ => ?_
  exact Finset.dvd_lcm (Finset.mem_univ (f p.1, g p.2))

/-- The gap LCM of any subcluster is at most the parent cluster's gap LCM. -/
theorem subcluster_L_gap_le {m m' : ℕ} (C : CrossDivisibleCluster m)
    (f g : Fin m' → Fin m) (hf : StrictMono f) (hg : StrictMono g) :
    (subcluster C f g hf hg).L_gap ≤ C.L_gap :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (lgap_ne_zero C)) (subcluster_L_gap_dvd C f g hf hg)

/-- Logarithmic gap-LCM monotonicity under passing to a subcluster. -/
theorem subcluster_log_L_gap_le {m m' : ℕ} (C : CrossDivisibleCluster m)
    (f g : Fin m' → Fin m) (hf : StrictMono f) (hg : StrictMono g) :
    Real.log ((subcluster C f g hf hg).L_gap : ℝ) ≤ Real.log (C.L_gap : ℝ) := by
  have hpos : (0 : ℝ) < ((subcluster C f g hf hg).L_gap : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (lgap_ne_zero (subcluster C f g hf hg)))
  exact Real.log_le_log hpos (by exact_mod_cast subcluster_L_gap_le C f g hf hg)

/-- Height monotonicity `Z' ≤ Z` under passing to a subcluster. -/
theorem subcluster_Z_le {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (C : CrossDivisibleCluster m)
    (f g : Fin m' → Fin m) (hf : StrictMono f) (hg : StrictMono g) :
    (subcluster C f g hf hg).Y ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ ≤
      C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  dsimp [subcluster]
  exact C.Y_strictMono.monotone (show g ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ ≤
    ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ from Nat.le_sub_one_of_lt (g _).isLt)

/-- Logarithmic height monotonicity `ln Z' ≤ ln Z` under passing to a subcluster. -/
theorem subcluster_log_Z_le {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (C : CrossDivisibleCluster m)
    (f g : Fin m' → Fin m) (hf : StrictMono f) (hg : StrictMono g) :
    Real.log ((subcluster C f g hf hg).Y ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ : ℝ) ≤
      Real.log (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) := by
  let C' := subcluster C f g hf hg
  have hYpos : 0 < C'.Y ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ :=
    lt_trans (C'.X_pos ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩) (C'.sep _ _)
  exact Real.log_le_log (Nat.cast_pos.mpr hYpos)
    (by exact_mod_cast subcluster_Z_le hm hm' C f g hf hg)

/-- Trimmed quadratic `2H' - G_X' - G_Y'` lower bound on the parent `L_gap`. -/
theorem trimmed_quad_Lgap_bound {m m' : ℕ} (hm' : 2 ≤ m')
    (C : CrossDivisibleCluster m)
    (f g : Fin m' → Fin m) (hf : StrictMono f) (hg : StrictMono g) :
    let C' := subcluster C f g hf hg
    4 * ((m' : ℝ) - 1) * gapLogSum C' -
      4 * (m' : ℝ) * (pairGcdXSum C' + pairGcdYSum C') ≤
      (m' : ℝ) ^ 2 * Real.log (C.L_gap : ℝ) := by
  intro C'
  have h1 := quad_Lgap_bound hm' C'
  have h2 := subcluster_log_L_gap_le C f g hf hg
  have hm2_nn : (0 : ℝ) ≤ (m' : ℝ) ^ 2 := sq_nonneg _
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hm2_nn)

/-- Trimmed quadratic `2H' - G_X' - G_Y'` lower bound on the parent height `Z = Y_{m-1}`. -/
theorem trimmed_quad_Z_bound {m m' : ℕ} (hm : 0 < m) (hm' : 2 ≤ m')
    (C : CrossDivisibleCluster m)
    (f g : Fin m' → Fin m) (hf : StrictMono f) (hg : StrictMono g) :
    let C' := subcluster C f g hf hg
    ((m' : ℝ) - 1) * gapLogSum C' -
      (m' : ℝ) * (pairGcdXSum C' + pairGcdYSum C') ≤
      (m' : ℝ) ^ 2 * Real.log (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) := by
  intro C'
  have h1 := quad_Z_bound hm' C'
  have h2 := subcluster_log_Z_le hm (by omega) C f g hf hg
  have hm2_nn : (0 : ℝ) ≤ (m' : ℝ) ^ 2 := sq_nonneg _
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hm2_nn)

/-- Trimmed homogeneous gap corollary: if any subcluster `C'` of order `m' ≥ 2`
    satisfies `2H' - G_X' - G_Y' ≥ 2Δ`, then `ln L_gap ≥ 4(m' - 1)Δ` and
    `ln Y_{m-1} ≥ (m' - 1)Δ` for the parent cluster `C`. -/
theorem trimmed_homogeneous_forces_Lgap_and_Z {m m' : ℕ} (hm : 0 < m) (hm' : 2 ≤ m')
    (C : CrossDivisibleCluster m)
    (f g : Fin m' → Fin m) (hf : StrictMono f) (hg : StrictMono g)
    {Δ : ℝ}
    (hΔ : 2 * Δ ≤
      2 * gapLogSum (subcluster C f g hf hg) / (m' : ℝ) ^ 2 -
        2 * (pairGcdXSum (subcluster C f g hf hg) + pairGcdYSum (subcluster C f g hf hg)) /
          ((m' : ℝ) * ((m' : ℝ) - 1))) :
    4 * ((m' : ℝ) - 1) * Δ ≤ Real.log (C.L_gap : ℝ) ∧
    ((m' : ℝ) - 1) * Δ ≤ Real.log (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) := by
  obtain ⟨hL, hZ⟩ := homogeneous_gap_forces_Lgap_and_Z hm' (subcluster C f g hf hg) hΔ
  exact ⟨le_trans hL (subcluster_log_L_gap_le C f g hf hg),
         le_trans hZ (subcluster_log_Z_le hm (by omega) C f g hf hg)⟩

/-! ## 2. Anti-Diagonal Oscillation Pigeonhole & Corner-Trimming Bounds -/

/-- Contiguous `δ × δ` window subcluster starting at row `r0` and column `c0`. -/
def windowCluster {m : ℕ} (C : CrossDivisibleCluster m) (r0 c0 δ : ℕ)
    (hr : r0 + δ ≤ m) (hc : c0 + δ ≤ m) : CrossDivisibleCluster δ :=
  subcluster C
    (fun i => ⟨r0 + i.val, by omega⟩)
    (fun j => ⟨c0 + j.val, by omega⟩)
    (fun _ _ hab => Nat.add_lt_add_left hab r0)
    (fun _ _ hab => Nat.add_lt_add_left hab c0)

/-- Upper corner bound inside a contiguous `δ × δ` window cluster. -/
theorem windowCluster_gap_le_max {m r0 c0 δ : ℕ} (hδ : 0 < δ)
    (C : CrossDivisibleCluster m) (hr : r0 + δ ≤ m) (hc : c0 + δ ≤ m) (i j : Fin δ) :
    (windowCluster C r0 c0 δ hr hc).gap i j ≤
      C.gap ⟨r0, by omega⟩ ⟨c0 + δ - 1, by omega⟩ := by
  have h := gap_le_max_gap hδ (windowCluster C r0 c0 δ hr hc) i j
  dsimp [windowCluster, subcluster, CrossDivisibleCluster.gap] at h ⊢
  have heq_c : (⟨c0 + (δ - 1), by omega⟩ : Fin m) = ⟨c0 + δ - 1, by omega⟩ :=
    Fin.ext (show c0 + (δ - 1) = c0 + δ - 1 by omega)
  rwa [heq_c] at h

/-- Lower corner bound inside a contiguous `δ × δ` window cluster. -/
theorem windowCluster_gap_ge_min {m r0 c0 δ : ℕ} (hδ : 0 < δ)
    (C : CrossDivisibleCluster m) (hr : r0 + δ ≤ m) (hc : c0 + δ ≤ m) (i j : Fin δ) :
    C.gap ⟨r0 + δ - 1, by omega⟩ ⟨c0, by omega⟩ ≤
      (windowCluster C r0 c0 δ hr hc).gap i j := by
  have h := gap_ge_min_gap hδ (windowCluster C r0 c0 δ hr hc) i j
  dsimp [windowCluster, subcluster, CrossDivisibleCluster.gap] at h ⊢
  have heq_r : (⟨r0 + (δ - 1), by omega⟩ : Fin m) = ⟨r0 + δ - 1, by omega⟩ :=
    Fin.ext (show r0 + (δ - 1) = r0 + δ - 1 by omega)
  rwa [heq_r] at h

/-- Inside any `δ × δ` window cluster, the Escape Hatch B corner excess
    `ln h'_{0,0} + ln h'_{δ-1,δ-1} - 2H'` is bounded by twice the window log-oscillation
    `2 (ln max - ln min)`. -/
theorem windowCluster_hatch_B_le_two_osc {m r0 c0 δ : ℕ} (hδ : 0 < δ)
    (C : CrossDivisibleCluster m) (hr : r0 + δ ≤ m) (hc : c0 + δ ≤ m) :
    let W := windowCluster C r0 c0 δ hr hc
    let hmax := C.gap ⟨r0, by omega⟩ ⟨c0 + δ - 1, by omega⟩
    let hmin := C.gap ⟨r0 + δ - 1, by omega⟩ ⟨c0, by omega⟩
    Real.log (W.gap ⟨0, hδ⟩ ⟨0, hδ⟩ : ℝ) +
      Real.log (W.gap ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ : ℝ) -
      2 * (gapLogSum W / (δ : ℝ) ^ 2) ≤
      2 * (Real.log (hmax : ℝ) - Real.log (hmin : ℝ)) := by
  intro W hmax hmin
  have h00_le : Real.log (W.gap ⟨0, hδ⟩ ⟨0, hδ⟩ : ℝ) ≤ Real.log (hmax : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (W.gap_pos _ _))
      (by exact_mod_cast windowCluster_gap_le_max hδ C hr hc _ _)
  have hmm_le : Real.log (W.gap ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩
      ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ : ℝ) ≤ Real.log (hmax : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (W.gap_pos _ _))
      (by exact_mod_cast windowCluster_gap_le_max hδ C hr hc _ _)
  have hsum_ge : (δ : ℝ) ^ 2 * Real.log (hmin : ℝ) ≤ gapLogSum W := by
    unfold gapLogSum
    have hpt : ∀ i j : Fin δ, Real.log (hmin : ℝ) ≤ Real.log (W.gap i j : ℝ) := fun i j =>
      Real.log_le_log (Nat.cast_pos.mpr (C.gap_pos _ _))
        (by exact_mod_cast windowCluster_gap_ge_min hδ C hr hc i j)
    calc
      (δ : ℝ) ^ 2 * Real.log (hmin : ℝ)
          = ∑ _i : Fin δ, ∑ _j : Fin δ, Real.log (hmin : ℝ) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ ≤ ∑ i : Fin δ, ∑ j : Fin δ, Real.log (W.gap i j : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  have hδ2_pos : (0 : ℝ) < (δ : ℝ) ^ 2 := by
    have : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
    exact pow_pos this 2
  have hH_ge : Real.log (hmin : ℝ) ≤ gapLogSum W / (δ : ℝ) ^ 2 :=
    (le_div_iff₀ hδ2_pos).mpr (by linarith)
  linarith

/-- Anti-diagonal oscillation sum telescoping: for `K` disjoint `δ × δ` windows
    along the main anti-diagonal (`K * δ ≤ m`, `K ≥ 1`, `δ ≥ 1`), the sum of their
    log-oscillations is at most `ln h_{0,m-1} - ln h_{m-1,0}`. -/
theorem antidiag_osc_sum_le {m K δ : ℕ} (hK : 1 ≤ K) (hδ : 1 ≤ δ) (hKδ : K * δ ≤ m)
    (C : CrossDivisibleCluster m) :
    (∑ t : Fin K,
      (Real.log (C.gap ⟨t.val * δ, by
          have h1 : t.val * δ < (t.val + 1) * δ := by nlinarith
          have h2 : (t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt t.isLt)
          omega⟩
        ⟨(K - t.val) * δ - 1, by
          have h1 : (K - t.val) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.sub_le K t.val)
          have h2 : 1 ≤ (K - t.val) * δ := Nat.mul_pos (by omega) (by omega)
          omega⟩ : ℝ) -
      Real.log (C.gap ⟨(t.val + 1) * δ - 1, by
          have h1 : (t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt t.isLt)
          have h2 : 1 ≤ (t.val + 1) * δ := Nat.mul_pos (by omega) (by omega)
          omega⟩
        ⟨(K - 1 - t.val) * δ, by
          have h1 : (K - 1 - t.val) * δ < (K - 1 - t.val + 1) * δ := by nlinarith
          have h2 : (K - 1 - t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (by omega)
          omega⟩ : ℝ))) ≤
    Real.log (C.gap ⟨0, lt_of_lt_of_le (Nat.mul_pos hK hδ) hKδ⟩
      ⟨m - 1, Nat.sub_lt (lt_of_lt_of_le (Nat.mul_pos hK hδ) hKδ) Nat.one_pos⟩ : ℝ) -
    Real.log (C.gap ⟨m - 1, Nat.sub_lt (lt_of_lt_of_le (Nat.mul_pos hK hδ) hKδ) Nat.one_pos⟩
      ⟨0, lt_of_lt_of_le (Nat.mul_pos hK hδ) hKδ⟩ : ℝ) := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos hK hδ) hKδ
  let Mf : Fin K → ℝ := fun t =>
    Real.log (C.gap ⟨t.val * δ, by
      have h1 : t.val * δ < (t.val + 1) * δ := by nlinarith
      have h2 : (t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt t.isLt)
      omega⟩
    ⟨(K - t.val) * δ - 1, by
      have h1 : (K - t.val) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.sub_le K t.val)
      have h2 : 1 ≤ (K - t.val) * δ := Nat.mul_pos (by omega) (by omega)
      omega⟩ : ℝ)
  let mf : Fin K → ℝ := fun t =>
    Real.log (C.gap ⟨(t.val + 1) * δ - 1, by
      have h1 : (t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt t.isLt)
      have h2 : 1 ≤ (t.val + 1) * δ := Nat.mul_pos (by omega) (by omega)
      omega⟩
    ⟨(K - 1 - t.val) * δ, by
      have h1 : (K - 1 - t.val) * δ < (K - 1 - t.val + 1) * δ := by nlinarith
      have h2 : (K - 1 - t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (by omega)
      omega⟩ : ℝ)
  change (∑ t : Fin K, (Mf t - mf t)) ≤
    Real.log (C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) -
    Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ)
  have hstep : ∀ s : ℕ, (hs : s + 1 < K) → Mf ⟨s + 1, hs⟩ ≤ mf ⟨s, by omega⟩ := by
    intro s hs
    have hr1 : (s + 1) * δ < m := by nlinarith
    have hr0 : (s + 1) * δ - 1 < m := by omega
    have hc1 : (K - (s + 1)) * δ - 1 < m := by
      have : (K - (s + 1)) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.sub_le K _)
      have : 1 ≤ (K - (s + 1)) * δ := Nat.mul_pos (by omega) (by omega)
      omega
    have hc0 : (K - 1 - s) * δ < m := by
      have : (K - 1 - s + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (by omega)
      nlinarith
    have hrow : (s + 1) * δ - 1 ≤ (s + 1) * δ := Nat.sub_le _ _
    have hcol_eq : (K - (s + 1)) * δ - 1 < (K - 1 - s) * δ := by
      have hsub : K - (s + 1) = K - 1 - s := by omega
      rw [hsub]
      have hpos : 0 < (K - 1 - s) * δ := Nat.mul_pos (by omega) (by omega)
      omega
    have hgap1 : C.gap ⟨(s + 1) * δ, hr1⟩ ⟨(K - (s + 1)) * δ - 1, hc1⟩ ≤
        C.gap ⟨(s + 1) * δ - 1, hr0⟩ ⟨(K - 1 - s) * δ, hc0⟩ := by
      dsimp [CrossDivisibleCluster.gap]
      have hXle : C.X ⟨(s + 1) * δ - 1, hr0⟩ ≤ C.X ⟨(s + 1) * δ, hr1⟩ :=
        C.X_strictMono.monotone hrow
      have hYle : C.Y ⟨(K - (s + 1)) * δ - 1, hc1⟩ ≤ C.Y ⟨(K - 1 - s) * δ, hc0⟩ :=
        C.Y_strictMono.monotone (le_of_lt hcol_eq)
      omega
    exact Real.log_le_log (Nat.cast_pos.mpr (C.gap_pos _ _)) (by exact_mod_cast hgap1)
  have htel : ∀ n : ℕ, (hn : 1 ≤ n) → (hnK : n ≤ K) →
      (∑ t : Fin n, (Mf ⟨t.val, lt_of_lt_of_le t.isLt hnK⟩ -
                     mf ⟨t.val, lt_of_lt_of_le t.isLt hnK⟩)) ≤
      Mf ⟨0, lt_of_lt_of_le hn hnK⟩ - mf ⟨n - 1, by omega⟩ := by
    intro n hn hnK
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k' =>
        rw [Fin.sum_univ_castSucc]
        have hrec := ih (by omega) (by omega)
        have hst := hstep k' (by omega)
        have hsum_cast :
            (∑ t : Fin (k' + 1),
              (Mf ⟨t.castSucc.val, lt_of_lt_of_le t.castSucc.isLt hnK⟩ -
               mf ⟨t.castSucc.val, lt_of_lt_of_le t.castSucc.isLt hnK⟩)) =
            (∑ t : Fin (k' + 1),
              (Mf ⟨t.val, lt_of_lt_of_le t.isLt (by omega)⟩ -
               mf ⟨t.val, lt_of_lt_of_le t.isLt (by omega)⟩)) :=
          Finset.sum_congr rfl fun _ _ => rfl
        rw [hsum_cast]
        have hlast_eq : (Fin.last (k' + 1)).val = k' + 1 := rfl
        simp only [hlast_eq, Nat.add_sub_cancel] at hrec ⊢
        linarith
  have hmain := htel K hK (le_refl K)
  have hM0_le : Mf ⟨0, hK⟩ ≤ Real.log (C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (C.gap_pos _ _))
      (by exact_mod_cast gap_le_max_gap hm C _ _)
  have hmK_ge : Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ) ≤
      mf ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ :=
    Real.log_le_log (Nat.cast_pos.mpr (C.gap_pos _ _))
      (by exact_mod_cast gap_ge_min_gap hm C _ _)
  linarith

/-- Anti-diagonal pigeonhole theorem: for any `K ≥ 1, δ ≥ 1` with `K * δ ≤ m`, there
    exists a `δ × δ` anti-diagonal subcluster `C_t` whose log-oscillation is at most
    `(ln h_{0,m-1} - ln h_{m-1,0}) / K`. -/
theorem antidiag_subcluster_exists_osc_le {m K δ : ℕ} (hK : 1 ≤ K) (hδ : 1 ≤ δ)
    (hKδ : K * δ ≤ m) (C : CrossDivisibleCluster m) :
    have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos hK hδ) hKδ
    ∃ t : Fin K,
      Real.log (C.gap ⟨t.val * δ, by
          have h1 : t.val * δ < (t.val + 1) * δ := by nlinarith
          have h2 : (t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt t.isLt)
          omega⟩
        ⟨(K - t.val) * δ - 1, by
          have h1 : (K - t.val) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.sub_le K t.val)
          have h2 : 1 ≤ (K - t.val) * δ := Nat.mul_pos (by omega) (by omega)
          omega⟩ : ℝ) -
      Real.log (C.gap ⟨(t.val + 1) * δ - 1, by
          have h1 : (t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt t.isLt)
          have h2 : 1 ≤ (t.val + 1) * δ := Nat.mul_pos (by omega) (by omega)
          omega⟩
        ⟨(K - 1 - t.val) * δ, by
          have h1 : (K - 1 - t.val) * δ < (K - 1 - t.val + 1) * δ := by nlinarith
          have h2 : (K - 1 - t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (by omega)
          omega⟩ : ℝ) ≤
      (Real.log (C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) -
        Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ)) / (K : ℝ) := by
  intro hm
  let osc : Fin K → ℝ := fun t =>
    Real.log (C.gap ⟨t.val * δ, by
        have h1 : t.val * δ < (t.val + 1) * δ := by nlinarith
        have h2 : (t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt t.isLt)
        omega⟩
      ⟨(K - t.val) * δ - 1, by
        have h1 : (K - t.val) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.sub_le K t.val)
        have h2 : 1 ≤ (K - t.val) * δ := Nat.mul_pos (by omega) (by omega)
        omega⟩ : ℝ) -
    Real.log (C.gap ⟨(t.val + 1) * δ - 1, by
        have h1 : (t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt t.isLt)
        have h2 : 1 ≤ (t.val + 1) * δ := Nat.mul_pos (by omega) (by omega)
        omega⟩
      ⟨(K - 1 - t.val) * δ, by
        have h1 : (K - 1 - t.val) * δ < (K - 1 - t.val + 1) * δ := by nlinarith
        have h2 : (K - 1 - t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (by omega)
        omega⟩ : ℝ)
  have hsum := antidiag_osc_sum_le hK hδ hKδ C
  by_contra hall
  push Not at hall
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hstrict :
      (Real.log (C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) -
        Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ)) <
      ∑ t : Fin K, osc t := by
    have hconst :
        ∑ _t : Fin K,
          ((Real.log (C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) -
            Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ)) / (K : ℝ)) =
        Real.log (C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) -
          Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ) := by
      simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ (ne_of_gt hK_pos)]
    rw [← hconst]
    exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun t _ => hall t)
  linarith

/-- Anti-diagonal Escape Hatch B bound: for any `K ≥ 1, δ ≥ 1` with `K * δ ≤ m`,
    there exists a `δ × δ` subcluster `W` whose corner excess satisfies
    `ln h'_{0,0} + ln h'_{δ-1,δ-1} - 2H' ≤ 2 (ln h_{0,m-1} - ln h_{m-1,0}) / K`. -/
theorem antidiag_subcluster_hatch_B_le {m K δ : ℕ} (hK : 1 ≤ K) (hδ : 1 ≤ δ)
    (hKδ : K * δ ≤ m) (C : CrossDivisibleCluster m) :
    have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos hK hδ) hKδ
    ∃ (r0 c0 : ℕ) (hr : r0 + δ ≤ m) (hc : c0 + δ ≤ m),
      let W := windowCluster C r0 c0 δ hr hc
      Real.log (W.gap ⟨0, hδ⟩ ⟨0, hδ⟩ : ℝ) +
        Real.log (W.gap ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩
          ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ : ℝ) -
        2 * (gapLogSum W / (δ : ℝ) ^ 2) ≤
      2 * (Real.log (C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) -
        Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ)) / (K : ℝ) := by
  intro hm
  obtain ⟨t, ht⟩ := antidiag_subcluster_exists_osc_le hK hδ hKδ C
  refine ⟨t.val * δ, (K - 1 - t.val) * δ, ?_, ?_, ?_⟩
  · have : (t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt t.isLt)
    have : t.val * δ + δ = (t.val + 1) * δ := by ring
    omega
  · have : (K - 1 - t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (by omega)
    have : (K - 1 - t.val) * δ + δ = (K - 1 - t.val + 1) * δ := by ring
    omega
  · have hhr : t.val * δ + δ ≤ m := by
      have : (t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt t.isLt)
      have : t.val * δ + δ = (t.val + 1) * δ := by ring
      omega
    have hhc : (K - 1 - t.val) * δ + δ ≤ m := by
      have : (K - 1 - t.val + 1) * δ ≤ K * δ := Nat.mul_le_mul_right δ (by omega)
      have : (K - 1 - t.val) * δ + δ = (K - 1 - t.val + 1) * δ := by ring
      omega
    have hB := windowCluster_hatch_B_le_two_osc hδ C hhr hhc
    have hr_eq : t.val * δ + δ - 1 = (t.val + 1) * δ - 1 := by
      have : t.val * δ + δ = (t.val + 1) * δ := by ring
      rw [this]
    have hc_eq : (K - 1 - t.val) * δ + δ - 1 = (K - t.val) * δ - 1 := by
      have : (K - 1 - t.val) * δ + δ = (K - t.val) * δ := by
        have hsub : K - 1 - t.val + 1 = K - t.val := by omega
        calc
          (K - 1 - t.val) * δ + δ = (K - 1 - t.val + 1) * δ := by ring
          _ = (K - t.val) * δ := by rw [hsub]
      rw [this]
    have hosc_eq :
        Real.log (C.gap ⟨t.val * δ, by omega⟩ ⟨(K - 1 - t.val) * δ + δ - 1, by omega⟩ : ℝ) -
        Real.log (C.gap ⟨t.val * δ + δ - 1, by omega⟩ ⟨(K - 1 - t.val) * δ, by omega⟩ : ℝ) =
        Real.log (C.gap ⟨t.val * δ, by omega⟩ ⟨(K - t.val) * δ - 1, by omega⟩ : ℝ) -
        Real.log (C.gap ⟨(t.val + 1) * δ - 1, by omega⟩ ⟨(K - 1 - t.val) * δ, by omega⟩ : ℝ) := by
      have hc_idx : (⟨(K - 1 - t.val) * δ + δ - 1, by omega⟩ : Fin m) =
          ⟨(K - t.val) * δ - 1, by omega⟩ := Fin.ext hc_eq
      have hr_idx : (⟨t.val * δ + δ - 1, by omega⟩ : Fin m) =
          ⟨(t.val + 1) * δ - 1, by omega⟩ := Fin.ext hr_eq
      rw [hc_idx, hr_idx]
    dsimp only at hB ⊢
    rw [hosc_eq] at hB
    have hmul : 2 * (Real.log (C.gap ⟨t.val * δ, by omega⟩ ⟨(K - t.val) * δ - 1, by omega⟩ : ℝ) -
        Real.log (C.gap ⟨(t.val + 1) * δ - 1, by omega⟩ ⟨(K - 1 - t.val) * δ, by omega⟩ : ℝ)) ≤
        2 * (Real.log (C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) -
          Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ)) / (K : ℝ) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ht (by norm_num)
    exact le_trans hB hmul

/-- Conditional closure of Escape Hatch B: whenever `ln h_{0,m-1} ≤ K * B / 2`
    with `K * δ ≤ m`, there exists a `δ × δ` subcluster with corner excess `≤ B`.
    In particular, for `h_{0,m-1} ≤ m^c`, taking `K = ⌈2c⌉` yields `δ = ⌊m/K⌋ = Θ(m)`
    and corner excess `≤ ln m`. -/
theorem hatch_B_closed_of_log_hmax {m K δ : ℕ} (hK : 1 ≤ K) (hδ : 1 ≤ δ)
    (hKδ : K * δ ≤ m) (C : CrossDivisibleCluster m) {B : ℝ}
    (hhmax : Real.log (C.gap ⟨0, lt_of_lt_of_le (Nat.mul_pos hK hδ) hKδ⟩
      ⟨m - 1, Nat.sub_lt (lt_of_lt_of_le (Nat.mul_pos hK hδ) hKδ) Nat.one_pos⟩ : ℝ) ≤
      (K : ℝ) * B / 2) :
    ∃ (r0 c0 : ℕ) (hr : r0 + δ ≤ m) (hc : c0 + δ ≤ m),
      let W := windowCluster C r0 c0 δ hr hc
      Real.log (W.gap ⟨0, hδ⟩ ⟨0, hδ⟩ : ℝ) +
        Real.log (W.gap ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩
          ⟨δ - 1, Nat.sub_lt hδ Nat.one_pos⟩ : ℝ) -
        2 * (gapLogSum W / (δ : ℝ) ^ 2) ≤ B := by
  obtain ⟨r0, c0, hr, hc, hW⟩ := antidiag_subcluster_hatch_B_le hK hδ hKδ C
  refine ⟨r0, c0, hr, hc, ?_⟩
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos hK hδ) hKδ
  have hmin_nn : 0 ≤ Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast C.gap_pos _ _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdiv : 2 * (Real.log (C.gap ⟨0, hm⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) -
      Real.log (C.gap ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ⟨0, hm⟩ : ℝ)) / (K : ℝ) ≤ B := by
    rw [div_le_iff₀ hK_pos]
    linarith
  exact le_trans hW hdiv

/-- Unified Escape Hatch A+B master lower bound on `ln L_gap` via anti-diagonal
    trimming and AM-GM adjacent GCD telescoping: if a `δ × δ` subcluster satisfies
    corner excess `≤ B` and Escape Hatch A deficits `G_X' - row_g' ≤ A_X`,
    `G_Y' - col_g' ≤ A_Y`, then `ln L_gap ≥ 2(δ - 1)(2 ln(δ - 1) - B - A_X - A_Y)`. -/
theorem hatch_AB_master_Lgap_bound {m δ : ℕ} (hδ : 2 ≤ δ)
    (C : CrossDivisibleCluster m)
    (f g : Fin δ → Fin m) (hf : StrictMono f) (hg : StrictMono g)
    {B A_X A_Y : ℝ}
    (hB : Real.log ((subcluster C f g hf hg).gap ⟨0, by omega⟩ ⟨0, by omega⟩ : ℝ) +
          Real.log ((subcluster C f g hf hg).gap ⟨δ - 1, by omega⟩ ⟨δ - 1, by omega⟩ : ℝ) -
          2 * (gapLogSum (subcluster C f g hf hg) / (δ : ℝ) ^ 2) ≤ B)
    (hAX : 2 * pairGcdXSum (subcluster C f g hf hg) / ((δ : ℝ) * ((δ : ℝ) - 1)) -
           (∑ t : Fin (δ - 1),
             Real.log (Nat.gcd ((subcluster C f g hf hg).X ⟨t.val, by omega⟩)
               ((subcluster C f g hf hg).X ⟨t.val + 1, by omega⟩) : ℝ)) / ((δ : ℝ) - 1) ≤ A_X)
    (hAY : 2 * pairGcdYSum (subcluster C f g hf hg) / ((δ : ℝ) * ((δ : ℝ) - 1)) -
           (∑ t : Fin (δ - 1),
             Real.log (Nat.gcd ((subcluster C f g hf hg).Y ⟨t.val, by omega⟩)
               ((subcluster C f g hf hg).Y ⟨t.val + 1, by omega⟩) : ℝ)) / ((δ : ℝ) - 1) ≤ A_Y) :
    2 * ((δ : ℝ) - 1) * (2 * Real.log ((δ - 1 : ℕ) : ℝ) - B - A_X - A_Y) ≤
      Real.log (C.L_gap : ℝ) := by
  let W := subcluster C f g hf hg
  have hδ1_pos : (0 : ℝ) < ((δ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ1_eq : ((δ - 1 : ℕ) : ℝ) = (δ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ δ), Nat.cast_one]
  have hrow := amgm_adj_gcd_X_log_lt hδ W
  have hcol := amgm_adj_gcd_Y_log_lt hδ W
  have hrow_avg :
      (∑ t : Fin (δ - 1),
        Real.log (Nat.gcd (W.X ⟨t.val, by omega⟩) (W.X ⟨t.val + 1, by omega⟩) : ℝ)) /
          ((δ : ℝ) - 1) ≤
      Real.log (W.gap ⟨0, by omega⟩ ⟨0, by omega⟩ : ℝ) - Real.log ((δ - 1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < (δ : ℝ) - 1 := by linarith
    rw [hδ1_eq] at hrow
    exact le_of_lt ((div_lt_iff₀ hpos).mpr (by rw [hδ1_eq]; linarith))
  have hcol_avg :
      (∑ t : Fin (δ - 1),
        Real.log (Nat.gcd (W.Y ⟨t.val, by omega⟩) (W.Y ⟨t.val + 1, by omega⟩) : ℝ)) /
          ((δ : ℝ) - 1) ≤
      Real.log (W.gap ⟨δ - 1, by omega⟩ ⟨δ - 1, by omega⟩ : ℝ) - Real.log ((δ - 1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < (δ : ℝ) - 1 := by linarith
    rw [hδ1_eq] at hcol
    exact le_of_lt ((div_lt_iff₀ hpos).mpr (by rw [hδ1_eq]; linarith))
  have hΔ : 2 * ((2 * Real.log ((δ - 1 : ℕ) : ℝ) - B - A_X - A_Y) / 2) ≤
      2 * gapLogSum W / (δ : ℝ) ^ 2 -
        2 * (pairGcdXSum W + pairGcdYSum W) / ((δ : ℝ) * ((δ : ℝ) - 1)) := by
    have hsplit : 2 * (pairGcdXSum W + pairGcdYSum W) / ((δ : ℝ) * ((δ : ℝ) - 1)) =
        2 * pairGcdXSum W / ((δ : ℝ) * ((δ : ℝ) - 1)) +
        2 * pairGcdYSum W / ((δ : ℝ) * ((δ : ℝ) - 1)) := by
      ring
    rw [hsplit]
    have hW_X : 2 * pairGcdXSum W / ((δ : ℝ) * ((δ : ℝ) - 1)) -
        (∑ t : Fin (δ - 1),
          Real.log (Nat.gcd (W.X ⟨t.val, by omega⟩) (W.X ⟨t.val + 1, by omega⟩) : ℝ)) /
          ((δ : ℝ) - 1) ≤ A_X := hAX
    have hW_Y : 2 * pairGcdYSum W / ((δ : ℝ) * ((δ : ℝ) - 1)) -
        (∑ t : Fin (δ - 1),
          Real.log (Nat.gcd (W.Y ⟨t.val, by omega⟩) (W.Y ⟨t.val + 1, by omega⟩) : ℝ)) /
          ((δ : ℝ) - 1) ≤ A_Y := hAY
    have hW_B : Real.log (W.gap ⟨0, by omega⟩ ⟨0, by omega⟩ : ℝ) +
        Real.log (W.gap ⟨δ - 1, by omega⟩ ⟨δ - 1, by omega⟩ : ℝ) -
        2 * gapLogSum W / (δ : ℝ) ^ 2 ≤ B := by
      have : 2 * (gapLogSum W / (δ : ℝ) ^ 2) = 2 * gapLogSum W / (δ : ℝ) ^ 2 := by ring
      linarith
    linarith
  have hL := (trimmed_homogeneous_forces_Lgap_and_Z
    (lt_of_lt_of_le (by omega : 0 < δ) (by
      have := (f ⟨δ - 1, by omega⟩).isLt
      have hfm : ∀ k : ℕ, (hk : k < δ) → k ≤ (f ⟨k, hk⟩).val := by
        intro k hk
        induction k with
        | zero => exact Nat.zero_le _
        | succ k' ih =>
          have hlt := hf (show (⟨k', by omega⟩ : Fin δ) < ⟨k' + 1, hk⟩ from Nat.lt_succ_self k')
          have := ih (by omega)
          omega
      have := hfm (δ - 1) (by omega)
      omega)) hδ C f g hf hg hΔ).1
  linarith

/-! ## 3. Escape Hatch A: Stride-`d` AM-GM, Clique Budget, Pinning & Popoviciu -/

/-- Exact sum of stride-`d` differences of a monotone sequence:
    `∑_{t < m - d} (f (t + d) - f t) ≤ d * (f (m - 1) - f 0)`. -/
theorem sum_stride_diff_le {m d : ℕ} (hd : 1 ≤ d) (hdm : d < m)
    (f : Fin m → ℕ) (hf : Monotone f) :
    (∑ t : Fin (m - d), (f ⟨t.val + d, by omega⟩ - f ⟨t.val, by omega⟩)) ≤
      d * (f ⟨m - 1, by omega⟩ - f ⟨0, by omega⟩) := by
  have hteles : ∀ t : Fin (m - d),
      f ⟨t.val + d, by omega⟩ - f ⟨t.val, by omega⟩ =
        ∑ j : Fin d, (f ⟨t.val + j.val + 1, by omega⟩ - f ⟨t.val + j.val, by omega⟩) := by
    intro t
    let idx : Fin (d + 1) → ℕ := fun r => f ⟨t.val + r.val, by omega⟩
    have hidx : Monotone idx := fun a b hab => hf (Nat.add_le_add_left hab t.val)
    have h := sum_adj_diff_telescope idx hidx
    have h0 : idx 0 = f ⟨t.val, by omega⟩ :=
      congrArg f (Fin.ext (Nat.add_zero t.val))
    have hl : idx (Fin.last d) = f ⟨t.val + d, by omega⟩ := rfl
    rw [h0, hl] at h
    simpa [idx, Nat.add_assoc] using h.symm
  calc
    ∑ t : Fin (m - d), (f ⟨t.val + d, by omega⟩ - f ⟨t.val, by omega⟩)
        = ∑ t : Fin (m - d), ∑ j : Fin d,
            (f ⟨t.val + j.val + 1, by omega⟩ - f ⟨t.val + j.val, by omega⟩) :=
          Finset.sum_congr rfl fun t _ => hteles t
    _ = ∑ j : Fin d, ∑ t : Fin (m - d),
            (f ⟨t.val + j.val + 1, by omega⟩ - f ⟨t.val + j.val, by omega⟩) :=
          Finset.sum_comm
    _ ≤ ∑ _j : Fin d, (f ⟨m - 1, by omega⟩ - f ⟨0, by omega⟩) := by
          refine Finset.sum_le_sum fun j _ => ?_
          let idx : Fin (m - d + 1) → ℕ := fun r => f ⟨r.val + j.val, by omega⟩
          have hidx : Monotone idx := fun a b hab => hf (Nat.add_le_add_right hab j.val)
          have h := sum_adj_diff_telescope idx hidx
          have hsum_eq : ∑ t : Fin (m - d),
              (f ⟨t.val + j.val + 1, by omega⟩ - f ⟨t.val + j.val, by omega⟩) =
              ∑ t : Fin (m - d), (idx t.succ - idx t.castSucc) :=
            Finset.sum_congr rfl fun t _ => by
              have hsucc : t.val + 1 + j.val = t.val + j.val + 1 := by omega
              simp [idx, hsucc]
          rw [hsum_eq, h]
          have h1 : f ⟨0, by omega⟩ ≤ idx 0 := hf (Nat.zero_le _)
          have h2 : idx (Fin.last (m - d)) ≤ f ⟨m - 1, by omega⟩ :=
            hf (show (m - d) + j.val ≤ m - 1 by omega)
          omega
    _ = d * (f ⟨m - 1, by omega⟩ - f ⟨0, by omega⟩) := by
          simp [Finset.sum_const, Fintype.card_fin]

/-- Stride-`d` AM-GM row GCD product bound:
    `(m - d)^(m - d) * ∏_{t < m - d} gcd(X_t, X_{t+d}) ≤ (d * (X_{m-1} - X_0))^(m - d)`. -/
theorem amgm_stride_gcd_X_le {m d : ℕ} (hd : 1 ≤ d) (hdm : d < m)
    (C : CrossDivisibleCluster m) :
    (m - d) ^ (m - d) *
      ∏ t : Fin (m - d), Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + d, by omega⟩) ≤
      (d * (C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩)) ^ (m - d) := by
  let g : Fin (m - d) → ℕ :=
    fun t => Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + d, by omega⟩)
  have hle : ∀ t : Fin (m - d),
      g t ≤ C.X ⟨t.val + d, by omega⟩ - C.X ⟨t.val, by omega⟩ := fun t => by
    have hlt : (⟨t.val, by omega⟩ : Fin m) < ⟨t.val + d, by omega⟩ := by
      show t.val < t.val + d; omega
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt (C.X_strictMono hlt))
      (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hsum : ∑ t : Fin (m - d), g t ≤ d * (C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩) :=
    le_trans (Finset.sum_le_sum fun t _ => hle t)
      (sum_stride_diff_le hd hdm C.X C.X_strictMono.monotone)
  calc
    (m - d) ^ (m - d) * ∏ t : Fin (m - d), g t
        ≤ (∑ t : Fin (m - d), g t) ^ (m - d) := fin_amgm_pow (by omega) g
    _ ≤ (d * (C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩)) ^ (m - d) :=
          Nat.pow_le_pow_left hsum (m - d)

/-- Logarithmic stride-`d` row GCD AM-GM bound against `h_{0,0}`:
    `∑_{t<m-d} ln gcd(X_t, X_{t+d}) < (m - d) * (ln h_{0,0} - ln((m - d)/d))`. -/
theorem amgm_stride_gcd_X_log_lt {m d : ℕ} (hd : 1 ≤ d) (hdm : d < m)
    (C : CrossDivisibleCluster m) :
    (∑ t : Fin (m - d),
      Real.log (Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + d, by omega⟩) : ℝ)) <
      ((m - d : ℕ) : ℝ) *
        (Real.log (C.gap ⟨0, by omega⟩ ⟨0, by omega⟩ : ℝ) -
          Real.log (((m - d : ℕ) : ℝ) / (d : ℝ))) := by
  let g : Fin (m - d) → ℕ :=
    fun t => Nat.gcd (C.X ⟨t.val, by omega⟩) (C.X ⟨t.val + d, by omega⟩)
  have hnat : (m - d) ^ (m - d) * ∏ t : Fin (m - d), g t <
      (d * C.gap ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (m - d) :=
    lt_of_le_of_lt (amgm_stride_gcd_X_le hd hdm C)
      (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left (Xspan_lt_gap00 (by omega) C) (by omega))
        (by omega))
  have hprod_pos : 0 < ∏ t : Fin (m - d), g t :=
    Finset.prod_pos fun t _ => Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.X_pos _)))
  have hpow_pos : 0 < (m - d) ^ (m - d) := pow_pos (by omega) _
  have hlog_lt := Real.log_lt_log (by exact_mod_cast Nat.mul_pos hpow_pos hprod_pos)
    (show (((m - d) ^ (m - d) * ∏ t : Fin (m - d), g t : ℕ) : ℝ) <
      (((d * C.gap ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (m - d) : ℕ) : ℝ) by exact_mod_cast hnat)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmd_pos : (0 : ℝ) < ((m - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap_pos : (0 : ℝ) < (C.gap ⟨0, by omega⟩ ⟨0, by omega⟩ : ℝ) :=
    Nat.cast_pos.mpr (C.gap_pos _ _)
  have hlhs : Real.log (((m - d) ^ (m - d) * ∏ t : Fin (m - d), g t : ℕ) : ℝ) =
      ((m - d : ℕ) : ℝ) * Real.log ((m - d : ℕ) : ℝ) + ∑ t : Fin (m - d), Real.log (g t : ℝ) := by
    push_cast
    rw [Real.log_mul (by exact_mod_cast ne_of_gt hpow_pos) (by exact_mod_cast ne_of_gt hprod_pos),
        Real.log_pow, Real.log_prod]
    intro t _
    exact_mod_cast ne_of_gt (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.X_pos _))))
  have hrhs : Real.log (((d * C.gap ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (m - d) : ℕ) : ℝ) =
      ((m - d : ℕ) : ℝ) * (Real.log (d : ℝ) + Real.log (C.gap ⟨0, by omega⟩ ⟨0, by omega⟩ : ℝ)) := by
    push_cast
    rw [Real.log_pow, Real.log_mul (ne_of_gt hd_pos) (ne_of_gt hgap_pos)]
  rw [hrhs] at hlog_lt
  rw [Real.log_div (ne_of_gt hmd_pos) (ne_of_gt hd_pos)]
  linarith

/-- Logarithmic stride-`d` column GCD AM-GM bound against `h_{m-1,m-1}`:
    `∑_{t<m-d} ln gcd(Y_t, Y_{t+d}) < (m - d) * (ln h_{m-1,m-1} - ln((m - d)/d))`. -/
theorem amgm_stride_gcd_Y_log_lt {m d : ℕ} (hd : 1 ≤ d) (hdm : d < m)
    (C : CrossDivisibleCluster m) :
    (∑ t : Fin (m - d),
      Real.log (Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + d, by omega⟩) : ℝ)) <
      ((m - d : ℕ) : ℝ) *
        (Real.log (C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ : ℝ) -
          Real.log (((m - d : ℕ) : ℝ) / (d : ℝ))) := by
  let g : Fin (m - d) → ℕ :=
    fun t => Nat.gcd (C.Y ⟨t.val, by omega⟩) (C.Y ⟨t.val + d, by omega⟩)
  have hYpos : ∀ j : Fin m, 0 < C.Y j := fun j => lt_trans (C.X_pos j) (C.sep j j)
  have hle : ∀ t : Fin (m - d),
      g t ≤ C.Y ⟨t.val + d, by omega⟩ - C.Y ⟨t.val, by omega⟩ := fun t => by
    have hlt : (⟨t.val, by omega⟩ : Fin m) < ⟨t.val + d, by omega⟩ := by
      show t.val < t.val + d; omega
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt (C.Y_strictMono hlt))
      (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hsum : ∑ t : Fin (m - d), g t ≤ d * (C.Y ⟨m - 1, by omega⟩ - C.Y ⟨0, by omega⟩) :=
    le_trans (Finset.sum_le_sum fun t _ => hle t)
      (sum_stride_diff_le hd hdm C.Y C.Y_strictMono.monotone)
  have hnat : (m - d) ^ (m - d) * ∏ t : Fin (m - d), g t <
      (d * C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ (m - d) :=
    calc
      (m - d) ^ (m - d) * ∏ t : Fin (m - d), g t
          ≤ (∑ t : Fin (m - d), g t) ^ (m - d) := fin_amgm_pow (by omega) g
      _ ≤ (d * (C.Y ⟨m - 1, by omega⟩ - C.Y ⟨0, by omega⟩)) ^ (m - d) :=
            Nat.pow_le_pow_left hsum (m - d)
      _ < (d * C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ (m - d) :=
            Nat.pow_lt_pow_left
              (Nat.mul_lt_mul_of_pos_left (Yspan_lt_gapmm (by omega) C) (by omega)) (by omega)
  have hprod_pos : 0 < ∏ t : Fin (m - d), g t :=
    Finset.prod_pos fun t _ => Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (hYpos _)))
  have hpow_pos : 0 < (m - d) ^ (m - d) := pow_pos (by omega) _
  have hlog_lt := Real.log_lt_log (by exact_mod_cast Nat.mul_pos hpow_pos hprod_pos)
    (show (((m - d) ^ (m - d) * ∏ t : Fin (m - d), g t : ℕ) : ℝ) <
      (((d * C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ (m - d) : ℕ) : ℝ) by exact_mod_cast hnat)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmd_pos : (0 : ℝ) < ((m - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap_pos : (0 : ℝ) < (C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ : ℝ) :=
    Nat.cast_pos.mpr (C.gap_pos _ _)
  have hlhs : Real.log (((m - d) ^ (m - d) * ∏ t : Fin (m - d), g t : ℕ) : ℝ) =
      ((m - d : ℕ) : ℝ) * Real.log ((m - d : ℕ) : ℝ) + ∑ t : Fin (m - d), Real.log (g t : ℝ) := by
    push_cast
    rw [Real.log_mul (by exact_mod_cast ne_of_gt hpow_pos) (by exact_mod_cast ne_of_gt hprod_pos),
        Real.log_pow, Real.log_prod]
    intro t _
    exact_mod_cast ne_of_gt (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (hYpos _))))
  have hrhs : Real.log (((d * C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩) ^ (m - d) : ℕ) : ℝ) =
      ((m - d : ℕ) : ℝ) * (Real.log (d : ℝ) +
        Real.log (C.gap ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ : ℝ)) := by
    push_cast
    rw [Real.log_pow, Real.log_mul (ne_of_gt hd_pos) (ne_of_gt hgap_pos)]
  rw [hrhs] at hlog_lt
  rw [Real.log_div (ne_of_gt hmd_pos) (ne_of_gt hd_pos)]
  linarith

/-- Clique-threshold row-pair budget: prime powers with row degree `a_q ≤ k`
    contribute at most `(k - 1) * m * ln Z` to `∑ a_q(a_q - 1) ln p`. -/
theorem row_pair_gcd_le_budget {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    (C : CrossDivisibleCluster m) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ pe ∈ Q, Nat.Prime pe.1 ∧ 1 ≤ pe.2)
    (hdeg : ∀ pe ∈ Q, (rowDivSet C (pe.1 ^ pe.2)).card ≤ k) :
    (∑ pe ∈ Q,
      ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
      (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) * Real.log (pe.1 : ℝ)) ≤
      ((k : ℝ) - 1) * (m : ℝ) * Real.log (C.Y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℝ) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1 : (∑ pe ∈ Q,
      ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
      (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) * Real.log (pe.1 : ℝ)) ≤
      ((k : ℝ) - 1) * ∑ pe ∈ Q,
        ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun pe hpe => ?_
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (hQ pe hpe).1.one_le)
    have ha_nn : (0 : ℝ) ≤ ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
    have ha_le : ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hdeg pe hpe
    have hmul : ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
        (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) ≤
        ((k : ℝ) - 1) * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) := by
      nlinarith
    have := mul_le_mul_of_nonneg_right hmul hlog_nn
    linarith
  have h2 := sum_rowDivSet_log_le hm C Q hQ
  nlinarith

/-- Small-degree `L_gap` blow-up (explaining why Turan `T(m, k)` transversal models
    force `ln L_gap ≥ (m/k)^2 * H`): if every prime power in `lgapPP C` has
    `a_q ≤ k` and `b_q ≤ k`, then `gapLogSum C ≤ k^2 * ln L_gap`. -/
theorem gap_log_sum_le_deg_sq {m k : ℕ} (C : CrossDivisibleCluster m)
    (ha : ∀ pe ∈ lgapPP C, (rowDivSet C (pe.1 ^ pe.2)).card ≤ k)
    (hb : ∀ pe ∈ lgapPP C, (colDivSet C (pe.1 ^ pe.2)).card ≤ k) :
    gapLogSum C ≤ (k : ℝ) ^ 2 * Real.log (C.L_gap : ℝ) := by
  rw [gapLogSum_eq_sum_lgapPP, ← sum_lgapPP_log_eq_log_Lgap, Finset.mul_sum]
  refine Finset.sum_le_sum fun pe hpe => ?_
  have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hpe).1.one_le)
  have ha' : ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha pe hpe
  have hb' : ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb pe hpe
  have hprod : ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) *
      ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact mul_le_mul_of_nonneg_right hprod hlog_nn

/-- Exact path-graph adjacency pigeonhole: any subset `S : Finset (Fin m)` (`m ≥ 1`)
    satisfies `2 * |S| ≤ m + 1 + |{t < m - 1 : t ∈ S ∧ t + 1 ∈ S}|`.
    In particular, an independent set in `P_m` has size `≤ (m + 1) / 2`, and
    every `S` with `|S| > (m + 1) / 2` contains at least `2|S| - m - 1` adjacent pairs. -/
theorem path_adj_pairs_ge {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin m)) :
    2 * S.card ≤ m + 1 +
      ((Finset.univ : Finset (Fin (m - 1))).filter
        (fun t => (⟨t.val, by omega⟩ : Fin m) ∈ S ∧ (⟨t.val + 1, by omega⟩ : Fin m) ∈ S)).card := by
  let adj := (Finset.univ : Finset (Fin (m - 1))).filter
    (fun t => (⟨t.val, by omega⟩ : Fin m) ∈ S ∧ (⟨t.val + 1, by omega⟩ : Fin m) ∈ S)
  let hitL := (Finset.univ : Finset (Fin (m - 1))).filter
    (fun t => (⟨t.val, by omega⟩ : Fin m) ∈ S)
  let hitR := (Finset.univ : Finset (Fin (m - 1))).filter
    (fun t => (⟨t.val + 1, by omega⟩ : Fin m) ∈ S)
  have hinter : hitL ∩ hitR = adj := by
    ext t; simp [hitL, hitR, adj]
  have hunion : (hitL ∪ hitR).card ≤ m - 1 := by
    calc
      (hitL ∪ hitR).card ≤ (Finset.univ : Finset (Fin (m - 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = m - 1 := Fintype.card_fin (m - 1)
  have hinc := Finset.card_union_add_card_inter hitL hitR
  rw [hinter] at hinc
  have hL_ge : S.card ≤ hitL.card + 1 := by
    have hsub : S ⊆ (hitL.image (fun t => (⟨t.val, by omega⟩ : Fin m))) ∪ {⟨m - 1, by omega⟩} := by
      intro x hx
      by_cases hlast : x.val = m - 1
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Fin.ext hlast))
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
        refine ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩
    calc
      S.card ≤ (hitL.image (fun t => (⟨t.val, by omega⟩ : Fin m)) ∪ {⟨m - 1, by omega⟩}).card :=
        Finset.card_le_card hsub
      _ ≤ (hitL.image (fun t => (⟨t.val, by omega⟩ : Fin m))).card + ({⟨m - 1, by omega⟩} : Finset (Fin m)).card :=
        Finset.card_union_le _ _
      _ ≤ hitL.card + 1 := by
        have h1 := Finset.card_image_le (f := fun t : Fin (m - 1) => (⟨t.val, by omega⟩ : Fin m)) (s := hitL)
        simp only [Finset.card_singleton] at h1 ⊢
        omega
  have hR_ge : S.card ≤ hitR.card + 1 := by
    have hsub : S ⊆ (hitR.image (fun t => (⟨t.val + 1, by omega⟩ : Fin m))) ∪ {⟨0, by omega⟩} := by
      intro x hx
      by_cases hzero : x.val = 0
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Fin.ext hzero))
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
        refine ⟨⟨x.val - 1, by omega⟩, ?_, Fin.ext (by show x.val - 1 + 1 = x.val; omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : (⟨x.val - 1 + 1, by omega⟩ : Fin m) = x :=
          Fin.ext (show x.val - 1 + 1 = x.val by omega)
        simpa [heq] using hx
    calc
      S.card ≤ (hitR.image (fun t => (⟨t.val + 1, by omega⟩ : Fin m)) ∪ {⟨0, by omega⟩}).card :=
        Finset.card_le_card hsub
      _ ≤ (hitR.image (fun t => (⟨t.val + 1, by omega⟩ : Fin m))).card + ({⟨0, by omega⟩} : Finset (Fin m)).card :=
        Finset.card_union_le _ _
      _ ≤ hitR.card + 1 := by
        have h1 := Finset.card_image_le (f := fun t : Fin (m - 1) => (⟨t.val + 1, by omega⟩ : Fin m)) (s := hitR)
        simp only [Finset.card_singleton] at h1 ⊢
        omega
  have hadj_eq : ((Finset.univ : Finset (Fin (m - 1))).filter
      (fun t => (⟨t.val, by omega⟩ : Fin m) ∈ S ∧ (⟨t.val + 1, by omega⟩ : Fin m) ∈ S)).card =
      adj.card := rfl
  rw [hadj_eq]
  omega

/-- Monotonicity pinning (kills the naive `k`-color periodic family):
    for any `i ≤ r < r'` and ANY column `j`, `gcd(X_r, X_{r'}) < h_{i, j}`. -/
theorem pair_gcd_X_lt_upper_gap {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    {i r r' : Fin m} (hir : i ≤ r) (hrr' : r < r') (j : Fin m) :
    Nat.gcd (C.X r) (C.X r') < C.gap i j := by
  have h1 : Nat.gcd (C.X r) (C.X r') < C.gap r ⟨0, hm⟩ := gcd_X_pair_lt_gap0 hm C hrr'
  have h2 : C.gap r ⟨0, hm⟩ ≤ C.gap i ⟨0, hm⟩ := by
    rcases lt_or_eq_of_le hir with hlt | rfl
    · exact le_of_lt (gap_col_strictAnti C ⟨0, hm⟩ hlt)
    · exact le_refl _
  have h3 : C.gap i ⟨0, hm⟩ ≤ C.gap i j := by
    rcases lt_or_eq_of_le (show (⟨0, hm⟩ : Fin m) ≤ j from Nat.zero_le j.val) with hlt | heq
    · exact le_of_lt (gap_row_strictMono C i hlt)
    · rw [← heq]
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

/-- Monotonicity pinning aggregate bound on `H`: for any pair `r < r'`,
    `(r + 1) * m * ln gcd(X_r, X_{r'}) < gapLogSum C`. -/
theorem upper_rect_gapLogSum_gt_gcd_X {m : ℕ} (hm : 0 < m) (C : CrossDivisibleCluster m)
    {r r' : Fin m} (hrr' : r < r') :
    ((r.val + 1 : ℕ) : ℝ) * (m : ℝ) * Real.log (Nat.gcd (C.X r) (C.X r') : ℝ) <
      gapLogSum C := by
  let rows : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i ≤ r)
  have hrows_card : rows.card = r.val + 1 := by
    have hbij : rows.card = (Finset.Iic r.val).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Iic.mpr (Finset.mem_filter.mp hi).2
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro k hk
        have hkr : k ≤ r.val := Finset.mem_Iic.mp hk
        exact ⟨⟨k, lt_of_le_of_lt hkr r.isLt⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
    rw [hbij, Nat.card_Iic]
  have hsplit : (∑ i ∈ rows, ∑ j : Fin m, Real.log (C.gap i j : ℝ)) ≤ gapLogSum C := by
    unfold gapLogSum
    refine Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => ?_
    exact Real.log_nonneg (by exact_mod_cast C.gap_pos i j)
  have hpt : ∀ i ∈ rows, ∀ j : Fin m,
      Real.log (Nat.gcd (C.X r) (C.X r') : ℝ) < Real.log (C.gap i j : ℝ) := by
    intro i hi j
    have hgpos : 0 < Nat.gcd (C.X r) (C.X r') :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.X_pos r)))
    exact Real.log_lt_log (Nat.cast_pos.mpr hgpos)
      (by exact_mod_cast pair_gcd_X_lt_upper_gap hm C (Finset.mem_filter.mp hi).2 hrr' j)
  have hrows_ne : rows.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl r⟩⟩
  have hcols_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hlt : (∑ _i ∈ rows, ∑ _j : Fin m, Real.log (Nat.gcd (C.X r) (C.X r') : ℝ)) <
      ∑ i ∈ rows, ∑ j : Fin m, Real.log (C.gap i j : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hrows_ne fun i hi =>
      Finset.sum_lt_sum_of_nonempty hcols_ne fun j _ => hpt i hi j
  have hconst : (∑ _i ∈ rows, ∑ _j : Fin m, Real.log (Nat.gcd (C.X r) (C.X r') : ℝ)) =
      ((r.val + 1 : ℕ) : ℝ) * (m : ℝ) * Real.log (Nat.gcd (C.X r) (C.X r') : ℝ) := by
    simp [Finset.sum_const, Fintype.card_fin, hrows_card, nsmul_eq_mul]
    ring
  rw [hconst] at hlt
  exact lt_of_lt_of_le hlt hsplit

/-- Elementary Popoviciu variance inequality on ordered pairwise squared differences:
    `4 * ∑_{i < j} (f j - f i)^2 ≤ m^2 * (f (m - 1) - f 0)^2` for any monotone `f : Fin m → ℝ`. -/
theorem popoviciu_sum_sq_diff_le {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) (hf : Monotone f) :
    4 * (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
      (f p.2 - f p.1) ^ 2) ≤
      (m : ℝ) ^ 2 * (f ⟨m - 1, by omega⟩ - f ⟨0, by omega⟩) ^ 2 := by
  let a := f ⟨0, by omega⟩
  let b := f ⟨m - 1, by omega⟩
  let mid := (a + b) / 2
  have hbound : ∀ i : Fin m, (f i - mid) ^ 2 ≤ ((b - a) / 2) ^ 2 := fun i => by
    have hlo : a ≤ f i := hf (show (⟨0, by omega⟩ : Fin m) ≤ i from Nat.zero_le i.val)
    have hhi : f i ≤ b := hf (show i ≤ ⟨m - 1, by omega⟩ from Nat.le_sub_one_of_lt i.isLt)
    have habs : |f i - mid| ≤ (b - a) / 2 := abs_le.mpr ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have h1 := habs
    nlinarith [abs_le.mp h1, sq_abs (f i - mid)]
  have hsum_var : ∑ i : Fin m, (f i - mid) ^ 2 ≤ (m : ℝ) * ((b - a) / 2) ^ 2 := by
    calc
      ∑ i : Fin m, (f i - mid) ^ 2 ≤ ∑ _i : Fin m, ((b - a) / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ => hbound i
      _ = (m : ℝ) * ((b - a) / 2) ^ 2 := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  let P := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  have h2P : 2 * (∑ p ∈ P, (f p.2 - f p.1) ^ 2) =
      ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 := by
    let Q := Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)
    let E := Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)
    have hQ : ∑ p ∈ Q, (f p.2 - f p.1) ^ 2 = ∑ p ∈ P, (f p.2 - f p.1) ^ 2 := by
      refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p1 _ p2 _ h; exact Prod.swap_injective h
      · intro p hp
        exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
               Prod.swap_swap p⟩
      · intro p _; dsimp [Prod.swap]; ring
    have hE : ∑ p ∈ E, (f p.2 - f p.1) ^ 2 = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
    have hunion : (Finset.univ : Finset (Fin m × Fin m)) = P ∪ (Q ∪ E) := by
      ext p; simp only [P, Q, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · intro _; trivial
    have hd1 : Disjoint P (Q ∪ E) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hq | he
      · exact lt_asymm hlt (Finset.mem_filter.mp hq).2
      · exact ne_of_lt hlt (Finset.mem_filter.mp he).2
    have hd2 : Disjoint Q E := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      exact ne_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have htot : (∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2) =
        ∑ p : Fin m × Fin m, (f p.2 - f p.1) ^ 2 := by
      rw [← Fintype.sum_prod_type (f := fun p : Fin m × Fin m => (f p.1 - f p.2) ^ 2)]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [htot, hunion, Finset.sum_union hd1, Finset.sum_union hd2, hQ, hE]
    ring
  have hlagrange : ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 ≤
      2 * (m : ℝ) * ∑ i : Fin m, (f i - mid) ^ 2 := by
    let s := ∑ i : Fin m, (f i - mid)
    have hexpand : ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 =
        2 * (m : ℝ) * (∑ i : Fin m, (f i - mid) ^ 2) - 2 * s ^ 2 := by
      have hterm : ∀ i j : Fin m,
          (f i - f j) ^ 2 = (f i - mid) ^ 2 + (f j - mid) ^ 2 - 2 * (f i - mid) * (f j - mid) :=
        fun _ _ => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin m, ∑ _j : Fin m, (f i - mid) ^ 2 =
          (m : ℝ) * ∑ i : Fin m, (f i - mid) ^ 2 := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      have h2 : ∑ _i : Fin m, ∑ j : Fin m, (f j - mid) ^ 2 =
          (m : ℝ) * ∑ i : Fin m, (f i - mid) ^ 2 := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      have h3 : ∑ i : Fin m, ∑ j : Fin m, 2 * (f i - mid) * (f j - mid) = 2 * s ^ 2 := by
        simp only [s, sq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, h3]
      ring
    rw [hexpand]
    nlinarith [sq_nonneg s]
  nlinarith

/-- Self-contained Vandermonde-Popoviciu log-capacity upper bound on `pairGcdXSum`:
    for `m ≥ 2`, `4 * pairGcdXSum C ≤ m(m - 1) * (2 ln(X_{m-1} - X_0) - ln(2(m - 1)/m))`. -/
theorem vandermonde_popoviciu_gcd_X_bound {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m) :
    4 * pairGcdXSum C ≤
      (m : ℝ) * ((m : ℝ) - 1) *
        (2 * Real.log ((C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩ : ℕ) : ℝ) -
          Real.log (2 * ((m : ℝ) - 1) / (m : ℝ))) := by
  let P := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  have hP_card : 2 * P.card = m * (m - 1) := by
    simpa [P] using two_mul_card_strict_pairs (Finset.univ : Finset (Fin m))
  have hP_pos : 0 < P.card := by
    have : 2 ≤ m * (m - 1) := Nat.mul_le_mul hm (show 1 ≤ m - 1 by omega)
    omega
  have hP_real_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_pos
  have hsq_le : (∑ p ∈ P, (Nat.gcd (C.X p.1) (C.X p.2) : ℝ) ^ 2) ≤
      ∑ p ∈ P, ((C.X p.2 : ℝ) - (C.X p.1 : ℝ)) ^ 2 := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hnat : Nat.gcd (C.X p.1) (C.X p.2) ≤ C.X p.2 - C.X p.1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt (C.X_strictMono hlt))
        (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hreal : (Nat.gcd (C.X p.1) (C.X p.2) : ℝ) ≤ (C.X p.2 : ℝ) - (C.X p.1 : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat
      rwa [Nat.cast_sub (le_of_lt (C.X_strictMono hlt))] at this
    have hnn : (0 : ℝ) ≤ (Nat.gcd (C.X p.1) (C.X p.2) : ℝ) := Nat.cast_nonneg _
    exact pow_le_pow_left₀ hnn hreal 2
  have hpop := popoviciu_sum_sq_diff_le (by omega) (fun i => (C.X i : ℝ))
    (fun _ _ hab => Nat.cast_le.mpr (C.X_strictMono.monotone hab))
  have hsum_sq_le : ∑ p ∈ P, (Nat.gcd (C.X p.1) (C.X p.2) : ℝ) ^ 2 ≤
      ((m : ℝ) ^ 2 / 4) * ((C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩ : ℕ) : ℝ) ^ 2 := by
    have hcast_sub : (C.X ⟨m - 1, by omega⟩ : ℝ) - (C.X ⟨0, by omega⟩ : ℝ) =
        ((C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩ : ℕ) : ℝ) :=
      (Nat.cast_sub (le_of_lt (C.X_strictMono (show (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ by
        show 0 < m - 1; omega)))).symm
    rw [hcast_sub] at hpop
    linarith
  have hw_nn : ∀ p ∈ P, (0 : ℝ) ≤ (P.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr (le_of_lt hP_real_pos)
  have hw_sum : ∑ _p ∈ P, (P.card : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hP_real_pos)]
  have hg_pos : ∀ p ∈ P, 0 < (Nat.gcd (C.X p.1) (C.X p.2) : ℝ) ^ 2 := fun p _ =>
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.X_pos p.1))))) 2
  have hprod_le := Real.geom_mean_le_arith_mean_weighted P (fun _ => (P.card : ℝ)⁻¹)
    (fun p => (Nat.gcd (C.X p.1) (C.X p.2) : ℝ) ^ 2) hw_nn hw_sum
    (fun p hp => le_of_lt (hg_pos p hp))
  have hlog_lhs : Real.log (∏ p ∈ P, ((Nat.gcd (C.X p.1) (C.X p.2) : ℝ) ^ 2) ^ ((P.card : ℝ)⁻¹)) =
      (2 / (P.card : ℝ)) * pairGcdXSum C := by
    rw [Real.log_prod]
    · unfold pairGcdXSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Real.log_rpow (hg_pos p hp), Real.log_pow]
      ring
    · intro p hp
      exact ne_of_gt (Real.rpow_pos_of_pos (hg_pos p hp) _)
  have hgm_pos : 0 < ∏ p ∈ P, ((Nat.gcd (C.X p.1) (C.X p.2) : ℝ) ^ 2) ^ ((P.card : ℝ)⁻¹) :=
    Finset.prod_pos fun p hp => Real.rpow_pos_of_pos (hg_pos p hp) _
  have hrhs_le : (∑ p ∈ P, (P.card : ℝ)⁻¹ * (Nat.gcd (C.X p.1) (C.X p.2) : ℝ) ^ 2) ≤
      ((m : ℝ) / (2 * ((m : ℝ) - 1))) *
        ((C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩ : ℕ) : ℝ) ^ 2 := by
    rw [← Finset.mul_sum]
    have hcard_r : 2 * (P.card : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have : ((2 * P.card : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hP_card
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hcoef : (P.card : ℝ)⁻¹ * ((m : ℝ) ^ 2 / 4) = (m : ℝ) / (2 * ((m : ℝ) - 1)) := by
      field_simp
      nlinarith
    calc
      (P.card : ℝ)⁻¹ * ∑ p ∈ P, (Nat.gcd (C.X p.1) (C.X p.2) : ℝ) ^ 2
          ≤ (P.card : ℝ)⁻¹ * (((m : ℝ) ^ 2 / 4) *
              ((C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩ : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_sq_le (inv_nonneg.mpr (le_of_lt hP_real_pos))
      _ = ((m : ℝ) / (2 * ((m : ℝ) - 1))) *
              ((C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩ : ℕ) : ℝ) ^ 2 := by
            rw [← mul_assoc, hcoef]
  have hlog_ineq := Real.log_le_log hgm_pos (le_trans hprod_le hrhs_le)
  rw [hlog_lhs] at hlog_ineq
  have hspan_pos : (0 : ℝ) < ((C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (C.X_strictMono
      (show (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ by show 0 < m - 1; omega)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog_rhs :
      Real.log (((m : ℝ) / (2 * ((m : ℝ) - 1))) *
        ((C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩ : ℕ) : ℝ) ^ 2) =
      2 * Real.log ((C.X ⟨m - 1, by omega⟩ - C.X ⟨0, by omega⟩ : ℕ) : ℝ) -
        Real.log (2 * ((m : ℝ) - 1) / (m : ℝ)) := by
    rw [Real.log_mul (ne_of_gt (div_pos hm_pos (by linarith))) (ne_of_gt (pow_pos hspan_pos 2)),
        Real.log_pow, Real.log_div (ne_of_gt hm_pos) (ne_of_gt (by linarith)),
        Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hm_pos)]
    ring
  rw [hlog_rhs] at hlog_ineq
  have h2P_r : 2 * (P.card : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    have : ((2 * P.card : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hP_card
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_ineq (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hP_real_pos))
  have hlhs_simp : 2 * (P.card : ℝ) * (2 / (P.card : ℝ) * pairGcdXSum C) = 4 * pairGcdXSum C := by
    field_simp
    ring
  rw [hlhs_simp, h2P_r] at hmul
  exact hmul

/-! ## 4. Exact Tightening of `quad_Z_bound` to `X`-Mean & `ln det(K) ≥ 0` -/

/-- Exact triangular-pair non-negativity: for ALL `a, b : ℤ`,
    `2ab - a(a-1) - b(b-1) = 2a - (a-b)(a-b+1) ≤ 2a`. -/
theorem quad_pair_le_two_a (a b : ℤ) :
    2 * a * b - a * (a - 1) - b * (b - 1) ≤ 2 * a := by
  have htri : 0 ≤ (a - b) * (a - b + 1) := by
    rcases le_or_gt (a - b) 0 with h | h
    · by_cases h0 : a - b = 0
      · rw [h0]; norm_num
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (le_of_lt h) (by omega)
  have hid : 2 * a - (2 * a * b - a * (a - 1) - b * (b - 1)) = (a - b) * (a - b + 1) := by ring
  linarith

/-- Sharp asymmetric quadratic inequality: for all `0 ≤ m, 0 ≤ a, 0 ≤ b`,
    `2(m-1)ab - m(a(a-1)+b(b-1)) ≤ 2ma`. -/
theorem quad_form_le_two_m_a {m a b : ℤ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * (m - 1) * a * b - m * (a * (a - 1) + b * (b - 1)) ≤ 2 * m * a := by
  have hp := quad_pair_le_two_a a b
  have h2ab : 0 ≤ 2 * a * b := by nlinarith
  nlinarith

/-- Exact row-mean tightening:
    `gapLogSum C - pairGcdXSum C - pairGcdYSum C ≤ ∑ i : Fin m, ln X_i`.
    (Equivalently, `∏ h_{ij} ≤ (∏ X_i) * (∏_{i<i'} gcd(X_i, X_{i'})) * (∏_{j<j'} gcd(Y_j, Y_{j'}))`.) -/
theorem gapLogSum_sub_pairGcd_le_sum_log_X {m : ℕ} (C : CrossDivisibleCluster m) :
    gapLogSum C - pairGcdXSum C - pairGcdYSum C ≤
      ∑ i : Fin m, Real.log (C.X i : ℝ) := by
  have h1 := gapLogSum_eq_sum_lgapPP C
  have h2 := sum_lgapPP_row_pairs_le C
  have h3 := sum_lgapPP_col_pairs_le C
  have hswap : (∑ pe ∈ lgapPP C, ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) ≤
      ∑ i : Fin m, Real.log (C.X i : ℝ) := by
    have hlhs : (∑ pe ∈ lgapPP C,
        ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) =
        ∑ i : Fin m, ∑ pe ∈ lgapPP C,
          if pe.1 ^ pe.2 ∣ C.X i then Real.log (pe.1 : ℝ) else 0 := by
      calc
        ∑ pe ∈ lgapPP C, ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)
            = ∑ pe ∈ lgapPP C, ∑ i : Fin m,
                (if pe.1 ^ pe.2 ∣ C.X i then Real.log (pe.1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun pe _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              rfl
        _ = ∑ i : Fin m, ∑ pe ∈ lgapPP C,
                (if pe.1 ^ pe.2 ∣ C.X i then Real.log (pe.1 : ℝ) else 0) := Finset.sum_comm
    rw [hlhs]
    refine Finset.sum_le_sum fun i _ => ?_
    exact sum_log_prime_pow_dvd_le (C.X_pos i) (lgapPP C) (lgapPP_spec C)
  have hpw : (∑ pe ∈ lgapPP C,
      (2 * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
        ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) -
        ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1)) *
        Real.log (pe.1 : ℝ)) ≤
      ∑ pe ∈ lgapPP C, 2 * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ) := by
    refine Finset.sum_le_sum fun pe hpe => ?_
    have hlog_nn : 0 ≤ Real.log (pe.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (lgapPP_spec C pe hpe).1.one_le)
    have hq_int := quad_pair_le_two_a
      ((rowDivSet C (pe.1 ^ pe.2)).card : ℤ) ((colDivSet C (pe.1 ^ pe.2)).card : ℤ)
    have hq_real :
        2 * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
          ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) -
          ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) ≤
        2 * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) := by
      exact_mod_cast hq_int
    exact mul_le_mul_of_nonneg_right hq_real hlog_nn
  have hexp : (∑ pe ∈ lgapPP C,
      (2 * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) -
        ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) -
        ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1)) *
        Real.log (pe.1 : ℝ)) =
      2 * (∑ pe ∈ lgapPP C,
        ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) *
          Real.log (pe.1 : ℝ)) -
      (∑ pe ∈ lgapPP C,
        ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * (((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) *
          Real.log (pe.1 : ℝ)) -
      (∑ pe ∈ lgapPP C,
        ((colDivSet C (pe.1 ^ pe.2)).card : ℝ) * (((colDivSet C (pe.1 ^ pe.2)).card : ℝ) - 1) *
          Real.log (pe.1 : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have h2sum : (∑ pe ∈ lgapPP C,
      2 * ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ)) =
      2 * ∑ pe ∈ lgapPP C, ((rowDivSet C (pe.1 ^ pe.2)).card : ℝ) * Real.log (pe.1 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp, h2sum] at hpw
  linarith

/-- Sharp `X`-mean quadratic bound (strictly improving `Scheme22AdditiveConflict.quad_Z_bound`
    from `ln Y_{m-1}` to `(1/m) ∑ ln X_i < ln X_{m-1} < ln Y_0 ≤ ln Y_{m-1}`):
    `(m - 1) * gapLogSum C - m * (pairGcdXSum C + pairGcdYSum C) ≤ m * ∑ i, ln X_i`. -/
theorem quad_Xmean_bound {m : ℕ} (_hm : 1 ≤ m) (C : CrossDivisibleCluster m) :
    ((m : ℝ) - 1) * gapLogSum C - (m : ℝ) * (pairGcdXSum C + pairGcdYSum C) ≤
      (m : ℝ) * ∑ i : Fin m, Real.log (C.X i : ℝ) := by
  have hbase := gapLogSum_sub_pairGcd_le_sum_log_X C
  have hgap_nn : 0 ≤ gapLogSum C :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Real.log_nonneg (by exact_mod_cast C.gap_pos i j)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Corollary: `2H - G_X - G_Y ≥ 2Δ` forces the row geometric-mean log height
    `(1/m) ∑ i, ln X_i ≥ (m - 1)Δ` (strictly stronger than `ln Z ≥ (m - 1)Δ`). -/
theorem homogeneous_gap_forces_Xmean {m : ℕ} (hm : 2 ≤ m) (C : CrossDivisibleCluster m)
    {Δ : ℝ}
    (hΔ : 2 * Δ ≤
      2 * gapLogSum C / (m : ℝ) ^ 2 -
        2 * (pairGcdXSum C + pairGcdYSum C) / ((m : ℝ) * ((m : ℝ) - 1))) :
    ((m : ℝ) - 1) * Δ ≤ (∑ i : Fin m, Real.log (C.X i : ℝ)) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hscale : 2 * ((m : ℝ) - 1) * (m : ℝ) ^ 2 * Δ ≤
      2 * ((m : ℝ) - 1) * gapLogSum C - 2 * (m : ℝ) * (pairGcdXSum C + pairGcdYSum C) := by
    have hmul := mul_le_mul_of_nonneg_left hΔ (le_of_lt (mul_pos (mul_pos hm_pos hm_pos) hm1_pos))
    have hlhs_eq : (m : ℝ) * (m : ℝ) * ((m : ℝ) - 1) *
        (2 * gapLogSum C / (m : ℝ) ^ 2 -
          2 * (pairGcdXSum C + pairGcdYSum C) / ((m : ℝ) * ((m : ℝ) - 1))) =
        2 * ((m : ℝ) - 1) * gapLogSum C - 2 * (m : ℝ) * (pairGcdXSum C + pairGcdYSum C) := by
      field_simp
    nlinarith
  have hX := quad_Xmean_bound (by omega) C
  rw [le_div_iff₀ hm_pos]
  nlinarith

/-- Direct log-determinant positivity for the scaled Cauchy matrix `K_{ij} = X_i / (Y_j - X_i)`:
    `gapLogSum C ≤ ∑ i, ln X_i + ∑_{i<i'} ln(X_{i'} - X_i) + ∑_{j<j'} ln(Y_{j'} - Y_j)`
    (in fact proved directly with the strictly smaller `gcd(X_i, X_{i'})` and `gcd(Y_j, Y_{j'})`). -/
theorem log_det_quotK_nonneg {m : ℕ} (C : CrossDivisibleCluster m) :
    gapLogSum C ≤
      (∑ i : Fin m, Real.log (C.X i : ℝ)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        Real.log ((C.X p.2 - C.X p.1 : ℕ) : ℝ)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        Real.log ((C.Y p.2 - C.Y p.1 : ℕ) : ℝ)) := by
  have hbase := gapLogSum_sub_pairGcd_le_sum_log_X C
  have hX_le : pairGcdXSum C ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        Real.log ((C.X p.2 - C.X p.1 : ℕ) : ℝ) := by
    unfold pairGcdXSum
    refine Finset.sum_le_sum fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hgpos : 0 < Nat.gcd (C.X p.1) (C.X p.2) :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt (C.X_pos p.1)))
    have hdvd : Nat.gcd (C.X p.1) (C.X p.2) ≤ C.X p.2 - C.X p.1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt (C.X_strictMono hlt))
        (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    exact Real.log_le_log (Nat.cast_pos.mpr hgpos) (by exact_mod_cast hdvd)
  have hY_le : pairGcdYSum C ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        Real.log ((C.Y p.2 - C.Y p.1 : ℕ) : ℝ) := by
    unfold pairGcdYSum
    refine Finset.sum_le_sum fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hYpos : 0 < C.Y p.1 := lt_trans (C.X_pos p.1) (C.sep p.1 p.1)
    have hgpos : 0 < Nat.gcd (C.Y p.1) (C.Y p.2) :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.ne_of_gt hYpos))
    have hdvd : Nat.gcd (C.Y p.1) (C.Y p.2) ≤ C.Y p.2 - C.Y p.1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt (C.Y_strictMono hlt))
        (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    exact Real.log_le_log (Nat.cast_pos.mpr hgpos) (by exact_mod_cast hdvd)
  linarith

end Erdos287.Scheme23EscapeHatches
