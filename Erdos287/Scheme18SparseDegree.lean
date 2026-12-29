import Erdos287.Scheme18SparseRetention

namespace Erdos287.Scheme18Sparse
open Finset Scheme5 Scheme11GroupLimits Scheme14Retention
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
variable {G m d : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    {A : Fin G × Fin m → ℕ} {μ β a C : ℝ}

variable {E : Finset (Edge G m)} {Δ : ℕ}

open Filter Topology

/-- Orient edges by increasing group. A bound on total missing degree
in particular implies this one-sided bound. -/
def degreeBound (d : ℕ) (E : Finset (Edge G m)) (Δ : ℕ) :=
  ∀ i, ((candidates d G m \ E).filter fun e => e.1 = i).card ≤ Δ

def CorrCap (d : ℕ) (E : Finset (Edge G m)) (A : Fin G × Fin m → ℕ)
    (T : Finset ℕ) (w : ℕ → ℝ) (C : ℝ) :=
  ∀ e ∈ candidates d G m \ E, score A T w e ≤ (C * ∑ n ∈ T, w n) / (m:ℝ)^2

theorem missing_count (deg : degreeBound d E Δ) :
    (candidates d G m \ E).card ≤ G*m*Δ := by
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun _ _ => mem_univ _)]
  apply (sum_le_sum (s:=univ) (fun i _ => deg i)).trans
  simp [Fintype.card_prod]

theorem missing_loss_bound (hm : 0 < m) (hc : 0 ≤ C)
    (hp : 0 < ∑ n ∈ T, w n) (deg : degreeBound d E Δ) (cap : CorrCap d E A T w C) :
    (∑ e ∈ candidates d G m \ E, score A T w e) ≤
      (G*C*((Δ:ℝ)/m)) * ∑ n ∈ T, w n := by
  apply (sum_le_sum cap).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (missing_count deg))
    (show 0 ≤ (C * ∑ n ∈ T, w n) / (m:ℝ)^2 by positivity)).trans
  push_cast
  apply le_of_eq
  field_simp

theorem sparse_degree_retention (hm : 0 < m) (hc : 0 ≤ C)
    (hp : 0 < ∑ n ∈ T, w n) (deg : degreeBound d E Δ) (cap : CorrCap d E A T w C)
    (retain : a * (∑ n ∈ T, w n) ≤ ∑ n ∈ useful d T (count A), w n)
    (small : G*C*((Δ:ℝ)/m) ≤ a/2) :
    a/2 * (∑ n ∈ T, w n) + ∑ e ∈ candidates d G m \ E, score A T w e ≤
      ∑ n ∈ useful d T (count A), w n := by
  linarith only [missing_loss_bound hm hc hp deg cap, retain,
    mul_le_mul_of_nonneg_right small hp.le]

/-- Fixed group parameters. The graph, slopes, weights and trial interval
may vary with m. A missing degree of o(m) costs o(W) under the displayed cap. -/
theorem sparse_eventually (hd : 0 < d) (hg : 2*d ≤ G) (hμ : 0 < μ)
    (margin : (d:ℝ)*G+d*β*μ < G*μ) (hc : 0 ≤ C) {D : ℕ → ℕ}
    (tends : Tendsto (fun m : ℕ => (D m:ℝ) / m) atTop (𝓝 0)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ m : ℕ in atTop, ∀ {T : Finset ℕ} {w : ℕ → ℝ}
      {A : Fin G × Fin m → ℕ} {E : Finset (Edge G m)} {M Z : ℝ},
      E ⊆ candidates d G m → degreeBound d E (D m) → CorrCap d E A T w C →
      (∀ n ∈ T, 0 ≤ w n) → ControlledMoments μ β T w (count A) →
      0 < M → M * (∑ n ∈ T, w n ^ 2) ≤ Z * (∑ n ∈ T, w n)^2 →
      ∃ e ∈ E, ∃ U : Finset ℕ, U ⊆ T ∧ (∀ n ∈ U, primePair A e n) ∧
        (b / E.card)^2 * M ≤ Z * U.card := by
  obtain ⟨a,pos,retain⟩ := uniform_retention hd (by omega : 0 < G) hμ margin
  have decay : Tendsto (fun m : ℕ => (G:ℝ)*C*((D m:ℝ)/m)) atTop (𝓝 0) := by
    simpa using tends.const_mul ((G:ℝ)*C)
  refine ⟨a/2,half_pos pos,?_⟩
  filter_upwards [eventually_gt_atTop 0, decay.eventually_lt_const (half_pos pos)] with m hm h
  intro T w A E M Z sub deg cap hw mom mp sq
  exact sparse_quantity hd hg hw sub mom.1 (half_pos pos)
    (sparse_degree_retention hm hc mom.1 deg cap (retain hw mom) h.le) mp sq

end
end Erdos287.Scheme18Sparse

