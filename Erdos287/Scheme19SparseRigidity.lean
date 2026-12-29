import Erdos287.Scheme19SparseDimension

namespace Erdos287.Scheme19Sparse
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer
open Scheme11Grouped Scheme11Box Scheme12AuxRows Scheme12PairCost Scheme12DoubleBox
open Scheme13System Scheme13BasicRows Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments
open Scheme13Pair Scheme12Transfer Scheme11GroupLimits
open Scheme13TrialAssembly Scheme18Sparse Scheme11Product
open scoped Classical
noncomputable section

variable {G m k W : ℕ} {I J C b δ ε : ℝ} {A : Fin G × Fin m → ℕ}
  {f : V (k+2) → ℝ} {s : Span}


set_option maxHeartbeats 2000000


open Scheme5 Scheme9Isolation Scheme10Isolation Scheme11Applications
variable {D μ β : ℝ}

theorem cross_cap_constant (mp : 0 < m) (ep : 0 < ε) :
    2/b*C/I < ((2/b*C/I+ε)*(m:ℝ)^2)/(m:ℝ)^2 := by
  rw [mul_div_cancel_right₀ _ (by positivity)]
  exact lt_add_of_pos_right _ ep

/-- In this specialization the cap comes from the actual positive square
weights. Uniform slack in the displayed integral ratio must be supplied
when the test and its dimension vary with the row length. -/
theorem actual_sparse_eventually {d : ℕ} {Δ : ℕ → ℕ}
    (hd : 0 < d) (hg : 2*d ≤ G) (hp : 0 < μ) (be : 0 ≤ β)
    (margin : (d:ℝ)*G+d*β*μ < G*μ) (dn : 0 ≤ D)
    (tends : Tendsto (fun m : ℕ => (Δ m:ℝ) / m) atTop (𝓝 0)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop,
      ∀ {k : ℕ} (A : Fin G × Fin m → ℕ) (_e : Fin (k+2) ≃ Fin G × Fin m),
      (∀ z, 0 < A z) → Function.Injective A →
      ∀ {b δ I J C : ℝ} {f : V (k+2) → ℝ}, Test f δ → 0 < δ → 0 < b → b+2*δ < 1/2 →
      mean (squareTest f) = I →
      (∀ i, mean (fun x => f x * integrate i f x) = J) → mean (paired f) = C →
      2/b*C/I < D/(m:ℝ)^2 → Strict (G*m) b μ β I J C →
      ∀ s : Span, ∀ᶠ N in atTop, ∃ w : ℕ → ℝ, (∀ n ∈ win s N, 0 ≤ w n) ∧
        ControlledMoments μ β (win s N) w (count A) ∧
        ∀ E : Finset (Edge G m), E ⊆ candidates d G m → degreeBound d E (Δ m) →
        ∀ M Z : ℝ, 0 < M →
        M * (∑ n ∈ win s N, w n^2) ≤ Z * (∑ n ∈ win s N, w n)^2 →
        ∃ e ∈ E, ∃ U : Finset ℕ, U ⊆ win s N ∧ (∀ n ∈ U, primePair A e n) ∧
          (a / E.card)^2 * M ≤ Z * U.card := by
  obtain ⟨a,ap,h⟩ := sparse_eventually hd hg hp margin dn tends
  refine ⟨a,ap,?_⟩
  filter_upwards [h] with m hit
  intro k A e pos inj b δ I J C f test dp bp hu i j c r p s
  filter_upwards [sieve_controls_edges e pos inj test dp bp hu i j c s dn r hp be p] with N q
  obtain ⟨w,nn,mom,cap⟩ := q
  exact ⟨w,nn,mom,fun E sub deg _ _ mpos sq => hit sub deg (cap d E) nn mom mpos sq⟩

open Scheme13GroupGram Scheme13BoxInner Scheme13RowGram Scheme13SimplexUpper

/-- A finite hit lower estimate and a second moment upper estimate
transfer the dimension obstruction only in the stated directions. -/
theorem cluster_dimension_floor {d c K : ℕ} {θ a W R H : ℝ}
    (z : (Fin G × Fin m) ≃ Fin K) (hk : 2 ≤ K)
    (hg : 0 < G) (hd : 0 < d) (hδ : 0 < δ) (hb : 2*δ ≤ b) (ht : b ≤ θ)
    (hD : D*δ ≤ 1) (hs : δ*G ≤ d) (f : Fin c → V K → ℝ)
    (cont : ∀ j, Continuous (f j)) (zero : ∀ j, Vanish δ (f j))
    (hi : ∀ j, 0 < dot δ (f j) (f j))
    (qn : ∀ j, 0 ≤ hits δ (f j) + 2/b*off δ (f j) z)
    (ap : 0 < a) (cp : 0 < c) (wp : 0 < W) (rp : 0 < R)
    (moment : (c:ℝ)*(d+G*a)*W*R ≤ H^2)
    (hit : H^2 ≤ (∑ j, hits δ (f j))^2)
    (cost : (∑ j, dot δ (f j) (f j))*(∑ j, (hits δ (f j) + 2/b*off δ (f j) z)) ≤ (c:ℝ)*W*R) :
    2*(d:ℝ) < θ*G ∧ d*(G:ℝ)*(θ*D-2) < (θ*G-2*d)*(log (G*m:ℕ)+1) :=
  projected_dimension_floor z hk hg hd hδ hb ht hD hs f cont zero hi qn
    (cluster_test_margin ap hg cp wp rp moment hit cost)

end
end Erdos287.Scheme19Sparse
