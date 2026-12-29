import Erdos287.Scheme19SparseCap
import Erdos287.Scheme18SparseClusters
import verification.Scheme13GroupGram

namespace Erdos287.Scheme19Sparse
open Finset Real Filter Erdos287GapTheory.Maynard.Cube
open Scheme13GroupGram Scheme13BoxInner Scheme13SimplexUpper Scheme13RowGram
open Scheme18Sparse Scheme5
noncomputable section
set_option maxHeartbeats 1200000

/-- A direct sum of independently budgeted block tests cannot improve the
minimum dimension. No independence of the sampled random variables is needed. -/
theorem block_pass_exists {c d : ℕ} {I U Q : Fin c → ℝ}
    (i : ∀ j, 0 < I j) (q : ∀ j, 0 ≤ Q j)
    (margin : (d:ℝ)*(∑ j, I j)*(∑ j, Q j) < (∑ j, U j)^2) :
    ∃ j, (d:ℝ)*I j*Q j < U j^2 := by
  by_contra! bad
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=U) (f:=fun j => (d:ℝ)*I j) (g:=Q)
    univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) (i j).le)
    (fun j _ => q j) (fun j _ => bad j)
  rw [←mul_sum] at h
  exact margin.not_ge h

variable {c G d m K : ℕ} {b δ θ D : ℝ}

theorem projected_dimension_floor (z : (Fin G × Fin m) ≃ Fin K) (hk : 2 ≤ K)
    (hg : 0 < G) (hd : 0 < d) (hδ : 0 < δ) (hb : 2*δ ≤ b) (ht : b ≤ θ)
    (hD : D*δ ≤ 1) (hs : δ*G ≤ d) (f : Fin c → V K → ℝ)
    (cont : ∀ j, Continuous (f j)) (zero : ∀ j, Vanish δ (f j))
    (hi : ∀ j, 0 < dot δ (f j) (f j))
    (qn : ∀ j, 0 ≤ hits δ (f j) + 2/b*off δ (f j) z)
    (margin : (d:ℝ)*(∑ j, dot δ (f j) (f j))*
        (∑ j, (hits δ (f j) + 2/b*off δ (f j) z)) < (∑ j, hits δ (f j))^2) :
    2*(d:ℝ) < θ*G ∧ d*(G:ℝ)*(θ*D-2) < (θ*G-2*d)*(log (G*m:ℕ)+1) := by
  obtain ⟨j,v⟩ := block_pass_exists (U:=fun j => hits δ (f j)) hi qn margin
  have e : G*m = K := by simpa using Fintype.card_congr z
  rw [e]
  exact dimension z hk hg hd hδ hb ht hD hs (cont j) (zero j) (hi j) v

/-- Transfer a finite block Cauchy margin only when the continuum
comparison inequalities are available with the correct direction. -/
theorem cluster_test_margin {I U Q : Fin c → ℝ} {J W R a : ℝ}
    (ap : 0 < a) (gp : 0 < G) (cp : 0 < c) (wp : 0 < W) (rp : 0 < R)
    (moment : (c:ℝ)*(d+G*a)*W*R ≤ J^2)
    (hit : J^2 ≤ (∑ j, U j)^2)
    (cost : (∑ j, I j)*(∑ j, Q j) ≤ (c:ℝ)*W*R) :
    (d:ℝ)*(∑ j, I j)*(∑ j, Q j) < (∑ j, U j)^2 := by
  have pos : 0 < (c:ℝ)*G*a*W*R := by positivity
  linarith only [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) d),moment,hit,pos]

theorem singleton_triangle_floor (h : 2*(1:ℝ) < θ*3) (upper : θ ≤ 1/2) : False := by
  linarith

end
end Erdos287.Scheme19Sparse
