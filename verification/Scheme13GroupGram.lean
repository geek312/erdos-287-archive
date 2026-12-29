import verification.Scheme13CommonTest
import verification.Scheme13SimplexUpper

/-! A quantitative constraint for the unweighted grouped moment test.
Every site is used once. The function need not be symmetric. -/
namespace Erdos287.Scheme13GroupGram
open Finset Real Erdos287GapTheory.Maynard.Cube
open Scheme13BoxInner Scheme13RowGram Scheme13SimplexUpper
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {G d m K : ℕ} {b δ : ℝ} {f : V K → ℝ}

def hits (δ : ℝ) (f : V K → ℝ) := ∑ i, dot δ f (op δ i f)

def off (δ : ℝ) (f : V K → ℝ) (z : (Fin G × Fin m) ≃ Fin K) :=
  ∑ g, pairs δ f (fun i => z (g,i)) (fun _ => 1)

def Pass (d : ℕ) (δ b : ℝ) (f : V K → ℝ) (z : (Fin G × Fin m) ≃ Fin K) :=
  d * dot δ f f * (hits δ f + 2/b * off δ f z) < (hits δ f)^2

theorem total_eq (z : (Fin G × Fin m) ≃ Fin K) :
    hits δ f = ∑ g, single δ f (fun i => z (g,i)) (fun _ => 1) := by
  have h := Equiv.sum_comp z (fun i => dot δ f (op δ i f))
  simpa only [hits,single,one_mul,Fintype.sum_prod_type] using h.symm

theorem sq_bound {u : Fin G → ℝ} : (∑ g, u g)^2 ≤ G * ∑ g, (u g)^2 := by
  simpa only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin G => (1:ℝ)) u

theorem block (z : (Fin G × Fin m) ≃ Fin K) (hd : 0 ≤ δ) (hf : Continuous f)
    (hi : 0 < dot δ f f) : (hits δ f)^2 ≤ G * (dot δ f f * (δ*hits δ f + off δ f z)) := by
  rw [total_eq z,off,mul_sum,← sum_add_distrib,mul_sum]
  refine sq_bound.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => ?_) (Nat.cast_nonneg G))
  simpa only [single,squares,one_pow,one_mul] using
    gram (fun i => z (g,i)) (fun _ => 1) hd hf hi

theorem hits_nn (hd : 0 < δ) (hf : Continuous f) : 0 ≤ hits δ f := by
  refine sum_nonneg fun i _ => nonneg_of_mul_nonneg_right ?_ hd
  rw [← diagonal hd.le i hf]
  exact pos _ _

theorem margin {I U Q D N : ℝ} (hI : 0 < I) (hU : 0 ≤ U) (hD : 0 < D)
    (hN : 0 < N) (hd : 0 < δ) (hb : 2*δ ≤ b)
    (bound : U^2 ≤ N*(I*(δ*U+Q))) (test : D*I*(U+2/b*Q) < U^2) :
    0 < b*N-2*D ∧ D*N*(b-2*δ)*I < (b*N-2*D)*U := by
  have bp : 0 < b := by linarith
  have t := mul_lt_mul_of_pos_left test (mul_pos bp hN)
  have e : b*N*(D*I*(U+2/b*Q)) = b*N*D*I*U+2*D*N*I*Q := by field_simp
  rw [e] at t
  have a : D*N*(b-2*δ)*I < (b*N-2*D)*U := by
    apply lt_of_mul_lt_mul_right _ hU
    linarith only [t,mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*D by positivity)]
  have p : 0 ≤ D*N*(b-2*δ)*I := mul_nonneg
    (mul_nonneg (mul_pos hD hN).le (sub_nonneg.mpr hb)) hI.le
  exact ⟨pos_of_mul_pos_left (p.trans_lt a) hU,a⟩

theorem relax {I U D N θ : ℝ} (hI : 0 < I) (hD : 0 < D) (hN : 0 < N)
    (hs : δ*N ≤ D) (ht : b ≤ θ) (p : 0 < b*N-2*D)
    (l : D*N*(b-2*δ)*I < (b*N-2*D)*U) :
    0 < θ*N-2*D ∧ D*N*(θ-2*δ)*I < (θ*N-2*D)*U := by
  have q : D*I < U := by
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [l,mul_le_mul_of_nonneg_right hs (show 0 ≤ D*I by positivity)]
  exact ⟨by linarith only [p,mul_le_mul_of_nonneg_right ht hN.le],
    by linarith only [l,mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) hN.le) (sub_nonneg.mpr q.le)]⟩

theorem dimension {θ D : ℝ} (z : (Fin G × Fin m) ≃ Fin K) (hk : 2 ≤ K)
    (hg : 0 < G) (hd : 0 < d) (hδ : 0 < δ) (hb : 2*δ ≤ b) (ht : b ≤ θ)
    (hD : D*δ ≤ 1) (hs : δ*G ≤ d) (hf : Continuous f)
    (zero : Vanish δ f) (hi : 0 < dot δ f f) (pass : Pass d δ b f z) :
    2*(d:ℝ) < θ*G ∧ d*(G:ℝ)*(θ*D-2) < (θ*G-2*d)*(log K+1) := by
  have dp : 0 < (d:ℝ) := by positivity
  have gp : 0 < (G:ℝ) := by positivity
  obtain ⟨p,v⟩ := margin hi (hits_nn hδ hf) dp gp hδ hb (block z hδ.le hf hi) pass
  obtain ⟨q,l⟩ := relax hi dp gp hs ht p v
  refine ⟨sub_pos.mp q,?_⟩
  have b₁ := log_form hk hδ zero hf
  change hits δ f ≤ _ at b₁
  have z₁ := l.trans_le (mul_le_mul_of_nonneg_left b₁ q.le)
  have mp : 0 < δ*dot δ f f := mul_pos hδ hi
  have t : 0 < θ := by linarith
  have h₂ := mul_le_mul_of_nonneg_right hD (show 0 ≤ (d:ℝ)*G*θ*dot δ f f by positivity)
  apply lt_of_mul_lt_mul_right _ mp.le
  linarith only [h₂,z₁]

end
end Erdos287.Scheme13GroupGram
