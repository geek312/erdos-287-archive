import Erdos287.Scheme14EntropyComparison

/-!
A finite passage from a count of the parameters of a fixed affine edge
to the entropy criterion, with the size normalization made explicit.
-/
namespace Erdos287.Scheme14Entropy
open Finset Real Filter Scheme14
noncomputable section
set_option maxHeartbeats 1600000

variable {K N M U s k a b : ℕ} {c : ℝ}

/-- The factor 3U in the rescaled count can be absorbed into the
cofactor cost, doubling only the coefficient loss on the log scale. -/
theorem affine_cutoff (hu : 2 ≤ U) (hc : 0 < c) :
    cutoff U K (c/(3*U)) ≤ cutoff U K (c^2) := by
  obtain ⟨l,_,b⟩ := width_bounds hu
  have up : 0 < (U:ℝ) := by exact_mod_cast (show 0 < U by omega)
  have t := log_le_log (by positivity : (0:ℝ)<3*U)
    (by linarith : 3*(U:ℝ) ≤ 12*U)
  have x : 25168240 * width U ≤ cutoff U K (c^2) := le_max_left _ _
  have y : 4 * log (1/c^2) ≤ cutoff U K (c^2) :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [one_div,log_inv,log_pow,Nat.cast_ofNat] at y
  refine max_le x (max_le ((le_max_left _ _).trans (le_max_right _ _)) ?_)
  rw [one_div,log_inv,log_div hc.ne' (by positivity)]
  linarith only [x,y,l,b,t]

/-- Input data for a single selected edge. Both prime values exceed N,
so M ≤ 3UN is sufficient. -/
theorem affine_witness (hc : 0 < c) (up : 0 < U) (hn : 0 < N) (hm : N ≤ M)
    (ht : M ≤ 3*U*N) (hs : 2 ≤ s) (a₁ : k*a = s) (b₁ : (k+1)*b = s)
    (Z : Finset ℕ) (hz : Size K c N Z.card)
    (data : ∀ n ∈ Z, N ≤ n ∧ (a*n+1).Prime ∧ (b*n+1).Prime ∧
      36790*M ≤ 100000*(s*n+k) ∧ s*n+k < M) :
    Witness U K (c/(3*U)) M := by
  have mp := hn.trans_le hm
  have sp : 0 < s := by omega
  let f := fun n : ℕ => s*n+k
  have inc : StrictMono f := fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h sp) k
  refine ⟨Z.image f,?_,?_,?_⟩
  · rw [card_image_of_injective _ inc.injective]
    have growth : loss N ≤ loss M :=
      add_le_add_right (log_le_log (by positivity) (Nat.cast_le.mpr hm)) 1
    have ht' : (M:ℝ) ≤ 3*U*N := by exact_mod_cast ht
    exact calc
      _ ≤ c/(3*U) * (3*U*N) := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = c*N := by field_simp
      _ ≤ _ := hz.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (loss_pos N).le growth _) (Nat.cast_nonneg _))
  · intro z hz hz'
    obtain ⟨n,_,rfl⟩ := mem_image.mp hz
    obtain ⟨m,_,h⟩ := mem_image.mp hz'
    have nm : n < m := inc.lt_iff_lt.mp (by omega)
    have h' := Nat.mul_le_mul_left s nm
    rw [Nat.mul_succ] at h'
    unfold f at h
    omega
  · intro z hz
    obtain ⟨n,hnz,rfl⟩ := mem_image.mp hz
    obtain ⟨lo,p,q,x,y⟩ := data n hnz
    refine ⟨?_,y,a*n+1,b*n+1,p,q,?_,?_,?_,?_⟩
    · have l : (36790:ℝ)*M ≤ 100000*(f n:ℝ) := by exact_mod_cast x
      have hM : 0 < (M:ℝ) := by positivity
      have e := mul_le_mul_of_nonneg_left Real.exp_one_gt_d9.le
        (Nat.cast_nonneg (α:=ℝ) (f n))
      exact (div_lt_iff₀ (exp_pos _)).mpr (by linarith only [e,l,hM])
    · exact ⟨k,by unfold f; rw [mul_comm _ k,mul_add,← mul_assoc,a₁,mul_one]⟩
    · exact ⟨k+1,by unfold f; rw [mul_comm _ (k+1),mul_add,← mul_assoc,b₁,mul_one,← add_assoc]⟩
    · have a₀ : 0 < a := Nat.pos_of_mul_pos_left (a₁.symm ▸ sp : 0 < k*a)
      exact ht.trans_lt (Nat.mul_lt_mul_of_pos_left
        (Nat.lt_succ_of_le (lo.trans (Nat.le_mul_of_pos_left n a₀))) (by positivity))
    · have b₀ : 0 < b := Nat.pos_of_mul_pos_left (b₁.symm ▸ sp : 0 < (k+1)*b)
      exact ht.trans_lt (Nat.mul_lt_mul_of_pos_left
        (Nat.lt_succ_of_le (lo.trans (Nat.le_mul_of_pos_left n b₀))) (by positivity))

/-- Fixed-edge transfer with an explicit coefficient and no B threshold. -/
theorem pack_affine_entropy (hc : 0 < c) (hu : 2 ≤ U) (hn : 0 < N) (hm : N ≤ M)
    (ht : M ≤ 3*U*N) (hs : 2 ≤ s) (a₁ : k*a = s) (b₁ : (k+1)*b = s)
    (Z : Finset ℕ) (hz : Size K c N Z.card)
    (data : ∀ n ∈ Z, N ≤ n ∧ (a*n+1).Prime ∧ (b*n+1).Prime ∧
      36790*M ≤ 100000*(s*n+k) ∧ s*n+k < M)
    (budget_ok : cutoff U K (c^2) ≤ log M) :
    Pack K (c/(6*U)) M := by
  have up : 0 < U := by omega
  have eq : c/(6*U) = c/(3*U)/2 := by ring
  rw [eq]
  exact entropy_cutoff_replacement hu (by positivity)
    ((affine_cutoff hu hc).trans budget_ok) (affine_witness hc up hn hm ht hs a₁ b₁ Z hz data)

end
end Erdos287.Scheme14Entropy
