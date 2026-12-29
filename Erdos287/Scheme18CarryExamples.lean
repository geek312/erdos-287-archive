import Erdos287.Scheme18CarryLayers

namespace Erdos287.Scheme18Global
open Finset Scheme14 Scheme4
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {A : Finset ℕ} {M p q : ℕ}

/-- The top layer can be empty. In the interval above the square root of
half the maximum the singleton cofactor 1 cannot give residue zero. -/
theorem top_layer_empty (hp : p.Prime) (inside : ∀ n ∈ A, 0 < n ∧ n ≤ M)
    (short : M < 2*p^2) (one : mass A = 1) :
    secondLayer A p = ∅ ∧ (∑ j ∈ firstLayer A p, (j:ZMod p)⁻¹) = 0 := by
  have small : M < p^3 := by
    rw [pow_succ']
    exact short.trans_le (Nat.mul_le_mul_right _ hp.two_le)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,_,e⟩ := two_layer_carry hp inside small one
  have empty : secondLayer A p = ∅ := by
    by_contra h
    have uniq (k : ℕ) (hk : k ∈ secondLayer A p) : k = 1 := by
      obtain ⟨l,r⟩ := inside _ ((mem_cofactorSet (pow_pos hp.pos 2)).mp hk)
      have kl := Nat.pos_of_mul_pos_right l
      have kr := Nat.lt_of_mul_lt_mul_right (r.trans_lt short)
      omega
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    have s : secondLayer A p = {1} := by
      ext k
      simp only [mem_singleton]
      exact ⟨uniq k,fun v => (show k=i from v.trans (uniq i hi).symm).symm ▸ hi⟩
    simp [s] at z
  exact ⟨empty,by simpa [empty,mass,residue] using e⟩

/-- The upper layer really can supply a nonzero carry for a unit sum.
This set is only a unit-sum representation and does not satisfy the gap condition. -/
theorem nonzero_carry_example :
    let A := ({2,3,9,18} : Finset ℕ)
    mass A = 1 ∧ secondLayer A 3 = {1,2} ∧ firstLayer A 3 = {1} ∧
    residue 3 (mass (secondLayer A 3) / 3) = 2 := by
  intro A
  have a : mass A = 1 := by norm_num [mass,A]
  have b : secondLayer A 3 = {1,2} := by unfold A;decide
  have c : firstLayer A 3 = {1} := by unfold A;decide
  have u : ∀ n ∈ A, 0 < n ∧ n ≤ 18 := by unfold A;decide
  have k := (two_layer_carry (by decide : Nat.Prime 3) u (by decide) a).2.2
  rw [c,sum_singleton,Nat.cast_one,inv_one] at k
  refine ⟨a,b,c,?_⟩
  norm_num only [Nat.cast_ofNat] at k
  rw [←neg_eq_iff_eq_neg.mpr k]
  decide

end
end Erdos287.Scheme18Global

