import Erdos287.Scheme16HighPrice

namespace Erdos287.Scheme16Greedy
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Completion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {M N d : ℕ} {A P R D : Finset ℕ} {c : ℝ}

theorem mass_lower (h : ∀ n∈P, 0<n ∧ n≤M) :
    (P.card:ℝ) / M ≤ (mass P:ℝ) := by
  rw [cast_mass]
  calc
    _ = ∑ _n ∈ P, (1:ℝ)/M := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      obtain ⟨l,r⟩ := h n hn
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr l) (Nat.cast_le.mpr r)

theorem mass_upper (mp : 0<M) (h : ∀ n∈P, M<2*n) :
    (mass P:ℝ) ≤ 2*P.card/M := by
  rw [cast_mass]
  calc
    _ ≤ ∑ _n ∈ P, (2:ℝ)/M := by
      apply sum_le_sum
      intro n hn
      have l := h n hn
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (show 0<n by omega)) (Nat.cast_pos.mpr mp),one_mul]
      exact_mod_cast l.le
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm (P.card:ℝ)]

theorem sub_mass (h : D ⊆ A) : (mass (A \ D):ℝ) = (mass A:ℝ) - (mass D:ℝ) := by
  rw [show mass (A \ D) = mass A - mass D from sum_sdiff_eq_sub h,Rat.cast_sub]

/-- The largest subset size below the desired mass gives a remainder
within one summand of the target. -/
theorem reduce (mp : 0<M) (hi : ∀ n ∈ P, M<2*n)
    (s : P ⊆ A) (low : c ≤ (mass A:ℝ)) (enough : (mass A:ℝ)-c ≤ (mass P:ℝ)) :
    ∃ D ⊆ P, c ≤ (mass (A \ D):ℝ) ∧ (mass (A \ D):ℝ) ≤ c+2/M := by
  let S := P.powerset.filter fun D => (mass D:ℝ) ≤ (mass A:ℝ)-c
  have e : ∅ ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simpa [mass] using sub_nonneg.mpr low⟩
  obtain ⟨D,m,most⟩ := exists_max_image S card ⟨∅,e⟩
  obtain ⟨u,g⟩ := mem_filter.mp m
  have h := mem_powerset.mp u
  refine ⟨D,h,?_⟩
  rw [sub_mass (h.trans s)]
  refine ⟨by linarith,?_⟩
  by_cases f : P ⊆ D
  · have eq := Subset.antisymm h f
    rw [eq]
    have v : (0:ℝ) ≤ 2/M := by positivity
    linarith
  obtain ⟨j,hj,dj⟩ := not_subset.mp f
  have l := hi _ hj
  have term : 1/(j:ℝ) ≤ 2/M := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (show 0<j by omega)) (Nat.cast_pos.mpr mp),one_mul]
    exact_mod_cast l.le
  by_contra! small
  have larger : insert j D ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj h),?_⟩
    rw [cast_mass,sum_insert dj,← cast_mass]
    linarith
  have := most _ larger
  rw [card_insert_of_notMem dj] at this
  omega

theorem keep_den (s : D ⊆ A) (dv : ∀ n ∈ D, n ∣ Nat.lcmUpto N)
    (h : (mass A).den ∣ Nat.lcmUpto N) :
    (mass (A \ D)).den ∣ Nat.lcmUpto N := by
  obtain ⟨m,f⟩ := (grid (Nat.lcmUpto_pos N)).mp h
  obtain ⟨k,g⟩ := (grid (Nat.lcmUpto_pos N)).mp (Scheme16High.mass_grid dv)
  refine (grid (Nat.lcmUpto_pos N)).mpr ⟨m-k,?_⟩
  rw [show mass (A \ D) = mass A - mass D from sum_sdiff_eq_sub s,mul_sub,f,g,Int.cast_sub]

theorem keep_safe (r : ∀ z ∈ R, Safe M A z) (u : ∀ z ∈ D, Even z) (dis : Disjoint R D) :
    ∀ z ∈ R, Safe M (A \ D) z := by
  intro z hz
  obtain ⟨i,left,right,e,l,h⟩ := r z hz
  refine ⟨mem_sdiff.mpr ⟨i,disjoint_left.mp dis hz⟩,mem_sdiff.mpr ⟨left,?_⟩,
    mem_sdiff.mpr ⟨right,?_⟩,e,l,h⟩
  · intro t
    have sz : z-1+1 = z := by omega
    have et : Even (z-1+1) := by rw [sz];exact e
    exact (Nat.even_add_one.mp et) (u _ t)
  · intro t
    exact Nat.even_add_one.mp (u _ t) e

end
end Erdos287.Scheme16Greedy
