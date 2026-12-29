import Erdos287PrimeTheory.DirectionOne.LargeBlocks
import Erdos287PrimeTheory.DirectionOne.Characters

/-! Reindex the arithmetic rows by the product of their two sorted primes. -/
open Finset Filter OAI.LargePrimeGaps
open scoped Classical
namespace Erdos287PrimeTheory.Chen.Large
noncomputable section

private def prod (v : ℕ × ℕ) := v.1*v.2
private def products (N : ℕ) := (switchRows N).image prod
private def row (N n : ℕ) : ℕ × ℕ :=
  if h : ∃ v ∈ switchRows N, prod v=n then Classical.choose h else (0,0)

private theorem row_of_mem {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ switchRows N) :
    row N (prod v)=v := by
  have h : ∃ w ∈ switchRows N, prod w=prod v := ⟨v,hv,rfl⟩
  rw [row,dif_pos h]
  exact switch_row_product_injective N (Classical.choose_spec h).1 hv (Classical.choose_spec h).2

private theorem row_bounds {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ switchRows N) :
    0 < prod v ∧ prod v ≤ 2*N ∧ v.2 ≤ (2*N-1)/prod v ∧
    rowLower N v.1 v.2 ≤ rowUpper N v.1 v.2 := by
  obtain ⟨_,_,hr,_,hs,_,_,_,_,_,hu⟩ := mem_switchRows.mp hv
  have h : 0 < prod v := Nat.mul_pos hr.pos hs.pos
  have t : prod v*v.2 < 2*N := by simpa [prod,pow_two,Nat.mul_assoc] using hu
  have hh : v.2 ≤ (2*N-1)/prod v := (Nat.le_div_iff_mul_le h).mpr (by rw [mul_comm]; omega)
  have hm : prod v ≤ prod v*v.2 := Nat.le_mul_of_pos_right _ hs.pos
  refine ⟨h,by omega,hh,max_le (by exact (Nat.sub_le ..).trans hh) ?_⟩
  exact Nat.div_le_div_right (by omega)

theorem rowPrimes_interval {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ switchRows N) :
    rowPrimes N v = (Ico (rowLower N v.1 v.2+1) (rowUpper N v.1 v.2+1)).filter Nat.Prime := by
  have hb := row_bounds hv
  have hm : 0 < v.1*v.2 := hb.1
  have one := (mem_switchRows.mp hv).2.2.2.2.1.one_le
  have npos : 0 < N := by omega
  ext t
  have ht : t ≤ prod v*t := Nat.le_mul_of_pos_left _ hb.1
  simp only [rowPrimes,mem_filter,mem_range,mem_Ico,Nat.succ_le_iff,Nat.lt_succ_iff,rowLower,rowUpper,
    max_lt_iff,Nat.div_lt_iff_lt_mul hm,Nat.le_div_iff_mul_le hm]
  change ((t<2*N ∧ t.Prime ∧ v.2≤t ∧ N≤prod v*t ∧ prod v*t<2*N) ↔
    ((v.2-1<t ∧ N-1<t*prod v) ∧ t*prod v≤2*N-1) ∧ t.Prime)
  rw [mul_comm t]
  constructor
  · rintro ⟨_,hp,hs,hl,hu⟩
    exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,hp⟩
  · rintro ⟨⟨⟨hs,hl⟩,hu⟩,hp⟩
    exact ⟨by omega,hp,by omega,by omega,by omega⟩

private def am (N m a : ℕ) : ℂ := if a ∈ products N ∧ a.Coprime m then 1 else 0
private def bv (m n : ℕ) : ℂ := if n.Prime ∧ n.Coprime m then 1 else 0
private def lo (N n : ℕ) := rowLower N (row N n).1 (row N n).2+1
private def hi (N n : ℕ) := rowUpper N (row N n).1 (row N n).2+1

private theorem coeff_rows {N T m : ℕ} (hT : ∀ v ∈ switchRows N, T<v.2) :
    ∀ n, am N m n≠0 → T+1 ≤ n ∧ T < (2*N)/n ∧ lo N n ≤ (2*N)/n+1 ∧ hi N n ≤ (2*N)/n+1 := by
  intro n hn
  have ha : n ∈ products N := by by_contra h; simp [am,h] at hn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  obtain ⟨pos,_,hh,hlo⟩ := row_bounds hv
  have hu : rowUpper N v.1 v.2 ≤ 2*N/prod v := Nat.div_le_div_right (Nat.sub_le ..)
  have ht := hT v hv
  have hs : v.2 ≤ prod v := Nat.le_mul_of_pos_left _ (mem_switchRows.mp hv).2.2.1.pos
  simp only [lo,hi,row_of_mem hv]
  exact ⟨ht.trans_le hs,ht.trans_le (hh.trans hu),Nat.add_le_add_right (hlo.trans hu) 1,
    Nat.add_le_add_right hu 1⟩

private theorem masked_eq_clipped {N k : ℕ} (hk : 2*N+1 ≤ 2^k) (m : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    maskedSwitchedSum N m χ = clipped k (am N m) (bv m) (lo N) (hi N) χ := by
  let F (n : ℕ) := am N m n*χ (n:ZMod q)*(primePrefix (hi N n) (bv m) χ-primePrefix (lo N n) (bv m) χ)
  have sub : products N ⊆ Ico 1 (2^k) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨hp,hu,_⟩ := row_bounds hv
    exact mem_Ico.mpr ⟨hp,by omega⟩
  change _ = ∑ n ∈ Ico 1 (2^k), F n
  rw [← sum_subset sub (fun n _ hh => by simp [F,am,hh])]
  unfold products
  have inj : Set.InjOn prod (switchRows N : Set (ℕ × ℕ)) := switch_row_product_injective N
  rw [sum_image (fun _ ha _ hb => inj ha hb)]
  apply sum_congr rfl
  intro v hv
  have hm : prod v ∈ products N := mem_image.mpr ⟨v,hv,rfl⟩
  have hb := (row_bounds hv).2.2.2
  by_cases hc : (prod v).Coprime m
  · change (if (prod v).Coprime m then _ else _) = _
    simp only [F,am,hm,true_and,lo,hi,row_of_mem hv]
    rw [if_pos hc,if_pos hc,one_mul]
    apply congrArg (fun z : ℂ => χ ((prod v:ℕ):ZMod q)*z)
    rw [rowPrimes_interval hv,primePrefix,primePrefix,←sum_Ico_eq_sub _ (Nat.add_le_add_right hb 1),sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases htp : t.Prime <;> by_cases htc : t.Coprime m <;> simp [bv,htp,htc]
  · change (if (prod v).Coprime m then _ else _) = _
    simp [F,am,hc]

/-- Primitive mean for the literal clipped triprime sequence, with an arbitrary
cofactor mask fixed throughout the character average. -/
theorem masked_mean (Q N T k m : ℕ) (hk : 2*N+1 ≤ 2^k)
    (hT : ∀ v ∈ switchRows N, T<v.2) :
    primitiveCharacterMean Q (fun _ χ => ‖maskedSwitchedSum N m χ‖) ≤
      2*(k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q (2*N) T := by
  simp_rw [masked_eq_clipped hk]
  apply clipped_mean _ _ _ _ hk _ _ _ _ _ _ (coeff_rows hT)
  · intro n; simp [am]; split_ifs <;> simp
  · intro n; simp [bv]; split_ifs <;> simp

end
end Erdos287PrimeTheory.Chen.Large
