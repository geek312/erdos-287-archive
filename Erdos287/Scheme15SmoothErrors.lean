import Erdos287.Scheme15SmoothTuple

/-! Four factors with one fixed multiplier. The loss at either neighbour
is counted on fibres in the last coordinate. For the exceptional values
we remove the multiplier before counting ordered factorizations. -/
namespace Erdos287.Scheme15Pool
open Filter Real Finset Scheme15Neighbor
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

private abbrev Tuple4 := ℕ × ℕ × ℕ × ℕ

private theorem floor_size {u : ℝ} {A : Finset ℕ} (hu : 0≤u)
    (ha : ∀ a ∈ A, 0<a ∧ (a:ℝ)<u) : (A.card:ℝ) ≤ u := by
  have sub : A ⊆ Ioc 0 ⌊u⌋₊ := fun a h =>
    mem_Ioc.mpr ⟨(ha a h).1,Nat.le_floor (ha a h).2.le⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card sub)) ?_
  simpa using Nat.floor_le hu

private theorem side_price {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (F : Finset ℕ) (q : ℕ) (A B : Finset ℕ),
      (∀ n ∈ F, Odd n → Scheme15Neighbor.huge M n) → 0 < q →
      (∀ a ∈ A, 0 < a ∧ (a:ℝ) < (M:ℝ)^((1:ℝ)/4) / q ∧ Even (q*a)) →
      (∀ b ∈ B, 0 < b ∧ (b:ℝ) < (M:ℝ)^((1:ℝ)/4)) →
      ∀ (s : Bool) (S : Finset Tuple4), S ⊆ (A ×ˢ (B ×ˢ (B ×ˢ B))) →
      (∀ z ∈ S, let d := q*z.1*z.2.1*z.2.2.1
                M < 2*(d*z.2.2.2) ∧ d*z.2.2.2 < M ∧ form d z.2.2.2 s ∈ F) →
      (S.card:ℝ) ≤ ε * (M:ℝ) / q := by
  filter_upwards [Scheme15Neighbor.uniform (show 0<ε/2 by positivity),eventually_ge_atTop 4]
    with M ub m
  intro F q A B hf hq ha hb s S hs bad
  let X := (M:ℝ)^((1:ℝ)/4)
  have mp : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have xp : 1 ≤ X := one_le_rpow mp (by norm_num)
  let N := ⌊X⌋₊+1
  have nx : X < N := by simpa [N] using Nat.lt_floor_add_one X
  have nu : (N:ℝ) ≤ 2*X := by
    simp only [N,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans xp),xp]
  have nl : (M:ℝ)^((1:ℝ)/5) ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le mp (by norm_num : (1:ℝ)/5 ≤ 1/4)).trans nx.le
  let T := A ×ˢ (B ×ˢ B)
  let D := fun v : ℕ × ℕ × ℕ => B.filter fun j => (v.1,v.2.1,v.2.2,j) ∈ S
  let V := fun v : ℕ × ℕ × ℕ => (D v).image fun j => (v.1,v.2.1,v.2.2,j)
  have price (v : ℕ × ℕ × ℕ) (hv : v ∈ T) : ((V v).card:ℝ) ≤ ε*X := by
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    rcases v with ⟨a,b,c⟩
    obtain ⟨aa,bc⟩ := mem_product.mp hv
    obtain ⟨bb,cc⟩ := mem_product.mp bc
    let d := q*a*b*c
    have pos : 0<d := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq (ha a aa).1)
      (hb b bb).1) (hb c cc).1
    have info (j : ℕ) (hj : j ∈ D (a,b,c)) :
        M < 2*(d*j) ∧ d*j < M ∧ form d j s ∈ F :=
      bad _ (mem_filter.mp hj).2
    rcases (D (a,b,c)).eq_empty_or_nonempty with h|⟨k,hk⟩
    · rw [h,card_empty,Nat.cast_zero]
      exact mul_nonneg he.le (zero_le_one.trans xp)
    have dm : d ≤ M := (Nat.le_mul_of_pos_right d (hb k (mem_filter.mp hk).1).1).trans
      (info k hk).2.1.le
    refine (ub d N pos dm nl s (D (a,b,c)) ?_ ?_).trans ?_
    · intro j hj
      exact mem_range.mpr (by exact_mod_cast (hb j (mem_filter.mp hj).1).2.trans nx)
    · intro j hj
      obtain ⟨lo,hi,f⟩ := info j hj
      have even : Even (d*j) := (((ha a aa).2.2.mul_right b).mul_right c).mul_right j
      have e := Nat.even_iff.mp even
      refine ⟨?_,?_,hf _ f (Nat.odd_iff.mpr ?_)⟩ <;> unfold form <;> split <;> omega
    linarith only [mul_le_mul_of_nonneg_left nu he.le]
  have sub : S ⊆ T.biUnion V := by
    rintro ⟨a,b,c,j⟩ h
    obtain ⟨aa,bb,cc,jj⟩ := show a∈A ∧ b∈B ∧ c∈B ∧ j∈B by
      simpa only [mem_product] using hs h
    exact mem_biUnion.mpr ⟨(a,b,c),mem_product.mpr ⟨aa,mem_product.mpr ⟨bb,cc⟩⟩,
      mem_image.mpr ⟨j,mem_filter.mpr ⟨jj,h⟩,rfl⟩⟩
  have ba : (A.card:ℝ) ≤ X/q :=
    floor_size (by unfold X; positivity) (fun a h => ⟨(ha a h).1,(ha a h).2.1⟩)
  have bb : (B.card:ℝ) ≤ X := floor_size (zero_le_one.trans xp) hb
  have sz : (T.card:ℝ) ≤ X/q*(X*X) := by
    simp only [T,card_product,Nat.cast_mul]
    gcongr
  have x4 : X^4 = (M:ℝ) := by
    unfold X
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  calc
    _ ≤ ∑ v ∈ T, ((V v).card:ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ T, ε*X := sum_le_sum price
    _ = (T.card:ℝ)*(ε*X) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ X/q*(X*X)*(ε*X) := mul_le_mul_of_nonneg_right sz
      (mul_nonneg he.le (zero_le_one.trans xp))
    _ = ε * (M:ℝ) / q := by rw [← x4];ring

private theorem value_price {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (L : Finset ℕ) (q : ℕ),
      (L.card:ℝ) ≤ (M:ℝ)^((17:ℝ)/20) → 0 < q → (q:ℝ) ≤ (M:ℝ)^((1:ℝ)/10) →
      ∀ S : Finset Tuple4,
      (∀ z ∈ S, let n := q*z.1*z.2.1*z.2.2.1*z.2.2.2
                M < 2*n ∧ n < M ∧ n ∈ L) →
      (S.card:ℝ) ≤ ε * (M:ℝ) / q := by
  have lim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/40)).comp tendsto_natCast_atTop_atTop
  filter_upwards [quadruple_count,lim.eventually_ge_atTop (1/ε),eventually_gt_atTop 0]
    with M quad big m
  intro L q hl hq qu S bad
  have mp : 0 < (M:ℝ) := by positivity
  let R := L.image (fun n => n/q)
  have upper : (R.card:ℝ) ≤ (M:ℝ)^((17:ℝ)/20) :=
    (Nat.cast_le.mpr card_image_le).trans hl
  have info (z : Tuple4) (h : z∈S) :
      0 < z.1*z.2.1*z.2.2.1*z.2.2.2 ∧ z.1*z.2.1*z.2.2.1*z.2.2.2 ≤ M ∧
      z.1*z.2.1*z.2.2.1*z.2.2.2 ∈ R := by
    let n := z.1*z.2.1*z.2.2.1*z.2.2.2
    have v : M<2*(q*n) ∧ q*n<M ∧ q*n∈L := by
      unfold n
      simpa only [mul_assoc] using bad z h
    refine ⟨?_,(Nat.le_mul_of_pos_left n hq).trans v.2.1.le,
      mem_image.mpr ⟨q*n,v.2.2,Nat.mul_div_cancel_left n hq⟩⟩
    change 0<n
    by_contra! h
    have z := v.1
    rw [Nat.eq_zero_of_le_zero h,mul_zero,mul_zero] at z
    omega
  have u := quad R S (fun z h => ⟨(info z h).1,(info z h).2.1⟩) (fun z h => (info z h).2.2)
  change 1/ε ≤ (M:ℝ)^((1:ℝ)/40) at big
  rw [le_div_iff₀ (by positivity : 0<(q:ℝ))]
  calc
    _ ≤ (R.card:ℝ) * (M:ℝ)^((1:ℝ)/40) * q := mul_le_mul_of_nonneg_right u (by positivity)
    _ ≤ (M:ℝ)^((17:ℝ)/20) * (M:ℝ)^((1:ℝ)/40) * (M:ℝ)^((1:ℝ)/10) := by gcongr
    _ = (M:ℝ)^((39:ℝ)/40) := by
      rw [← Real.rpow_add mp,← Real.rpow_add mp];norm_num
    _ ≤ ((M:ℝ)^((1:ℝ)/40)*ε) * (M:ℝ)^((39:ℝ)/40) :=
      le_mul_of_one_le_left (by positivity) ((div_le_iff₀ he).mp big)
    _ = ε * M := by
      rw [mul_comm _ ε,mul_assoc,← Real.rpow_add mp];norm_num

theorem failures {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (F L : Finset ℕ) (q : ℕ) (A B : Finset ℕ),
      (∀ n ∈ F, Odd n → Scheme15Neighbor.huge M n) →
      (L.card:ℝ) ≤ (M:ℝ)^((17:ℝ)/20) → 0 < q → (q:ℝ) ≤ (M:ℝ)^((1:ℝ)/10) →
      (∀ a ∈ A, 0 < a ∧ (a:ℝ) < (M:ℝ)^((1:ℝ)/4) / q ∧ Even (q*a)) →
      (∀ b ∈ B, 0 < b ∧ (b:ℝ) < (M:ℝ)^((1:ℝ)/4)) →
      ∀ S : Finset (ℕ × ℕ × ℕ × ℕ), S ⊆ (A ×ˢ (B ×ˢ (B ×ˢ B))) →
      (∀ z ∈ S, let n := q*z.1*z.2.1*z.2.2.1*z.2.2.2
                M < 2*n ∧ n < M ∧ (n-1∈F ∨ n+1∈F ∨ n∈L)) →
      (S.card:ℝ) ≤ ε * (M:ℝ) / q := by
  have ep : 0<ε/3 := by positivity
  filter_upwards [side_price ep,value_price ep] with M sides vals
  intro F L q A B hf hl hq qu ha hb S sub bad
  let n := fun z : Tuple4 => q*z.1*z.2.1*z.2.2.1*z.2.2.2
  let E := fun s : Bool => S.filter (fun z => form (q*z.1*z.2.1*z.2.2.1) z.2.2.2 s ∈ F)
  let R := S.filter (fun z => n z ∈ L)
  have side (s : Bool) : ((E s).card:ℝ) ≤ ε/3*M/q := by
    refine sides F q A B hf hq ha hb s (E s) ((filter_subset _ _).trans sub) ?_
    intro z hz
    obtain ⟨h,f⟩ := mem_filter.mp hz
    exact ⟨(bad z h).1,(bad z h).2.1,f⟩
  have value : (R.card:ℝ) ≤ ε/3*M/q := by
    refine vals L q hl hq qu R ?_
    intro z hz
    obtain ⟨h,f⟩ := mem_filter.mp hz
    exact ⟨(bad z h).1,(bad z h).2.1,f⟩
  have cover : S ⊆ E false ∪ (E true ∪ R) := by
    intro z hz
    rcases (bad z hz).2.2 with a|b|c
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,a⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,b⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,c⟩))
  have bound : (S.card:ℝ) ≤ (E false).card + (((E true).card:ℝ)+R.card) := by
    exact_mod_cast (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  exact (bound.trans (add_le_add (side false) (add_le_add (side true) value))).trans_eq
    (by ring)

end
end Erdos287.Scheme15Pool
