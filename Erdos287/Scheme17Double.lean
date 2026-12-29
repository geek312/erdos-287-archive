import Erdos287.Scheme17DoubleShared

/-! The two orientations after splitting a shared divisor. -/
namespace Erdos287.Scheme17Double
open Finset Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

abbrev Triple := ℕ × ℕ × ℕ

theorem shared_both {q S A b J M W V D : ℕ}
    (qp : 0 < q) (sp : 0 < S) (dp : 0 < D)
    (longRoom : q*(2*S)*(2*S) ≤ J) (shortRoom : q*(2*S) ≤ V)
    (E : ℕ → Finset Triple)
    (sub : ∀ s ∈ Ioc S (2*S), E s ⊆ range J ×ˢ (range V ×ˢ range V))
    (event : ∀ s ∈ Ioc S (2*S), ∀ z ∈ E s, ∃ g v w : ℕ,
      D^2 < s.gcd (v*w) ∧ Row q s A b (g*v) (M+z.1) (W+z.2.1) ∧
        Row q s A b (g*w) (M+z.1) (W+z.2.2)) :
    (∑ s ∈ Ioc S (2*S), ((E s).card:ℝ)) ≤ 16*J*V^2 / ((q:ℝ)^2*S*D) := by
  let T := fun i d s => (range J ×ˢ range V).filter fun z =>
    ∃ r u : ℕ, d ∣ r ∧ Row q s A b r (M+z.1) (W+i) ∧ Row q s A b u (M+z.1) (W+z.2)
  let left := fun (i : ℕ) (z : ℕ × ℕ) => (z.1,i,z.2)
  let right := fun (i : ℕ) (z : ℕ × ℕ) => (z.1,z.2,i)
  let B := fun i d s => ((T i d s).image (left i)) ∪ ((T i d s).image (right i))
  let U := (range V).biUnion fun i => (Ioc D (2*S)).biUnion fun d =>
    (band S d).biUnion fun s => (B i d s).image (fun z => (s,z))
  let R := (Ioc S (2*S)).sigma E
  have inj : Set.InjOn (fun z : Σ _ : ℕ, Triple => (z.1,z.2)) R := by
    rintro ⟨a,x⟩ _ ⟨b,y⟩ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  have inc : R.image (fun z : Σ _ : ℕ, Triple => (z.1,z.2)) ⊆ U := by
    intro p hp
    obtain ⟨⟨s,j,i,k⟩,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,hz⟩ := mem_sigma.mp hr
    obtain ⟨hj,hik⟩ := mem_product.mp (sub s hs hz)
    obtain ⟨hi,hk⟩ := mem_product.mp hik
    obtain ⟨g,v,w,high,a,b'⟩ := event s hs _ hz
    rcases split_shared_divisor (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) high with
      ⟨d,lo,ds,dv⟩|⟨d,lo,ds,dw⟩
    · have up := (Nat.le_of_dvd (sp.trans (mem_Ioc.mp hs).1) ds).trans (mem_Ioc.mp hs).2
      refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨lo,up⟩,
        mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨hs,ds⟩,mem_image.mpr ⟨(j,i,k),
          mem_union_left _ (mem_image.mpr ⟨(j,k),?_,rfl⟩),rfl⟩⟩⟩⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hj,hk⟩,_,_,dvd_mul_of_dvd_right dv g,a,b'⟩
    have up := (Nat.le_of_dvd (sp.trans (mem_Ioc.mp hs).1) ds).trans (mem_Ioc.mp hs).2
    refine mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨lo,up⟩,
      mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨hs,ds⟩,mem_image.mpr ⟨(j,i,k),
        mem_union_right _ (mem_image.mpr ⟨(j,i),?_,rfl⟩),rfl⟩⟩⟩⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,_,_,dvd_mul_of_dvd_right dw g,b',a⟩
  have core : R.card ≤ ∑ i ∈ range V, ∑ d ∈ Ioc D (2*S), ∑ s ∈ band S d,
      2*(T i d s).card := by
    rw [← card_image_of_injOn inj]
    apply le_trans ((card_le_card inc).trans card_biUnion_le)
    apply sum_le_sum
    intro i _
    apply le_trans card_biUnion_le
    apply sum_le_sum
    intro d _
    apply le_trans card_biUnion_le
    apply sum_le_sum
    intro s _
    rw [two_mul]
    exact card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  unfold R at core
  rw [card_sigma] at core
  have f := Nat.cast_le (α:=ℝ) |>.mpr core
  push_cast at f
  apply f.trans
  apply le_trans (b:= ∑ _ ∈ range V, 2*(8*J*V / ((q:ℝ)^2*S*D)))
  · apply sum_le_sum
    intro i _
    simp only [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact shared_actual (A:=A) (b:=b) (n:=W+i) (M:=M) (W:=W) qp sp dp longRoom
      shortRoom (T i) (fun _ _ _ _ => filter_subset _ _) (fun _ _ _ _ _ hz => (mem_filter.mp hz).2)
  rw [sum_const,nsmul_eq_mul,card_range]
  exact le_of_eq (by ring)


theorem large_gcd_all {q S A b J M W V D : ℕ}
    (qp : 0 < q) (sp : 0 < S) (dp : 0 < D) (vj : V ≤ J)
    (E : ℕ → ℕ → Finset (ℕ × ℕ))
    (sub : ∀ s ∈ Ioc S (2*S), ∀ i ∈ range V, E s i ⊆ range J ×ˢ range V)
    (event : ∀ s ∈ Ioc S (2*S), ∀ i ∈ range V, ∀ z ∈ E s i, z.2 ≠ i ∧
      ∃ r u : ℕ, D < r.gcd u ∧ Row q s A b r (M+z.1) (W+i) ∧
        Row q s A b u (M+z.1) (W+z.2)) :
    (∑ s ∈ Ioc S (2*S), ∑ i ∈ range V, ((E s i).card:ℝ)) ≤
      4*J*V^2 / ((q:ℝ)^2*S*D) := by
  apply le_trans (b:= ∑ _ ∈ Ioc S (2*S), ∑ _ ∈ range V, 4*J*V / ((q:ℝ)*S)^2 / D)
  · apply sum_le_sum
    intro s hs
    have u := (mem_Ioc.mp hs).1
    apply sum_le_sum
    intro i hi
    apply (large_gcd_tail qp (sp.trans u) dp vj (mem_range.mp hi)
      (E s i) (sub s hs i hi) (event s hs i hi)).trans
    gcongr
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range,Nat.card_Ioc,
    show 2*S-S=S by omega]
  exact le_of_eq (by field_simp)

theorem weighted_shared_zero (C : ℕ) {D S R : ℕ} (dp : 0 < D) (dt : D ≤ 2*S) (rp : 0 < R) :
    (∑ d ∈ Ioc D (2*S), ∑ _s ∈ band S d,
      ∑ k ∈ Icc 1 (R/d), ((d*k).divisors.card:ℝ)^C/(d*k:ℕ)) ≤
    2*S*(1+Real.log R)^(2^C:ℕ)*(1+Real.log (2*S:ℕ))^(2^C:ℕ)/D := by
  let L := (1+Real.log R)^(2^C:ℕ)
  have lp : 0 ≤ L := pow_nonneg (add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast rp))) _
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (comparison_tail C dp dt)
    (show 0 ≤ 2*(S:ℝ)*L by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have p := dp.trans (mem_Ioc.mp hd).1
  rw [sum_const,nsmul_eq_mul]
  have u : (∑ k ∈ Icc 1 (R/d), ((d*k).divisors.card:ℝ)^C/(d*k:ℕ)) ≤
      ((d.divisors.card:ℝ)^C/d)*L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Erdos287.Scheme16Div.harmonic C R rp)
      (by positivity))
    rw [mul_sum]
    have small : Icc 1 (R/d) ⊆ Icc 1 R := Icc_subset_Icc le_rfl (Nat.div_le_self _ _)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg small (by intros;positivity))
    apply sum_le_sum
    intro k _
    rw [div_mul_div_comm,← mul_pow,Nat.cast_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Erdos287.Scheme16Div.card_mul_real d k) C) (by positivity)
  refine le_trans (mul_le_mul (band_card p) u (by positivity) (by positivity)) ?_
  unfold L
  exact le_of_eq (by field_simp)

end
end Erdos287.Scheme17Double
