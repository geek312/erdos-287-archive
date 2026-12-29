import Erdos287PrimeTheory.Pure47Characters
import Erdos287PrimeTheory.DirectionOne.Large

/-! Masked triangular large-sieve estimate for rough ordered triprimes. -/
open Finset Filter OAI.LargePrimeGaps Erdos287PrimeTheory.Chen
open scoped Classical Topology
namespace Erdos287PrimeTheory.Pure47
noncomputable section

namespace Triangular
open Erdos287PrimeTheory.Chen.Large

private def prod (v : ℕ × ℕ) := v.1*v.2
private def products (N : ℕ) := (rows N).image prod
private def row (N n : ℕ) : ℕ × ℕ :=
  if h : ∃ v ∈ rows N, prod v=n then Classical.choose h else (0,0)

private theorem row_of_mem {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ rows N) :
    row N (prod v)=v := by
  have h : ∃ w ∈ rows N, prod w=prod v := ⟨v,hv,rfl⟩
  rw [row,dif_pos h]
  exact row_product_injective N (Classical.choose_spec h).1 hv (Classical.choose_spec h).2

private theorem row_bounds {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ rows N) :
    0 < prod v ∧ prod v ≤ 2*N ∧ v.2 ≤ (2*N-1)/prod v ∧
    rowLower N v.1 v.2 ≤ rowUpper N v.1 v.2 := by
  obtain ⟨_,_,hr,_,hs,_,_,_,hu⟩ := mem_rows.mp hv
  have h : 0 < prod v := Nat.mul_pos hr.pos hs.pos
  have t : prod v*v.2 < 2*N := by simpa [prod,pow_two,Nat.mul_assoc] using hu
  have hh : v.2 ≤ (2*N-1)/prod v := (Nat.le_div_iff_mul_le h).mpr (by rw [mul_comm]; omega)
  have hm : prod v ≤ prod v*v.2 := Nat.le_mul_of_pos_right _ hs.pos
  refine ⟨h,by omega,hh,max_le (by exact (Nat.sub_le ..).trans hh) ?_⟩
  exact Nat.div_le_div_right (by omega)

theorem rough_prime_interval {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ rows N) :
    rowPrimes N v = (Ico (rowLower N v.1 v.2+1) (rowUpper N v.1 v.2+1)).filter Nat.Prime := by
  have hb := row_bounds hv
  have hm : 0 < v.1*v.2 := hb.1
  have one := (mem_rows.mp hv).2.2.2.2.1.one_le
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

private theorem coeff_rows {N T m : ℕ} (hT : ∀ v ∈ rows N, T<v.2) :
    ∀ n, am N m n≠0 → T+1 ≤ n ∧ T < (2*N)/n ∧ lo N n ≤ (2*N)/n+1 ∧ hi N n ≤ (2*N)/n+1 := by
  intro n hn
  have ha : n ∈ products N := by by_contra h; simp [am,h] at hn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  obtain ⟨pos,_,hh,hlo⟩ := row_bounds hv
  have hu : rowUpper N v.1 v.2 ≤ 2*N/prod v := Nat.div_le_div_right (Nat.sub_le ..)
  have ht := hT v hv
  have hs : v.2 ≤ prod v := Nat.le_mul_of_pos_left _ (mem_rows.mp hv).2.2.1.pos
  simp only [lo,hi,row_of_mem hv]
  exact ⟨ht.trans_le hs,ht.trans_le (hh.trans hu),Nat.add_le_add_right (hlo.trans hu) 1,
    Nat.add_le_add_right hu 1⟩

private theorem masked_eq_clipped {N k : ℕ} (hk : 2*N+1 ≤ 2^k) (m : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    rowCharacterSum N m χ = clipped k (am N m) (bv m) (lo N) (hi N) χ := by
  let F (n : ℕ) := am N m n*χ (n:ZMod q)*(primePrefix (hi N n) (bv m) χ-primePrefix (lo N n) (bv m) χ)
  have sub : products N ⊆ Ico 1 (2^k) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨hp,hu,_⟩ := row_bounds hv
    exact mem_Ico.mpr ⟨hp,by omega⟩
  change _ = ∑ n ∈ Ico 1 (2^k), F n
  rw [← sum_subset sub (fun n _ hh => by simp [F,am,hh])]
  unfold products
  have inj : Set.InjOn prod (rows N : Set (ℕ × ℕ)) := row_product_injective N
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
    rw [rough_prime_interval hv,primePrefix,primePrefix,←sum_Ico_eq_sub _ (Nat.add_le_add_right hb 1),sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases htp : t.Prime <;> by_cases htc : t.Coprime m <;> simp [bv,htp,htc]
  · change (if (prod v).Coprime m then _ else _) = _
    simp [F,am,hc]

/-- Primitive mean for the literal clipped triprime sequence, with an arbitrary
cofactor mask fixed throughout the character average. -/
theorem masked_mean (Q N T k m : ℕ) (hk : 2*N+1 ≤ 2^k)
    (hT : ∀ v ∈ rows N, T<v.2) :
    primitiveCharacterMean Q (fun _ χ => ‖rowCharacterSum N m χ‖) ≤
      2*(k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q (2*N) T := by
  simp_rw [masked_eq_clipped hk]
  apply clipped_mean _ _ _ _ hk _ _ _ _ _ _ (coeff_rows hT)
  · intro n; simp [am]; split_ifs <;> simp
  · intro n; simp [bv]; split_ifs <;> simp

end Triangular

private theorem high_weight_le (R Q N m : ℕ) :
    (R:ℝ)*(∑ d ∈ Ioc R Q, primitiveMass N m d/(d.totient:ℝ)) ≤
      primitiveCharacterMean Q (fun _ χ => ‖rowCharacterSum N m χ‖) := by
  have hf : (Icc 1 Q).filter (fun d => R < d) = Ioc R Q := by
    ext d; simp only [mem_filter,mem_Icc,mem_Ioc]; omega
  rw [←hf,sum_filter,sum_Icc_one_eq_sum_fin,mul_sum]
  apply sum_le_sum
  intro q _
  let d := q.val+1
  let P := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive)
  let H := ∑ χ ∈ P, ‖rowCharacterSum N m χ‖
  have hh : 0 ≤ H := sum_nonneg fun _ _ => norm_nonneg _
  have hm : primitiveMass N m d ≤ H := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro χ hχ
    simp only [P,mem_filter,mem_univ,true_and] at hχ ⊢
    exact hχ.1
  change (R:ℝ)*(if R<d then primitiveMass N m d/d.totient else 0) ≤ (d:ℝ)/d.totient*H
  split_ifs with hd
  · calc
      _ ≤ (d:ℝ)*(H/d.totient) := mul_le_mul (by exact_mod_cast hd.le)
        (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _))
        (div_nonneg (primitiveMass_nonneg ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring
  · simpa using mul_nonneg (div_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg d.totient)) hh

private theorem large_doubling (Q N T k m R : ℕ) (hR : 1 ≤ R)
    (hQ : 2*R ≤ Q) (hk : 2*N+1 ≤ 2^k) (hT : ∀ v ∈ rows N, T<v.2)
    (hlog : 1 ≤ Real.log (2*N+1:ℕ)) :
    (∑ d ∈ Ioc R (2*R), primitiveMass N m d/(d.totient:ℝ)) ≤
      2*highConductorBlockBound Q (2*N) T R k := by
  let k2 := (k:ℝ)*((k:ℝ)+1)
  have kp : 0 ≤ k2 := by dsimp [k2]; positivity
  have hh := (high_weight_le R (2*R) N m).trans (Triangular.masked_mean (2*R) N T k m hk hT)
  have rr : 0 < (R:ℝ) := by exact_mod_cast hR
  have db := vaughanBilinearBound_doubling Q (2*N) T R hR hQ
  let C := 4*((2*N:ℕ):ℝ)/(R:ℝ) +
    16*Real.sqrt (conductorHarmonicBound Q)*((2*N:ℕ):ℝ)/Real.sqrt (T+1:ℕ) +
    4*(Q:ℝ)*conductorHarmonicBound Q*Real.sqrt (2*N:ℕ)
  change vaughanBilinearBound (2*R) (2*N) T ≤ (R:ℝ)*C at db
  have cpos : 0 ≤ C := by
    have hH := (conductorHarmonicBound_pos Q).le
    dsimp [C]; positivity
  have hshort : 0 ≤ 2*(Q:ℝ)*vaughanShortBound Q (2*N) T := by
    have hh := vaughanShortBound_nonneg Q (2*N) T
    positivity
  have hc := mul_le_mul_of_nonneg_left db (mul_nonneg (by norm_num : (0:ℝ)≤2) kp)
  have hh' : (∑ d ∈ Ioc R (2*R), primitiveMass N m d/(d.totient:ℝ)) ≤ 2*k2*C := by
    apply (mul_le_mul_iff_right₀ rr).mp
    exact hh.trans (by simpa only [k2,mul_assoc,mul_left_comm,mul_comm] using hc)
  apply hh'.trans
  change 2*k2*C ≤ 2*(2*(Q:ℝ)*vaughanShortBound Q (2*N) T+(k2*Real.log (2*N+1:ℕ))*C)
  have hkc := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right kp hlog) cpos
  linarith only [hkc,hshort]

private theorem large_dyadic (N T k m r n : ℕ) (hk : 2*N+1 ≤ 2^k)
    (hT : ∀ v ∈ rows N, T<v.2) (hlog : 1 ≤ Real.log (2*N+1:ℕ)) :
    (∑ d ∈ Ioc (2^r) (2^(r+n)), primitiveMass N m d/(d.totient:ℝ)) ≤
      (n:ℝ)*(2*highConductorBlockBound (2^(r+n)) (2*N) T (2^r) k) := by
  rw [sum_Ioc_dyadic]
  calc
    _ ≤ ∑ _j ∈ range n, 2*highConductorBlockBound (2^(r+n)) (2*N) T (2^r) k := by
      apply sum_le_sum
      intro j hj
      have jn := mem_range.mp hj
      have hpow : 2^(r+j+1) = 2*2^(r+j) := by rw [pow_succ]; omega
      rw [hpow]
      apply (large_doubling (2^(r+n)) N T k m (2^(r+j)) (one_le_pow₀ (by omega)) ?_ hk hT hlog).trans
      · exact mul_le_mul_of_nonneg_left (highConductorBlockBound_antitone_radius _ _ _ _
          (one_le_pow₀ (by omega)) (pow_le_pow_right₀ (by omega) (by omega))) (by norm_num)
      · rw [←hpow]
        exact pow_le_pow_right₀ (by omega) (by omega)
    _ = _ := by simp

/-- The large-conductor part of the lifted character sum. The cofactor m and the
upper endpoint Q may vary freely throughout the stated range. -/
theorem large_conductors :
    ∀ᶠ N : ℕ in atTop, ∀ (m Q : ℕ),
      (Q:ℝ) ≤ (2*(N:ℝ))^(1/2:ℝ)/(Real.log (2*(N:ℝ)))^14 →
      (∑ d ∈ (Icc 1 Q).filter (fun d : ℕ => (Real.log (2*(N:ℝ)))^15 < d),
        primitiveMass N m d/(d.totient:ℝ)) ≤
          96000*(2*(N:ℝ))/(Real.log (2*(N:ℝ)))^6 := by
  let X (N : ℕ) := 2*N
  have hx : Tendsto (fun N => ((X N):ℝ)) atTop atTop := by
    simpa [X] using (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)
  have hpow := hx.eventually ((isLittleO_log_rpow_rpow_atTop 14 (by norm_num : (0:ℝ)<1/32)).bound zero_lt_one)
  filter_upwards [hpow,(Real.tendsto_log_atTop.comp hx).eventually_ge_atTop 2,
    eventually_ge_atTop (8:ℕ)] with N hpow hL hn
  let x : ℝ := X N
  let L := Real.log x
  change 2≤L at hL
  have hx16 : 16 ≤ X N := by dsimp [X]; omega
  have hx1 : (1:ℝ)<x := by dsimp [x]; exact_mod_cast (show 1<X N by omega)
  have xeq : 2*(N:ℝ)=x := by simp [x,X]
  have x0 : 0 < x := by linarith
  have l0 : 0 < L := by linarith
  have power : L^((4:ℝ)+10) ≤ x^(1/32:ℝ) := by
    change ‖L^(14:ℝ)‖ ≤ 1*‖x^(1/32:ℝ)‖ at hpow
    simpa only [show (4:ℝ)+10=14 by norm_num,Real.norm_eq_abs,abs_of_nonneg
      (Real.rpow_nonneg l0.le _),abs_of_nonneg (Real.rpow_nonneg x0.le _),one_mul] using hpow
  obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hcount,hkL,hT,hTroot⟩ :=
    exists_vaughan_log_parameters (by norm_num : (0:ℝ)<4) hx16 hL power
  have hrow : ∀ v ∈ rows N, T<v.2 := by
    intro v hv
    obtain ⟨_,_,_,_,_,_,hcut,hrs,_⟩ := mem_rows.mp hv
    have lower : x^(3/11:ℝ) < (v.2:ℝ) :=
      (show x^(3/11:ℝ)<(v.1:ℝ) by simpa [xeq] using hcut).trans_le (by exact_mod_cast hrs)
    exact_mod_cast hT.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hx1
      (by norm_num : (1/16:ℝ)<3/11)).trans lower)
  have hlarg : 1 ≤ Real.log (2*N+1:ℕ) := by
    have hle : Real.log x ≤ Real.log (2*N+1:ℕ) := Real.log_le_log x0
      (by dsimp only [x,X]; exact_mod_cast (Nat.le_succ (2*N)))
    linarith
  have hblock := highConductorBlockBound_log_le (by norm_num : (0:ℝ)<4) (show 2≤X N by omega)
    (by change 1≤L; linarith) hPX hP hRlo hkL hT hTroot power
  have cut : ((2^r:ℕ):ℝ) ≤ L^15 := by
    apply hRhi.trans
    change 2*L^((4:ℝ)+10) ≤ L^15
    rw [show (4:ℝ)+10=((14:ℕ):ℝ) by norm_num,Real.rpow_natCast,show L^15=L*L^14 by ring]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  intro m Q hQ
  rw [xeq] at hQ ⊢
  have cover : Q ≤ 2^(r+n) := by
    have h : x^(1/2:ℝ)/L^14 ≤ 2*x^(1/2:ℝ)*L^(-(4:ℝ)-10) := by
      rw [show -(4:ℝ)-10=-((14:ℕ):ℝ) by norm_num,Real.rpow_neg l0.le,Real.rpow_natCast,div_eq_mul_inv]
      nlinarith only [mul_nonneg (Real.rpow_nonneg x0.le (1/2)) (inv_nonneg.mpr (pow_nonneg l0.le 14))]
    exact_mod_cast hQ.trans (h.trans hcover)
  have sub : (Icc 1 Q).filter (fun d : ℕ => L^15 < d) ⊆ Ioc (2^r) (2^(r+n)) := by
    intro d hd
    obtain ⟨hi,hb⟩ := mem_filter.mp hd
    exact mem_Ioc.mpr ⟨by exact_mod_cast cut.trans_lt hb,(mem_Icc.mp hi).2.trans cover⟩
  have fin := large_dyadic N T k m r n hk hrow hlarg
  apply (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => div_nonneg (primitiveMass_nonneg ..)
    (Nat.cast_nonneg d.totient))).trans (fin.trans ?_)
  change _ ≤ 96000*x/L^6
  have cs := mul_le_mul hcount (mul_le_mul_of_nonneg_left hblock (by norm_num : (0:ℝ)≤2))
    (mul_nonneg (by norm_num) (highConductorBlockBound_nonneg ..)) (by change 0 ≤ 6*L; positivity)
  apply cs.trans_eq
  change 6*L*(2*(8000*x*L^(-(4:ℝ)-3))) = 96000*x/L^6
  rw [show -(4:ℝ)-3=-((7:ℕ):ℝ) by norm_num,Real.rpow_neg l0.le,Real.rpow_natCast]
  field_simp [ne_of_gt l0]
  <;> ring

end
end Erdos287PrimeTheory.Pure47



