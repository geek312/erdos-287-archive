import Erdos287PrimeTheory.DirectionOne.LargeRows

/-! Large-conductor estimate for the masked, clipped affine triprime rows. -/
open Finset Filter OAI.LargePrimeGaps
open scoped Classical Topology
namespace Erdos287PrimeTheory.Chen
noncomputable section

private theorem high_weight_le (R Q N m : ℕ) :
    (R:ℝ)*(∑ d ∈ Ioc R Q, maskedPrimitiveMass N m d/(d.totient:ℝ)) ≤
      primitiveCharacterMean Q (fun _ χ => ‖maskedSwitchedSum N m χ‖) := by
  have hf : (Icc 1 Q).filter (fun d => R < d) = Ioc R Q := by
    ext d; simp only [mem_filter,mem_Icc,mem_Ioc]; omega
  rw [←hf,sum_filter,sum_Icc_one_eq_sum_fin,mul_sum]
  apply sum_le_sum
  intro q _
  let d := q.val+1
  let P := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive)
  let H := ∑ χ ∈ P, ‖maskedSwitchedSum N m χ‖
  have hh : 0 ≤ H := sum_nonneg fun _ _ => norm_nonneg _
  have hm : maskedPrimitiveMass N m d ≤ H := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro χ hχ
    simp only [P,mem_filter,mem_univ,true_and] at hχ ⊢
    exact hχ.1
  change (R:ℝ)*(if R<d then maskedPrimitiveMass N m d/d.totient else 0) ≤ (d:ℝ)/d.totient*H
  split_ifs with hd
  · calc
      _ ≤ (d:ℝ)*(H/d.totient) := mul_le_mul (by exact_mod_cast hd.le)
        (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _))
        (div_nonneg (maskedPrimitiveMass_nonneg ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring
  · simpa using mul_nonneg (div_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg d.totient)) hh

private theorem large_doubling (Q N T k m R : ℕ) (hR : 1 ≤ R)
    (hQ : 2*R ≤ Q) (hk : 2*N+1 ≤ 2^k) (hT : ∀ v ∈ switchRows N, T<v.2)
    (hlog : 1 ≤ Real.log (2*N+1:ℕ)) :
    (∑ d ∈ Ioc R (2*R), maskedPrimitiveMass N m d/(d.totient:ℝ)) ≤
      2*highConductorBlockBound Q (2*N) T R k := by
  let k2 := (k:ℝ)*((k:ℝ)+1)
  have kp : 0 ≤ k2 := by dsimp [k2]; positivity
  have hh := (high_weight_le R (2*R) N m).trans (Large.masked_mean (2*R) N T k m hk hT)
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
  have hh' : (∑ d ∈ Ioc R (2*R), maskedPrimitiveMass N m d/(d.totient:ℝ)) ≤ 2*k2*C := by
    apply (mul_le_mul_iff_right₀ rr).mp
    exact hh.trans (by simpa only [k2,mul_assoc,mul_left_comm,mul_comm] using hc)
  apply hh'.trans
  change 2*k2*C ≤ 2*(2*(Q:ℝ)*vaughanShortBound Q (2*N) T+(k2*Real.log (2*N+1:ℕ))*C)
  have hkc := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right kp hlog) cpos
  linarith only [hkc,hshort]

private theorem large_dyadic (N T k m r n : ℕ) (hk : 2*N+1 ≤ 2^k)
    (hT : ∀ v ∈ switchRows N, T<v.2) (hlog : 1 ≤ Real.log (2*N+1:ℕ)) :
    (∑ d ∈ Ioc (2^r) (2^(r+n)), maskedPrimitiveMass N m d/(d.totient:ℝ)) ≤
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
theorem large_masked_primitive_mean :
    ∀ᶠ N : ℕ in atTop, ∀ (m Q : ℕ),
      (Q:ℝ) ≤ (2*(N:ℝ))^(1/2:ℝ)/(Real.log (2*(N:ℝ)))^14 →
      (∑ d ∈ (Icc 1 Q).filter (fun d : ℕ => (Real.log (2*(N:ℝ)))^15 < d),
        maskedPrimitiveMass N m d/(d.totient:ℝ)) ≤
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
  have hrow : ∀ v ∈ switchRows N, T<v.2 := by
    intro v hv
    have hsc : X N ≤ v.2^3 := (mem_switchRows.mp hv).2.2.2.2.2.2.2.2.2.1
    have hs : x^(1/3:ℝ) ≤ v.2 := by
      rw [one_div,Real.rpow_inv_le_iff_of_pos x0.le (Nat.cast_nonneg _) (by norm_num)]
      rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      dsimp only [x]
      exact_mod_cast hsc
    exact_mod_cast hT.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num : (1/16:ℝ)<1/3)).trans_le hs)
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
  apply (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => div_nonneg (maskedPrimitiveMass_nonneg ..)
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
end Erdos287PrimeTheory.Chen

#print axioms Erdos287PrimeTheory.Chen.large_masked_primitive_mean
