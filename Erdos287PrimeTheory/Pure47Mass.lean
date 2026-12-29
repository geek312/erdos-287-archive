import Erdos287PrimeTheory.Pure47PairMass

/-! Upper bound for the scalar clipped logarithmic-integral mass (one class modulo four). -/
open Filter Finset Real Set MeasureTheory
open scoped Classical Topology Interval
namespace Erdos287PrimeTheory.Pure47
noncomputable section

private theorem clipped_row_compare {N p q : ℕ} (hN : 1<N) {η : ℝ} (hη : 0<η)
    (hL : 3*(1+η)*log 2 ≤ η*log (2*(N:ℝ))) (hpq : (p,q)∈rows N) :
    Chen.clippedLiRow N (p,q) ≤ ((1+η)*N/(2*log (2*(N:ℝ))))*pairWeight (2*(N:ℝ)) (p,q) := by
  let X := 2*(N:ℝ)
  let a := (p:ℝ)*q
  let b := X/a
  let c := (N:ℝ)/a
  let lo := max (q:ℝ) c
  let D := 1-exponent X p-exponent X q
  have hn : 1<(N:ℝ) := by exact_mod_cast hN
  have hX : 1<X := by dsimp [X]; linarith
  have hx : 0<X := by linarith
  have L : 0<log X := log_pos hX
  have ⟨_,_,pr,_,qr,_,_,_,size⟩ := mem_rows.mp hpq
  have pp : 0<(p:ℝ) := by exact_mod_cast pr.pos
  have qq : 0<(q:ℝ) := by exact_mod_cast qr.pos
  have aa : 0<a := mul_pos pp qq
  have cc : 0<c := div_pos (by linarith) aa
  have beq : b=2*c := by dsimp [b,c,X]; ring
  have lo_b : lo≤b := by
    apply max_le
    · apply (le_div_iff₀ aa).mpr
      have ht : (p:ℝ)*q^2 < X := by dsimp [X]; exact_mod_cast size
      dsimp [a]; linarith only [ht]
    · rw [beq]; linarith
  have ⟨_,hu,_,hv⟩ := row_exponents hX hpq
  have Dlow : 1/3≤D := by dsimp [D,X]; linarith
  have Dpos : 0<D := by linarith
  have logb : log b = log X*D := by
    rw [show log b = log X-(log p+log q) by
      dsimp [b,a]; rw [log_div hx.ne' (mul_pos pp qq).ne',log_mul pp.ne' qq.ne'] ]
    dsimp [D,exponent]
    field_simp [L.ne']
    ring
  have logc : log c = log b-log 2 := by rw [beq,log_mul (by norm_num) cc.ne']; ring
  have hcomp : log X*D ≤ (1+η)*log c := by
    rw [logc,logb]
    have h := mul_le_mul_of_nonneg_right Dlow (mul_nonneg hη.le L.le)
    change 3*(1+η)*log 2 ≤ η*log X at hL
    nlinarith only [h,hL]
  have cpos : 0<log c := pos_of_mul_pos_right ((mul_pos L Dpos).trans_le hcomp) (by linarith)
  let C := (1+η)/(log X*D)
  have hC : 0≤C := div_nonneg (by linarith) (mul_pos L Dpos).le
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a:=lo) (b:=b)
    (f:=fun u => 1/log u) (C:=C) (by
      intro u hu
      rw [uIoc_of_le lo_b] at hu
      have lc := log_le_log cc ((le_max_right ..).trans hu.1.le)
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (cpos.trans_le lc))]
      exact (one_div_le_one_div_of_le cpos lc).trans
        ((div_le_div_iff₀ cpos (mul_pos L Dpos)).mpr (by simpa using hcomp)))
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr lo_b)] at bound
  have lng : b-lo ≤ c := by rw [beq]; linarith only [le_max_right (q:ℝ) c]
  change (∫ u in lo..b, 1/log u)/2 ≤ _
  calc
    _ ≤ (C*c)/2 := div_le_div_of_nonneg_right
      ((le_abs_self _).trans (bound.trans (mul_le_mul_of_nonneg_left lng hC))) (by norm_num)
    _ = _ := by
      dsimp [C,c,D,a,pairWeight,innerWeight,X]
      simp only [div_eq_mul_inv,mul_inv]
      ring

/-- The dyadic main mass, already divided by two for the residue class modulo four. -/
theorem eventual_mod4_li_mass (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ rows N, Chen.clippedLiRow N q)*log N/N ≤
      ParameterizedChen.tripleVolume (1/4)/2+ε := by
  let J := ParameterizedChen.tripleVolume (1/4)
  have Lc : ContinuousAt (fun d : ℝ => (1+d)*(J+d)/2) 0 := by fun_prop
  have hlim : ∀ᶠ d : ℝ in 𝓝[>] 0, (1+d)*(J+d)/2 < J/2+ε :=
    (Lc.tendsto.eventually (gt_mem_nhds (by simpa using hε : (1+0)*(J+0)/2 < J/2+ε))).filter_mono
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d := self_mem_nhdsWithin
  obtain ⟨d,hd,hbound⟩ := (hpos.and hlim).exists
  have H : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have Hlog := ((tendsto_log_atTop.comp H).const_mul_atTop hd).eventually_ge_atTop (3*(1+d)*log 2)
  filter_upwards [Hlog,eventually_pairWeight d hd,eventually_gt_atTop (1:ℕ)] with N hl hp hN
  let X := 2*(N:ℝ)
  have Npos : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hNr : (1:ℝ)<N := by exact_mod_cast hN
  have L : 0<log X := log_pos (by dsimp [X]; linarith)
  have LN : 0≤log N := log_nonneg (by exact_mod_cast hN.le)
  have logle : log (N:ℝ) ≤ log X := log_le_log Npos (by dsimp [X]; linarith)
  have cpos : 0≤(1+d)*N/(2*log X) := by positivity
  have hraw : (∑ q ∈ rows N, Chen.clippedLiRow N q) ≤ (1+d)*N/(2*log X)*(J+d) := calc
    _ ≤ ∑ q ∈ rows N, ((1+d)*N/(2*log X))*pairWeight X q := by
      apply sum_le_sum
      rintro ⟨p,q⟩ h
      exact clipped_row_compare hN hd hl h
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hp cpos
  have jpos : 0≤J+d := by dsimp [J]; linarith [ParameterizedChen.tripleVolume_enclosure.1]
  apply le_trans _ hbound.le
  apply (div_le_iff₀ Npos).mpr
  calc
    _ ≤ ((1+d)*N/(2*log X)*(J+d))*log N := mul_le_mul_of_nonneg_right hraw LN
    _ ≤ ((1+d)*N/(2*log X)*(J+d))*log X := mul_le_mul_of_nonneg_left logle (mul_nonneg cpos jpos)
    _ = _ := by field_simp [L.ne']

end
end Erdos287PrimeTheory.Pure47

#print axioms Erdos287PrimeTheory.Pure47.eventual_mod4_li_mass
