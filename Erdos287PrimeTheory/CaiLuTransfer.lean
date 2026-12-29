import Erdos287PrimeTheory.SwitchedLi
import Erdos287PrimeTheory.SwitchedAsymptotic
import Erdos287PrimeTheory.SwitchedCoprimality

/-! The prime mean-value estimate, stated at integer endpoints using
the actual clipped prime rows and reduced classes modulo 4j. -/
open Finset Filter Real Asymptotics OAI.LargePrimeGaps Erdos287PrimeTheory.RoughSieve
open scoped Classical Topology
namespace Erdos287PrimeTheory.Chen
noncomputable section

def oddSwitchModuli (b N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun j => Odd j ∧ (j:ℝ) < caiLuLevel b N

/-- The specialization of Cai--Lu, Lemma 3 and its endpoint remark, used in
the manuscript. Its proof on these rows is given in DirectionOne.Assembly. -/
def CaiLuDyadicMean : Prop := ∃ b : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
  (∑ j ∈ oddSwitchModuli b N,
    |(switchAP N j:ℝ)-coprimeRowModel (switchRows N) (clippedLiRow N) j|) ≤
      ε*((N:ℝ)/(Real.log N)^2)

private theorem prime_reciprocal {r : ℕ} (hr : r.Prime) {W : ℝ} (hw : 0 < W)
    (hWr : W ≤ r) : 1/(r.totient:ℝ) ≤ 2/W := by
  have eq : (r.totient:ℝ) = (r:ℝ)-1 := by rw [Nat.totient_prime hr,Nat.cast_sub hr.one_le,Nat.cast_one]
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
  rw [eq]
  apply (div_le_div_iff₀ (by linarith) hw).mpr
  linarith

private theorem row_saving {N : ℕ} (hn : 1 ≤ N) {a : ℕ × ℕ} (ha : a ∈ switchRows N) :
    1/(a.1.totient:ℝ)+1/(a.2.totient:ℝ) ≤ 4/(N:ℝ)^(1/10:ℝ) := by
  obtain ⟨r,s⟩ := a
  obtain ⟨_,_,hr,_,hs,_,hrs,hpow,_,_,_⟩ := mem_switchRows.mp ha
  let W := (N:ℝ)^(1/10:ℝ)
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have wp : 0 < W := Real.rpow_pos_of_pos np _
  have Wle : W ≤ (r:ℝ) := by
    dsimp [W]
    rw [one_div,Real.rpow_inv_le_iff_of_pos np.le (Nat.cast_nonneg r) (by norm_num),Real.rpow_ofNat]
    exact_mod_cast (show N≤r^10 by omega)
  have other : W ≤ (s:ℝ) := Wle.trans (by exact_mod_cast hrs)
  exact (add_le_add (prime_reciprocal hr wp Wle) (prime_reciprocal hs wp other)).trans_eq (by ring)

private theorem coprimality_cost (b : ℕ) {K : ℝ} (hK : 0 < K)
    (hB : ∀ᶠ N : ℕ in atTop, clippedLiMass N ≤ K*N) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, switchedRemainder N (caiLuLevel b N) (clippedLiMass N) ≤
      (∑ j ∈ oddSwitchModuli b N,
        |(switchAP N j:ℝ)-coprimeRowModel (switchRows N) (clippedLiRow N) j|) +
         ε*((N:ℝ)/(Real.log N)^2) := by
  have tiny := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ)<1/10)).bound
    (show 0 < ε/(16*K) by positivity)
  have lnN := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hB,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually tiny,
      lnN.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N mass small lpos hn
  change 1 ≤ Real.log (N:ℝ) at lpos
  let S := (RoughSieve.primorial (switchedCutoff N)).divisors.filter (fun d : ℕ => (d:ℝ)<caiLuLevel b N)
  let W := (N:ℝ)^(1/10:ℝ)
  let L := Real.log N
  have npos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have wp : 0 < W := Real.rpow_pos_of_pos npos _
  have lp : 0 < L := by dsimp [L]; linarith
  have pow : L^4 ≤ ε/(16*K)*W := by
    simpa [L,W,Real.norm_eq_abs,abs_of_nonneg lp.le,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
      abs_of_nonneg (show 0 ≤ (Real.log N)^4 by positivity)] using small
  have hlo : 1 ≤ Real.log (2*(N:ℝ)) := lpos.trans (Real.log_le_log npos (by linarith))
  have bound : caiLuLevel b N ≤ N := by
    unfold caiLuLevel
    apply (div_le_iff₀ (by positivity)).mpr
    have X : (1:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (show 1≤2*N by omega)
    have rt := Real.rpow_le_rpow_of_exponent_le X (by norm_num : (1/2:ℝ)≤1)
    rw [Real.rpow_one] at rt
    have h := one_le_pow₀ hlo (n:=b)
    nlinarith only [rt,npos,mul_nonneg npos.le (sub_nonneg.mpr h)]
  have subset : S ⊆ oddSwitchModuli b N := by
    intro j hj
    obtain ⟨hm,hd⟩ := mem_filter.mp hj
    have hjp := Odd.of_dvd_nat (odd_primorial _) (Nat.mem_divisors.mp hm).1
    have jpos : 1 ≤ j := by obtain ⟨k,hk⟩ := hjp; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨jpos,by exact_mod_cast (hd.trans_le bound).le⟩,hjp,hd⟩
  have subI : S ⊆ Icc 1 N := fun _ hj => (mem_filter.mp (subset hj)).1
  have Hpos : 0 ≤ (harmonic N:ℝ) := by exact_mod_cast (harmonic_pos (n:=N) (by omega)).le
  have Hbound := harmonic_le_twice_log (le_rfl (a:=N)) lpos
  have rows := switched_discrepancy_split N S subI (switchRows N) (clippedLiRow N) (fun j => (switchAP N j:ℝ))
    (fun a ha => ⟨(mem_switchRows.mp ha).2.2.1,(mem_switchRows.mp ha).2.2.2.2.1⟩)
    (fun a ha => clippedLiRow_nonneg ha)
  apply rows.trans
  apply add_le_add (sum_le_sum_of_subset_of_nonneg subset (fun j _ _ => abs_nonneg _))
  have part : (∑ a ∈ switchRows N, clippedLiRow N a*(1/(a.1.totient:ℝ)+1/(a.2.totient:ℝ))) ≤
      clippedLiMass N*(4/W) := by
    unfold clippedLiMass
    rw [sum_mul]
    exact sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (row_saving (by omega) ha) (clippedLiRow_nonneg ha))
  have approx := mul_le_mul (part.trans (mul_le_mul_of_nonneg_right mass (by positivity)))
    (sq_le_sq' (by linarith : -(2*Real.log N) ≤ (harmonic N:ℝ)) Hbound)
    (sq_nonneg _) (by positivity : 0 ≤ K*N*(4/W))
  apply approx.trans
  change K*N*(4/W)*(2*L)^2 ≤ ε*((N:ℝ)/L^2)
  have h := (le_div_iff₀ (show 0<16*K by positivity)).mp
    (show L^4 ≤ ε*W/(16*K) by linarith only [pow, show ε/(16*K)*W=ε*W/(16*K) by ring])
  field_simp [wp.ne',lp.ne']
  nlinarith only [h,mul_le_mul_of_nonneg_right h npos.le]

theorem switched_upper_of_caiLu_mean (mean : CaiLuDyadicMean) : SwitchedTripleUpper := by
  have mass := eventually_clippedLiMass
  obtain ⟨b,dist⟩ := mean
  let K := |switchedCoefficient/4|+2
  have kp : 0<K := by dsimp [K]; positivity
  have cap : ∀ᶠ N : ℕ in atTop, clippedLiMass N ≤ K*N := by
    have lnN := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [mass 1 (by norm_num),lnN.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with N h hl hn
    have npos : 0<(N:ℝ) := by exact_mod_cast hn
    have raw := (div_le_iff₀ npos).mp h
    have k : switchedCoefficient/4+1 ≤ K := by dsimp [K]; linarith only [le_abs_self (switchedCoefficient/4)]
    exact (le_mul_of_one_le_right (clippedLiMass_nonneg N) hl).trans
      (raw.trans (mul_le_mul_of_nonneg_right k npos.le))
  apply switched_upper_of_caiLu_rows b (clippedLiMass) (Eventually.of_forall clippedLiMass_nonneg) mass
  intro ε he
  have hp : 0<ε/2 := by positivity
  filter_upwards [coprimality_cost b kp cap hp,dist (ε/2) hp] with N a d
  linarith only [a,d]

/-- Chen's quantitative dyadic conclusion from the cited prime mean-value theorem. -/
theorem dyadic_chen_of_caiLu_mean (mean : CaiLuDyadicMean) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (13/500:ℝ)*N/(Real.log N)^2 ≤
      ((((Ioc (N/2) N).filter fun q =>
        q.Prime ∧ (2*q-1).primeFactorsList.length ≤ 2 ∧
        ∀ r : ℕ, r.Prime → r ∣ 2*q-1 → (2*(N:ℝ))^(1/10:ℝ) ≤ r)).card : ℝ) :=
  dyadic_chen_erdos287_of_switched_upper (switched_upper_of_caiLu_mean mean)

end
end Erdos287PrimeTheory.Chen