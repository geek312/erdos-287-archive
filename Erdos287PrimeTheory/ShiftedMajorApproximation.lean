import Erdos287PrimeTheory.Distribution
import Erdos287PrimeTheory.Vendor.MajorPrimeWave
import Erdos287PrimeTheory.ShiftedPairVariance

/-! Uniform prime sums on both dyadic intervals around a reduced rational.
The exponents of the arc width, denominator cutoff, and error are arbitrary. -/

open Filter Finset Real MeasureTheory AddCircle Erdos287MajorArcs
open scoped Topology ComplexConjugate
namespace Erdos287PrimeTheory.ShiftedPairVariance
noncomputable section

private theorem uniform_prime_weight (B A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Set.Icc (Real.sqrt N) (2*(N:ℝ)), ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ (log N)^B → ∀ r < q, r.Coprime q →
      |primeWeight t q r - t/q.totient| ≤ C*N/(log N)^A := by
  obtain ⟨C,hC,h⟩ := prime_distribution_half (1/4) (by norm_num) (by norm_num)
    (A+1) (by omega)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have natTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have small := natTop.eventually ((isLittleO_log_rpow_rpow_atTop (B:ℝ)
    (by norm_num : (0:ℝ)<1/8)).bound (by norm_num : (0:ℝ)<1))
  refine ⟨2*C*2^A,by positivity,?_⟩
  filter_upwards [small,(tendsto_sqrt_atTop.comp natTop).eventually_ge_atTop T,
      (tendsto_log_atTop.comp natTop).eventually_ge_atTop 2,
      eventually_ge_atTop (1:ℕ)] with N hsmall hcut hL hN
  intro t ht q hq hb r hr hc
  change 2 ≤ log N at hL
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp : 0 < log N := by linarith
  have tp := (sqrt_pos.mpr np).trans_le ht.1
  have hub : (log N)^B ≤ (N:ℝ)^(1/8:ℝ) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg lp.le _),
      abs_of_nonneg (Real.rpow_nonneg np.le _), one_mul] using hsmall
  have hlo : (N:ℝ)^(1/8:ℝ) ≤ t^(1/4:ℝ) := by
    have e := rpow_le_rpow (sqrt_nonneg N) ht.1 (by norm_num : (0:ℝ) ≤ 1/4)
    rwa [sqrt_eq_rpow,← rpow_mul np.le,show (1/2:ℝ)*(1/4)=1/8 by norm_num] at e
  let a := fun d : ℕ => if d=q then r else 1%d
  have ok (d : ℕ) (hd : 1 ≤ d) : a d < d ∧ (a d).Coprime d := by
    by_cases hdq : d=q
    · subst d
      simpa [a] using And.intro hr hc
    · by_cases h1 : d = 1
      · subst d; simp [a,hdq]
      · simp [a,hdq,Nat.mod_eq_of_lt (show 1<d by omega),show 1<d by omega]
  have single := (Finset.single_le_sum (f:=fun d : ℕ => |primeWeight t d (a d)-t/d.totient|)
    (fun d _ => abs_nonneg _) (mem_Icc.mpr ⟨hq,Nat.le_floor (hb.trans (hub.trans hlo))⟩)).trans
    (hT t (hcut.trans ht.1) a ok)
  simp only [a,if_pos rfl] at single
  have hl : log N /2 ≤ log t := by
    rw [← log_sqrt np.le]
    exact log_le_log (sqrt_pos.mpr np) ht.1
  have hal : (log N /2)^A ≤ (log t)^(A+1) :=
    (pow_le_pow_left₀ (by positivity) hl A).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  apply single.trans
  calc
    _ ≤ C*(2*N)/(log N /2)^A :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht.2 hC.le) (by positivity) hal
    _ = _ := by rw [div_pow]; field_simp

/-- Logarithmic losses from the number of residues and the total variation
of the phase on a major arc. -/
private theorem phase_budget {C X L d β γ : ℝ} (B A : ℕ)
    (hC : 0 ≤ C) (hX : 0 < X) (hL : 1 ≤ L) (hp : L^(A+2*B) ≤ X)
    (hd : 1 ≤ d) (hq : d ≤ L^B) (hβ : |β| ≤ L^B / X) (hγ : |γ| ≤ 2) :
    (d*(C*X/L^(A+2*B)) + log d) * (2 + |2*Real.pi*(γ*β)| *X) ≤
      ((C+1)*(2+4*Real.pi))*X/L^A := by
  have lp : 0 < L := by linarith
  have poweq : L^(A+2*B) = L^B*L^B*L^A := by
    rw [← pow_add,← pow_add]; congr 1; omega
  have pB := pow_pos lp B
  have pA := pow_pos lp A
  have hs : log d ≤ X/(L^B*L^A) := by
    refine (log_le_sub_one_of_pos (by linarith)).trans ((show d-1 ≤ L^B by linarith).trans ?_)
    apply (le_div_iff₀ (mul_pos pB pA)).mpr
    simpa [poweq,mul_assoc] using hp
  have he : d*(C*X/L^(A+2*B)) + log d ≤ (C+1)*X/(L^B*L^A) := by
    calc
      _ ≤ L^B*(C*X/L^(A+2*B)) + X/(L^B*L^A) :=
        add_le_add (mul_le_mul_of_nonneg_right hq (by positivity)) hs
      _ = _ := by rw [poweq]; field_simp
  have hosc : |2*Real.pi*(γ*β)| *X ≤ 4*Real.pi*L^B := by
    rw [abs_mul,abs_mul γ,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    calc
      _ ≤ 2*Real.pi*(2*(L^B/X))*X := by gcongr
      _ = _ := by field_simp <;> ring
  have osc : 2 + |2*Real.pi*(γ*β)| *X ≤ (2+4*Real.pi)*L^B := by
    nlinarith only [hosc,one_le_pow₀ hL (n:=B)]
  calc
    _ ≤ ((C+1)*X/(L^B*L^A))*((2+4*Real.pi)*L^B) := mul_le_mul he osc (by positivity) (by positivity)
    _ = _ := by field_simp <;> ring

private theorem fourier_wave (k : ℤ) (t : ℝ) :
    (fourier k (t:Circle₁):ℂ) = wave (k:ℝ) t := by
  rw [fourier_coe_apply,wave]
  push_cast
  congr 1
  ring

theorem highSum_eq_primeWave (N : ℕ) (t : ℝ) :
    highSum N (t:Circle₁) = primeWave (Icc N (2*N)) t := by
  change (∑ n ∈ (Icc N (2*N)).filter Nat.Prime, (log n:ℂ) * _) = _
  simp only [fourier_wave,Int.cast_natCast,primeWave]

theorem lowSum_eq_primeWave (N : ℕ) (t : ℝ) :
    lowSum N (t:Circle₁) = primeWave (Ioc (N/2) N) (-2*t) := by
  change (∑ n ∈ (Ioc (N/2) N).filter Nat.Prime, (log n:ℂ) * _) = _
  simp only [fourier_wave,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    primeWave,wave_scale]

def highModel (N : ℕ) (β : ℝ) : ℂ := ∫ y in Set.Icc (N:ℝ) (2*N), wave y β
def lowModel (N : ℕ) (β : ℝ) : ℂ := ∫ y in Set.Icc ((N:ℝ)/2) N, wave (-2*y) β

/-- Local dyadic approximations for both Fourier factors, uniform in the
reduced rational, the real shift within the arc, and its logarithmic width. -/
theorem eventual_major_arc_prime_models (B A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ (a b : ℕ), 0 < b →
      (b:ℝ) ≤ (log N)^B → a.Coprime b → ∀ β : ℝ, |β| ≤ (log N)^B/N →
      ‖highSum N (((a:ℝ)/b+β:ℝ):Circle₁) - (density b:ℂ)*highModel N β‖ ≤ D*N/(log N)^A ∧
      ‖lowSum N (((a:ℝ)/b+β:ℝ):Circle₁) - (density (b / b.gcd 2):ℂ)*lowModel N β‖ ≤ D*N/(log N)^A := by
  obtain ⟨C,hC,hh⟩ := uniform_prime_weight B (A+2*B)
  let D := (C+1)*(2+4*Real.pi)
  have dpos : 0 < D := by dsimp [D]; positivity
  let H := A+2*B+1
  have natTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have small := natTop.eventually ((Real.isLittleO_pow_log_id_atTop (n:=H)).bound zero_lt_one)
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [hh,small,(tendsto_log_atTop.comp natTop).eventually_ge_atTop 1,
      eventually_ge_atTop (16:ℕ)] with N hpref small hL hN
  let L := log (N:ℝ)
  change 1 ≤ L at hL
  have lp : 0 < L := by linarith
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hbig : L^H ≤ (N:ℝ) := by
    simpa [L,Real.norm_eq_abs,abs_of_pos (show 0 < log (N:ℝ) from lp),abs_of_pos np] using small
  have hpow := (pow_le_pow_right₀ hL (show A+2*B ≤ H by dsimp [H]; omega)).trans hbig
  have hcap : L ≤ (N:ℝ)/L^A := by
    apply (le_div_iff₀ (pow_pos lp A)).mpr
    rw [←pow_succ']
    exact (pow_le_pow_right₀ hL (show A+1 ≤ H by dsimp [H]; omega)).trans hbig
  have qfloor : sqrt (N:ℝ) ≤ ((N/2:ℕ):ℝ) := by
    apply (sqrt_le_left (by positivity)).mpr
    have eq : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (show N ≤ 2*(N/2)+1 by omega)
    have d4 : (4:ℝ) ≤ ((N/2:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ N/2 by omega)
    nlinarith
  have halfle : ((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N 2
  intro a b hb hbl cop β hβ
  let α := (a:ℝ)/b
  let c := b/b.gcd 2
  obtain ⟨hc,prim⟩ := primitive_negative_double hb cop
  have csmall : (c:ℝ) ≤ L^B := (Nat.cast_le.mpr (Nat.div_le_self b _)).trans hbl
  let E := C*N/L^(A+2*B)
  have ep : 0 ≤ E := by dsimp [E]; positivity
  have pre (q : ℕ) (hq : 0 < q) (qsmall : (q:ℝ) ≤ L^B) (t : ℝ)
      (ht : t ∈ Set.Icc (sqrt N) (2*(N:ℝ))) (r : ℕ) (hr : r<q) (hcop : r.Coprime q) :=
    complex_primeWeight (hpref t ht q hq qsmall r hr hcop)
  have hshift := phase_budget B A hC.le np hL hpow (show (1:ℝ) ≤ b by exact_mod_cast hb)
    hbl hβ (show |(1:ℝ)| ≤ 2 by norm_num)
  rw [one_mul] at hshift
  have high := prime_wave_model hb (primitive_wave_root hb cop)
    (show N ≤ 2*N by omega) ep β (fun t ht => pre b hb hbl t ⟨qfloor.trans (halfle.trans ht.1),by simpa using ht.2⟩)
  simp only [Nat.cast_mul,Nat.cast_ofNat,← Complex.ofReal_intCast,
      ← Complex.ofReal_natCast,← Complex.ofReal_div] at high
  have hmodel : ‖primeWave (Ioc N (2*N)) (α+β) - (density b:ℂ)*highModel N β‖ ≤ D*N/L^A := by
    apply le_trans _ hshift
    simpa only [show 2*(N:ℝ)-N=N by ring,highModel,density] using high
  constructor
  · rw [highSum_eq_primeWave]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (primeWave (Ioc N (2*N)) (α+β)) _).trans
    have ends := primeWave_closed_error (show N ≤ 2*N by omega) (α+β)
    calc
      _ ≤ L+D*N/L^A := add_le_add ends hmodel
      _ ≤ (N:ℝ)/L^A+D*N/L^A := add_le_add_left hcap _
      _ = _ := by ring
  · rw [lowSum_eq_primeWave]
    have hl := prime_wave_model hc prim (Nat.div_le_self N 2) ep (-2*β)
      (fun t ht => pre c hc csmall t ⟨qfloor.trans ht.1,ht.2.trans (by linarith)⟩)
    simp only [wave_scale,← Complex.ofReal_intCast,← Complex.ofReal_natCast,← Complex.ofReal_div,
      ← mul_add] at hl
    have bd := phase_budget B A hC.le np hL hpow (show (1:ℝ) ≤ c by exact_mod_cast hc)
      csmall hβ (show |(-2:ℝ)| ≤ 2 by norm_num)
    let I := ∫ y in Set.Icc ((N/2:ℕ):ℝ) N, wave (-2*y) β
    have e1 : ‖primeWave (Ioc (N/2) N) (-2*(α+β)) - (density c:ℂ)*I‖ ≤ D*N/L^A := by
      apply le_trans hl (le_trans _ bd)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      gcongr
      exact sub_le_self _ (Nat.cast_nonneg _)
    have floorle : ((N/2:ℕ):ℝ) ≤ (N:ℝ)/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast (show N/2*2 ≤ N by omega)
    have lowhi : (N:ℝ)/2 ≤ N := by linarith
    have fl1 : (N:ℝ)/2-((N/2:ℕ):ℝ) ≤ 1 := by
      have : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (show N≤2*(N/2)+1 by omega)
      linarith
    have ene : ‖I - lowModel N β‖ ≤ 1 := by
      have hint (x y : ℝ) : IntervalIntegrable (fun z : ℝ => wave (-2*z) β) volume x y :=
        ((continuous_wave_left β).comp (continuous_const.mul continuous_id)).intervalIntegrable ..
      have eq := intervalIntegral.integral_add_adjacent_intervals
        (hint ((N/2:ℕ):ℝ) ((N:ℝ)/2)) (hint ((N:ℝ)/2) N)
      rw [intervalIntegral.integral_of_le floorle, intervalIntegral.integral_of_le lowhi,
        intervalIntegral.integral_of_le halfle, ← integral_Icc_eq_integral_Ioc,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at eq
      change ‖(∫ x in Set.Icc ((N/2:ℕ):ℝ) N, wave (-2*x) β) -
        ∫ x in Set.Icc ((N:ℝ)/2) N, wave (-2*x) β‖ ≤ _
      rw [←eq,add_sub_cancel_right]
      exact (wave_integral_norm (-2) _ _ β floorle).trans fl1
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((density c:ℂ)*I) _).trans
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have e2 : |density c| * ‖I-lowModel N β‖ ≤ 1 :=
      (mul_le_mul (abs_density_le_one hc) ene (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc
      _ ≤ D*N/L^A+1 := add_le_add e1 e2
      _ ≤ D*N/L^A+((N:ℝ)/L^A) := add_le_add_right (hL.trans hcap) _
      _ = _ := by ring

end
end Erdos287PrimeTheory.ShiftedPairVariance
