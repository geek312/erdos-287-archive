import Erdos287PrimeTheory.ShiftedArcScaling

/-! Integrated comparison on one rational major arc. -/

open Filter Real MeasureTheory AddCircle Erdos287MajorArcs
open scoped Topology
namespace Erdos287PrimeTheory.ShiftedPairVariance
noncomputable section

private theorem product_error (p q P Q : ℂ) {N E : ℝ}
    (hp : ‖p-P‖ ≤ E) (hq : ‖q-Q‖ ≤ E) (hP : ‖P‖ ≤ N) (hQ : ‖Q‖ ≤ N) :
    ‖p*q-P*Q‖ ≤ E*(2*N+E) := by
  have hq' : ‖q‖ ≤ N+E := by
    rw [show q=Q+(q-Q) by ring]
    exact (norm_add_le _ _).trans (add_le_add hQ hq)
  have e := (norm_nonneg _).trans hp
  have n := (norm_nonneg _).trans hP
  rw [show p*q-P*Q=(p-P)*q+P*(q-Q) by ring]
  calc
    _ ≤ ‖(p-P)*q‖+‖P*(q-Q)‖ := norm_add_le _ _
    _ ≤ E*(N+E)+N*E := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul hp hq' (norm_nonneg _) e) (mul_le_mul hP hq (norm_nonneg _) n)
    _ = _ := by ring

private theorem budget {N L D : ℝ} (B : ℕ) (hn : 0 < N) (hL : 1 ≤ L) (hD : 0<D)
    (hbig : 2400*D ≤ L) :
    let R := L^B
    let E := D*N/L^(3*B+1)
    E*(2*N+E)*(2*(R/N)) ≤ N/(100*(1+R)^2) := by
  intro R E
  have lp : 0 < L := by linarith
  have r_one : 1 ≤ R := one_le_pow₀ hL
  have rp : 0<R := by linarith
  have poweq : L^(3*B+1)=R^3*L := by rw [pow_succ, show 3*B=B*3 by omega, pow_mul]
  have pos : 0 < L^(3*B+1) := pow_pos lp _
  have ep : 0 ≤ E := by dsimp [E]; positivity
  have en : E ≤ N := by
    apply (div_le_iff₀ pos).mpr
    have powle : L ≤ L^(3*B+1) := by
      simpa using (pow_le_pow_right₀ hL (show 1 ≤ 3*B+1 by omega))
    nlinarith only [mul_le_mul_of_nonneg_right (show D ≤ L^(3*B+1) by linarith) hn.le]
  apply (le_div_iff₀ (by positivity)).mpr
  have side : (1+R)^2 ≤ 4*R^2 := by
    nlinarith [mul_nonneg (show 0 ≤ R-1 by linarith) (show 0≤3*R+1 by linarith)]
  calc
    _ ≤ E*(3*N)*(2*(R/N))*(100*(4*R^2)) := by gcongr <;> linarith
    _ = (2400*D/L)*N := by dsimp only [E]; rw [poweq]; field_simp <;> ring
    _ ≤ N := mul_le_of_le_one_left hn.le ((div_le_one lp).mpr hbig)

theorem eventual_shifted_arc_integral (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, let L := (log N)^B
      let δ := L/N
      ∀ (a b : ℕ), 0<b → (b:ℝ)≤L → a.Coprime b → ∀ h : ℤ,
      ‖(∫ β in Set.Icc (-δ) δ, fourier (-h) ((((a:ℝ)/b+β):ℝ):Circle₁) *
          (highSum N ((((a:ℝ)/b+β):ℝ):Circle₁) * lowSum N ((((a:ℝ)/b+β):ℝ):Circle₁))) -
         wave (-(h:ℝ)) ((a:ℝ)/b) * (density b:ℂ) * (density (b/b.gcd 2):ℂ) *
           ((N:ℂ)*Archimedean.truncated L ((h:ℝ)/N))‖ ≤ (N:ℝ)/(100*(1+L)^2) := by
  let A := 3*B+1
  obtain ⟨D,hD,models⟩ := eventual_major_arc_prime_models B A
  have logtop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [models,logtop.eventually_ge_atTop (max 1 (2400*D)),
    eventually_ge_atTop (1:ℕ)] with N model hbig hn
  intro R δ a b hb hq cop h
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have l1 := (le_max_left 1 (2400*D)).trans hbig
  have big := (le_max_right 1 (2400*D)).trans hbig
  change 1 ≤ log N at l1
  change 2400*D ≤ log N at big
  let E := D*N/(log N)^A
  let α := (a:ℝ)/b
  let c := b/b.gcd 2
  have hc := (primitive_negative_double hb cop).1
  let f := fun β => wave (-(h:ℝ)) (α+β) *
    (primeWave (Finset.Icc N (2*N)) (α+β) * primeWave (Finset.Ioc (N/2) N) (-2*(α+β)))
  let g := fun β => wave (-(h:ℝ)) (α+β) *
    (((density b:ℂ)*highModel N β)*((density c:ℂ)*lowModel N β))
  have w (x : ℝ) : (fourier (-h) (x:Circle₁):ℂ) = wave (-(h:ℝ)) x := by
    rw [fourier_coe_apply,wave]
    push_cast
    congr 1; ring
  simp_rw [w,highSum_eq_primeWave,lowSum_eq_primeWave]
  change ‖(∫ β in Set.Icc (-δ) δ, f β) - _‖ ≤ _
  have modelInt : (∫ β in Set.Icc (-δ) δ, g β) =
      wave (-(h:ℝ)) α*(density b:ℂ)*(density c:ℂ)*((N:ℂ)*Archimedean.truncated R ((h:ℝ)/N)) := by
    have pt (β : ℝ) : g β = (wave (-(h:ℝ)) α*(density b:ℂ)*(density c:ℂ))*
        (wave (-(h:ℝ)) β*(highModel N β*lowModel N β)) := by
      dsimp only [g]
      rw [wave_add_right]; ring
    rw [show g = _ from funext pt,integral_const_mul]
    exact congrArg (_ * ·) (integrated_dyadic_kernel hn (show 0≤R by dsimp [R]; positivity) h)
  rw [← modelInt]
  have shiftC : Continuous (fun β : ℝ => α+β) := continuous_const.add continuous_id
  have fc : Continuous f := ((continuous_wave_right _).comp shiftC).mul
    (((continuous_primeWave _).comp shiftC).mul ((continuous_primeWave _).comp (continuous_const.mul shiftC)))
  have hhc : Continuous (highModel N) := by
    change Continuous (fun β => ∫ y in Set.Icc (N:ℝ) (2*N), wave y β)
    simpa only [one_mul] using (continuous_wave_integral 1 N (2*(N:ℝ)) (by linarith))
  have hlc : Continuous (lowModel N) := continuous_wave_integral (-2) _ _ (by linarith)
  have gc : Continuous g := ((continuous_wave_right _).comp shiftC).mul
    ((continuous_const.mul hhc).mul (continuous_const.mul hlc))
  rw [← integral_sub fc.continuousOn.integrableOn_Icc gc.continuousOn.integrableOn_Icc]
  have dn : 0 ≤ δ := by dsimp [δ,R]; positivity
  have err (β : ℝ) (hβ : β ∈ Set.Icc (-δ) δ) : ‖f β-g β‖ ≤ E*(2*N+E) := by
    obtain ⟨hh,hl⟩ := model a b hb hq cop β (abs_le.mpr hβ)
    rw [highSum_eq_primeWave] at hh
    rw [lowSum_eq_primeWave] at hl
    dsimp only [f,g]
    rw [←mul_sub,norm_mul,wave_norm,one_mul]
    apply product_error _ _ _ _ hh hl
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have v : ‖highModel N β‖ ≤ (N:ℝ) := by
        simpa only [highModel,one_mul,show 2*(N:ℝ)-N=N by ring] using
          wave_integral_norm 1 N (2*N) β (by linarith)
      exact (mul_le_mul (abs_density_le_one hb) v (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have v := wave_integral_norm (-2) ((N:ℝ)/2) N β (by linarith)
      exact (mul_le_mul (abs_density_le_one hc) (v.trans (by linarith)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have loc := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Set.Icc (-δ) δ)
    (C:=E*(2*N+E)) measure_Icc_lt_top err
  rw [Real.volume_real_Icc_of_le (by linarith : -δ≤δ),show δ- -δ=2*δ by ring] at loc
  exact loc.trans (budget B np l1 hD big)

end
end Erdos287PrimeTheory.ShiftedPairVariance
