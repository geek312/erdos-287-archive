import Erdos287PrimeTheory.Sieve.ChenDivisorLoss
import Erdos287PrimeTheory.Sieve.TenthCount
import Erdos287PrimeTheory.ChenEndpoint

/-! Rounded levels and normalization for the weighted ordinary divisor loss. -/
open Filter Finset Chen.LinearSieve Erdos287PrimeTheory.RoughSieve
open scoped Topology Classical
namespace Erdos287PrimeTheory.Chen
noncomputable section

def strictTenth (N : ℕ) : ℕ := ⌈(2*(N:ℝ))^(1/10:ℝ)⌉₊-1

private abbrev L (N : ℕ) := Real.log (2*(N:ℝ))
private abbrev V (y : ℕ) := sieveProduct (oddPrimes y) primeDensity (y+1)
private abbrev Q (β : ℝ) (N : ℕ) := ⌊(N:ℝ)^β⌋₊
private abbrev t (N p : ℕ) := Real.log p/L N

private theorem L_tendsto : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))

private theorem ceil_bounds {x : ℝ} (hx : 2 ≤ x) :
    let y : ℕ := ⌈x⌉₊-1
    x ≤ (y:ℝ)+1 ∧ (y:ℝ)+1 ≤ 2*x ∧ x/2 ≤ (y:ℝ) ∧ (y:ℝ)<x := by
  dsimp only
  have hn : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hi := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  have lo := Nat.le_ceil x
  rw [Nat.cast_sub (by omega : 1 ≤ ⌈x⌉₊),Nat.cast_one]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem cutoff_properties :
    ∀ᶠ N : ℕ in atTop, let y := strictTenth N
      2 ≤ y ∧ y^10 < 2*N ∧ 0 < L N ∧
      (1/10:ℝ)*L N ≤ Real.log ((y:ℝ)+1) ∧
      Real.log ((y:ℝ)+1) ≤ (1/10:ℝ)*L N+Real.log 2 ∧
      (1/10:ℝ)*L N-Real.log 2 ≤ Real.log y ∧ Real.log y ≤ (1/10:ℝ)*L N := by
  let x (N : ℕ) := (2*(N:ℝ))^(1/10:ℝ)
  have H : Tendsto x atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [H.eventually_ge_atTop 4,eventually_gt_atTop (1:ℕ)] with N hx hn
  let y := strictTenth N
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have cb := ceil_bounds (x:=x N) (by linarith)
  change x N ≤ (y:ℝ)+1 ∧ (y:ℝ)+1 ≤ 2*x N ∧ x N/2 ≤ (y:ℝ) ∧ (y:ℝ) < x N at cb
  obtain ⟨c1,c2,c3,c4⟩ := cb
  have xp : 0 < x N := by linarith
  have yp : (0:ℝ) < y := by linarith
  have lx : Real.log (x N) = (1/10:ℝ)*L N := Real.log_rpow (by positivity) _
  have xpow : (x N)^10 = 2*(N:ℝ) := by
    dsimp only [x]; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  have natpow : y^10 < 2*N := by
    have h := pow_lt_pow_left₀ c4 yp.le (by decide : (10:ℕ)≠0)
    rw [xpow] at h
    exact_mod_cast h
  have oneN : (1:ℝ) < N := by exact_mod_cast hn
  refine ⟨by exact_mod_cast (show (2:ℝ) ≤ y by linarith),natpow,
    Real.log_pos (by linarith : (1:ℝ) < 2*N),?_,?_,?_,?_⟩
  · rw [← lx]; exact Real.log_le_log xp c1
  · have h := Real.log_le_log (by linarith) c2
    rw [Real.log_mul (by norm_num) xp.ne',lx] at h
    linarith
  · have h := Real.log_le_log (by positivity) c3
    rwa [Real.log_div xp.ne' (by norm_num),lx] at h
  · rw [← lx]; exact Real.log_le_log yp c4.le

theorem strictTenth_tendsto : Tendsto strictTenth atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [cutoff_properties,L_tendsto.eventually_ge_atTop
    (10*(Real.log ((b:ℝ)+1)+Real.log 2))] with N h large
  obtain ⟨hy,_,_,_,_,small,_⟩ := h
  have lp : (0:ℝ)<strictTenth N := by exact_mod_cast (show 0 < strictTenth N by omega)
  have hlog : Real.log ((b:ℝ)+1) ≤ Real.log (strictTenth N) := by linarith
  have hcast := (Real.log_le_log_iff (by positivity : (0:ℝ)<(b:ℝ)+1) lp).mp hlog
  exact_mod_cast (show (b:ℝ) ≤ strictTenth N by linarith)

private theorem bounded_log_ratio (f : ℕ → ℝ) (c B : ℝ)
    (h : ∀ᶠ N : ℕ in atTop, c*Real.log N-B ≤ f N ∧ f N ≤ c*Real.log N+B) :
    Tendsto (fun N : ℕ => f N/Real.log N) atTop (𝓝 c) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs : Tendsto (fun N : ℕ => B/Real.log N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have h1 := (tendsto_const_nhds (x:=c)).sub hs
  have h2 := (tendsto_const_nhds (x:=c)).add hs
  rw [sub_zero] at h1; rw [add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  all_goals filter_upwards [h,eventually_gt_atTop (1:ℕ)] with N hb hn
  all_goals
    have hp := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
    field_simp
    linarith [hb.1,hb.2]

theorem half_log_ratio : Tendsto (fun N : ℕ => Real.log ((N/2:ℕ):ℝ)/Real.log N) atTop (𝓝 1) := by
  apply bounded_log_ratio _ 1 (Real.log 4)
  filter_upwards [eventually_ge_atTop (4:ℕ)] with N hn
  have hpos : (0:ℝ) < (N/2:ℕ) := by exact_mod_cast (show 0<N/2 by omega)
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have lo : (N:ℝ)/4 ≤ (N/2:ℕ) := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast (show N ≤ N/2*4 by omega)
  have hi : ((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N 2
  have h := Real.log_le_log (by positivity) lo
  rw [Real.log_div hN.ne' (by norm_num)] at h
  constructor <;> linarith [Real.log_le_log hpos hi,Real.log_pos (by norm_num : (1:ℝ)<4)]

theorem strictTenth_product : Tendsto (fun N : ℕ => V (strictTenth N)*Real.log N) atTop
    (𝓝 (20*ErdosSeriesLimit.twinPrimeConstant*Real.exp (-Real.eulerMascheroniConstant))) := by
  have hratio : Tendsto (fun N : ℕ => Real.log (strictTenth N)/Real.log N) atTop (𝓝 (1/10:ℝ)) := by
    apply bounded_log_ratio _ (1/10) (Real.log 2)
    filter_upwards [cutoff_properties,eventually_gt_atTop (0:ℕ)] with N h hn
    obtain ⟨_,_,_,_,_,lo,hi⟩ := h
    have hx : L N = Real.log 2 + Real.log N := Real.log_mul (by norm_num) (by exact_mod_cast hn.ne')
    rw [hx] at lo hi
    constructor <;> linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have h := (product_limit.comp strictTenth_tendsto).div hratio (by norm_num)
  rw [show (2*ErdosSeriesLimit.twinPrimeConstant*Real.exp (-Real.eulerMascheroniConstant))/(1/10) =
    20*ErdosSeriesLimit.twinPrimeConstant*Real.exp (-Real.eulerMascheroniConstant) by ring] at h
  apply h.congr'
  filter_upwards [strictTenth_tendsto.eventually_gt_atTop 1,eventually_gt_atTop (1:ℕ)] with N hz hn
  have hz' := Real.log_pos (show (1:ℝ)<strictTenth N by exact_mod_cast hz)
  have hn' := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  change (V (strictTenth N)*Real.log (strictTenth N))/(Real.log (strictTenth N)/Real.log N) = _
  field_simp

private theorem band_log {N p : ℕ} (hp : p ∈ ordinaryBand N) (hL : 0 < L N) :
    1/10 ≤ t N p ∧ t N p ≤ 1/3 := by
  obtain ⟨hI,pr,lo,hi⟩ := mem_filter.mp hp
  have pos : (0:ℝ)<p := by exact_mod_cast pr.pos
  have npos : (0:ℝ)<2*N := by
    have hz : 0 < 2*N := by omega
    exact_mod_cast hz
  have lo' := Real.log_le_log npos (by exact_mod_cast lo : 2*(N:ℝ) ≤ (p:ℝ)^10)
  have hi' := Real.log_le_log (pow_pos pos _) (by exact_mod_cast hi.le : (p:ℝ)^3 ≤ 2*(N:ℝ))
  rw [Real.log_pow] at lo' hi'
  change L N ≤ _ at lo'
  change _ ≤ L N at hi'
  exact ⟨(le_div_iff₀ hL).mpr (by norm_num at lo' ⊢; linarith),
    (div_le_iff₀ hL).mpr (by norm_num at hi' ⊢; linarith)⟩

private theorem row_parameters {a β : ℝ} (ha : 29/60 < a) (hab : a < β) (hb : β < 1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ ordinaryBand N,
      let y := strictTenth N
      let D := (Q β N:ℝ)/p
      let u := sieveParameter D ((y:ℝ)+1)
      (y:ℝ) ≤ D ∧ (3/2:ℝ) ≤ 10*a-10*t N p ∧ 10*a-10*t N p ≤ u ∧ u ≤ 5 := by
  have powlim := (tendsto_rpow_atTop (by linarith : 0 < β)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [cutoff_properties,powlim.eventually_ge_atTop 2,L_tendsto.eventually_ge_atTop
    (7*Real.log 2/(β-a)),eventually_gt_atTop (1:ℕ)] with N cut hlarge big hn
  intro p hp
  obtain ⟨hy,_,hL,Zlo,Zhi,_,_⟩ := cut
  let y := strictTenth N
  let q := Q β N
  let Z := (y:ℝ)+1
  have Zp : 0 < Real.log Z := by
    apply Real.log_pos
    dsimp [Z,y]
    have : (2:ℝ) ≤ strictTenth N := by exact_mod_cast hy
    linarith
  have Pp : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.1.pos
  have P1 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0 < N by omega)
  have qfloor := log_floor_cutoff_bounds ((N:ℝ)^β) hlarge
  obtain ⟨qpos,qhi,qlo,_⟩ := qfloor
  change 0 < Real.log (q:ℝ) at qpos
  change Real.log (q:ℝ) ≤ _ at qhi
  change _ ≤ Real.log (q:ℝ) + Real.log 2 at qlo
  rw [Real.log_rpow hN] at qhi qlo
  have qnz : (q:ℝ) ≠ 0 := by intro he; rw [he,Real.log_zero] at qpos; linarith
  have hqlog : Real.log ((q:ℝ)/p) = Real.log (q:ℝ)-Real.log p := Real.log_div qnz Pp.ne'
  have gap := (div_le_iff₀ (sub_pos.mpr hab)).mp big
  change 7*Real.log 2 ≤ L N*(β-a) at gap
  have ln : L N = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hN.ne'
  have qhi' : Real.log (q:ℝ) ≤ β*L N := by rw [ln]; nlinarith [mul_nonneg (show 0 ≤ β by linarith) (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  have qlo' : β*L N-2*Real.log 2 ≤ Real.log (q:ℝ) := by
    rw [ln]
    nlinarith [mul_nonneg (show 0 ≤ 1-β by linarith) (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  have ⟨tlo,thi⟩ := band_log hp hL
  let v := 10*a-10*t N p
  have vlow : 3/2 ≤ v := by dsimp [v]; linarith
  have vhigh : v ≤ 5 := by dsimp [v]; linarith
  have vl : v*((1/10:ℝ)*L N) = a*L N-Real.log p := by
    dsimp [v,t]; field_simp [hL.ne']
  have vZ := mul_le_mul_of_nonneg_left Zhi (show 0 ≤ v by linarith)
  have vtwo := mul_le_mul_of_nonneg_right vhigh (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have lower : v*Real.log Z ≤ Real.log ((q:ℝ)/p) := by
    rw [hqlog]
    change v*Real.log Z ≤ v*((1/10:ℝ)*L N + Real.log 2) at vZ
    rw [mul_add,vl] at vZ
    nlinarith only [vZ,vtwo,qlo',gap]
  have upper : Real.log ((q:ℝ)/p) ≤ 5*Real.log Z := by
    rw [hqlog]
    nlinarith only [qhi',P1,Zlo,mul_nonneg (show 0 ≤ 1/2-β by linarith) hL.le]
  have hcomp : Z ≤ (q:ℝ)/p := by
    apply (Real.log_le_log_iff (by dsimp [Z]; positivity) (div_pos (lt_of_le_of_ne (Nat.cast_nonneg q) qnz.symm) Pp)).mp
    nlinarith [mul_nonneg (show 0 ≤ v-1 by linarith) Zp.le]
  exact ⟨(show (y:ℝ)≤Z by dsimp [Z]; linarith).trans hcomp,vlow,(le_div_iff₀ Zp).mpr lower,
    (div_le_iff₀ Zp).mpr upper⟩

/-- Uniform child-polynomial comparison across the entire ordinary prime band. -/
theorem ordinary_rows_upper {a β δ : ℝ} (ha : 29/60 < a) (hab : a < β) (hb : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ ordinaryBand N, primeDensity p *
        rosserEval (oddPrimes (strictTenth N)) primeDensity (strictTenth N+1) true ((Q β N:ℝ)/p)) ≤
      V (strictTenth N)*(1+δ) * ∑ p ∈ ordinaryBand N, primeDensity p *
        upperLinearSieveFunction (10*a-10*(Real.log p/Real.log (2*(N:ℝ)))) := by
  obtain ⟨B,HB⟩ := eventually_atTop.mp (eventually_rosser_upper_polynomial_compact
    (3/2) 5 δ (by norm_num) (by norm_num) hδ)
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp strictTenth_tendsto
  filter_upwards [row_parameters ha hab hb,cutoff_properties,big.eventually_ge_atTop B] with N params cut bound
  let y := strictTenth N
  have hy := cut.1
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  let v := 10*a-10*t N p
  let u := sieveParameter ((Q β N:ℝ)/p) ((y:ℝ)+1)
  obtain ⟨Dl,vlo,vu,uhi⟩ := params p hp
  have hpoly := HB _ (bound.trans Dl) y hy (vlo.trans vu) uhi (oddPrimes y)
    (fun _ => primes) (fun _ h => (sizes h).1)
  have hv : 1 < v := by change 3/2 ≤ v at vlo; linarith
  have hu : 1 < u := hv.trans_le vu
  have monot : upperLinearSieveFunction u ≤ upperLinearSieveFunction v := by
    unfold upperLinearSieveFunction
    exact add_le_add_right (antitoneOn_upperContinuousError hv hu vu) _
  have hf := upperLinearSieveFunction_ge_one v hv
  have Vf := (primeDensity_sieveProduct_pos (oddPrimes y) (fun _ => primes) (fun _ h => (sizes h).1) (y+1)).le
  have pd : 0 ≤ primeDensity p := by rw [primeDensity_apply]; positivity
  have cap : upperLinearSieveFunction u+δ ≤ (1+δ)*upperLinearSieveFunction v := by
    nlinarith only [monot,mul_nonneg hδ.le (sub_nonneg.mpr hf)]
  have h := mul_le_mul_of_nonneg_left (hpoly.trans (mul_le_mul_of_nonneg_left cap Vf)) pd
  calc
    _ ≤ _ := h
    _ = _ := by ring

private abbrev profileSum (a : ℝ) (N : ℕ) :=
  ∑ p ∈ ordinaryBand N, primeDensity p*upperLinearSieveFunction (10*a-10*t N p)

private abbrev profileIntegral (a : ℝ) :=
  ∫ t in (1/10:ℝ)..(1/3), upperLinearSieveFunction (10*a-10*t)/t

private abbrev K := 20*ErdosSeriesLimit.twinPrimeConstant*Real.exp (-Real.eulerMascheroniConstant)

private lemma remove_logs {d n l h x η c : ℝ} (hn : 0 ≤ n) (hl : 0 < l) (hh : 0 < h)
    (hd : d*h ≤ n/2*x+η*n/l) (hx : x*l/2+η ≤ c*(h/l)) : d ≤ c*(n/l^2) := by
  apply le_of_mul_le_mul_right _ hh
  calc
    _ ≤ _ := hd
    _ = (x*l/2+η)*(n/l) := by field_simp
    _ ≤ (c*(h/l))*(n/l) := mul_le_mul_of_nonneg_right hx (div_nonneg hn hl.le)
    _ = _ := by ring

private theorem loss_at_level {a δ c : ℝ} (ha : 29/60 < a) (ha' : a < 1/2) (hδ : 0 < δ)
    (hc : K/2*(1+δ)*profileIntegral a+δ < c)
    (hsum : Tendsto (profileSum a) atTop (𝓝 (profileIntegral a))) :
    ∀ᶠ N : ℕ in atTop, (distinctLoss N:ℝ) ≤ c*((N:ℝ)/(Real.log N)^2) := by
  let β := (a+1/2)/2
  have hab : a < β := by dsimp [β]; linarith
  have hb : β < 1/2 := by dsimp [β]; linarith
  have hraw := distinctLoss_upper_rosser (show 1/3 < β by linarith) hb hδ
  have model := ((((strictTenth_product.div_const 2).mul_const (1+δ)).mul hsum).add_const δ)
  have endpt := half_log_ratio.const_mul c
  rw [mul_one] at endpt
  have cap := model.eventually_lt endpt hc
  filter_upwards [hraw,ordinary_rows_upper ha hab hb hδ,cap,cutoff_properties,
    eventually_ge_atTop (6:ℕ)] with N raw rows cap cut hn
  obtain ⟨_,hcroot,_,_,_,_,_⟩ := cut
  have hh := raw (strictTenth N) hcroot
  have b := hh.trans (add_le_add (mul_le_mul_of_nonneg_left rows (by positivity : (0:ℝ)≤N/2)) le_rfl)
  apply remove_logs (Nat.cast_nonneg N) (Real.log_pos (by exact_mod_cast (show 1<N by omega)))
    (Real.log_pos (by exact_mod_cast (show 1<N/2 by omega))) b
  change V (strictTenth N)*Real.log N/2*(1+δ)*profileSum a N+δ < c*(Real.log ((N/2:ℕ):ℝ)/Real.log N) at cap
  change V (strictTenth N)*(1+δ)*profileSum a N*Real.log N/2+δ ≤ _
  linarith only [cap]

private theorem endpoint_from_profile {c : ℝ} (hc : K/2*profileIntegral (1/2)<c)
    (hint : ContinuousAt profileIntegral (1/2))
    (hrows : ∀ a : ℝ, 29/60 < a → Tendsto (profileSum a) atTop (𝓝 (profileIntegral a))) :
    ∀ᶠ N : ℕ in atTop, (distinctLoss N:ℝ) ≤ c*((N:ℝ)/(Real.log N)^2) := by
  have near : ∀ᶠ a : ℝ in 𝓝[<] (1/2), K/2*profileIntegral a < c :=
    ((hint.tendsto.const_mul (K/2)).eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  have above : ∀ᶠ a : ℝ in 𝓝[<] (1/2), 29/60 < a :=
    (lt_mem_nhds (by norm_num : (29/60:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
  have below : ∀ᶠ a : ℝ in 𝓝[<] (1/2), a < 1/2 := self_mem_nhdsWithin
  obtain ⟨a,ha,hlo,hhi⟩ := (near.and (above.and below)).exists
  have con : ContinuousAt (fun δ : ℝ => K/2*(1+δ)*profileIntegral a+δ) 0 := by fun_prop
  have good : ∀ᶠ δ : ℝ in 𝓝[>] 0, K/2*(1+δ)*profileIntegral a+δ < c :=
    (con.tendsto.eventually (gt_mem_nhds (by simpa only [add_zero,mul_one] using ha))).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,hδ⟩ := (good.and pos).exists
  exact loss_at_level hlo hhi hδ hd (hrows a hlo)

def ordinaryCoefficient : ℝ :=
  ∫ t in (1/10:ℝ)..(1/3), (1+jCorrection (2-10*t))/(t*(1/2-t))

def switchedCoefficient : ℝ :=
  ∫ t in (1/10:ℝ)..(1/3), ∫ s in (1/3:ℝ)..(1-t)/2, 2/(t*s*(1-t-s))

/-- The full ordinary divisor loss, including the second-interval correction
in the upper sieve profile. The error may be prescribed arbitrarily. -/
theorem ordinary_divisor_loss {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (distinctLoss N:ℝ) ≤
      2*(ordinaryCoefficient+ε)*(ErdosSeriesLimit.twinPrimeConstant*((N:ℝ)/(Real.log N)^2)) := by
  have H : profileIntegral (1/2) = (2*Real.exp Real.eulerMascheroniConstant/10)*ordinaryCoefficient := by
    simpa only [profileIntegral,show 10*(1/2:ℝ)=5 by norm_num,ordinaryCoefficient] using ordinary_integral_eq
  have eid : Real.exp (-Real.eulerMascheroniConstant)*Real.exp Real.eulerMascheroniConstant=1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have eqn : K/2*profileIntegral (1/2) = 2*ErdosSeriesLimit.twinPrimeConstant*ordinaryCoefficient := by
    rw [H]
    calc
      _ = 2*ErdosSeriesLimit.twinPrimeConstant*ordinaryCoefficient *
          (Real.exp (-Real.eulerMascheroniConstant)*Real.exp Real.eulerMascheroniConstant) := by dsimp only [K]; ring
      _ = _ := by rw [eid,mul_one]
  have hc : K/2*profileIntegral (1/2)<2*(ordinaryCoefficient+ε)*ErdosSeriesLimit.twinPrimeConstant := by
    rw [eqn]
    nlinarith only [mul_pos hε twin_constant_pos]
  have h := endpoint_from_profile hc continuousAt_ordinary_integral tendsto_ordinary_profile_sum
  simpa only [mul_assoc] using h

def SwitchedTripleUpper : Prop :=
  ∀ᶠ N : ℕ in atTop, (tripleCount N:ℝ) ≤
    2*(switchedCoefficient+1/200)*(ErdosSeriesLimit.twinPrimeConstant*((N:ℝ)/(Real.log N)^2))

theorem chen_integral_split :
    (∫ t in (1/10:ℝ)..(1/3), chenLoss t) = ordinaryCoefficient + switchedCoefficient := by
  let f (t : ℝ) := (1+jCorrection (2-10*t))/(t*(1/2-t))
  have jc : Continuous jCorrection := by
    unfold jCorrection
    exact (intervalIntegral.continuous_primitive (fun a b => jContinuous.intervalIntegrable a b) 0).comp (by fun_prop)
  have fint : IntervalIntegrable f MeasureTheory.volume (1/10) (1/3) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (1/10:ℝ) ≤ 1/3)]
    apply ContinuousOn.div
    · exact (continuous_const.add (jc.comp (by fun_prop))).continuousOn
    · fun_prop
    · intro t ht
      have ht1 : 0<t := by linarith [ht.1]
      have ht2 : 0<1/2-t := by linarith [ht.2]
      positivity
  have total : IntervalIntegrable chenLoss MeasureTheory.volume (1/10) (1/3) := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le (by norm_num : (1/10:ℝ) ≤ 1/3)] using lossContinuous
  have diff : (∫ t in (1/10:ℝ)..(1/3), chenLoss t-f t) = switchedCoefficient := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [chenLoss,f]
    ring
  rw [intervalIntegral.integral_sub total fint] at diff
  change (∫ t in (1/10:ℝ)..(1/3), chenLoss t)-ordinaryCoefficient = switchedCoefficient at diff
  linarith

/-- The switched triple estimate alone suffices for the calibrated count.
The two error allocations 1/200 add up to the certificate's 1/100. -/
theorem combined_upper_of_switched (h : SwitchedTripleUpper) : SwitchedAndDivisorUpper := by
  filter_upwards [ordinary_divisor_loss (ε:=1/200) (by norm_num),h] with N hd ht
  rw [chen_integral_split]
  have hh := add_le_add hd ht
  calc
    _ ≤ _ := hh
    _ = _ := by ring

theorem dyadic_chen_erdos287_of_switched_upper (h : SwitchedTripleUpper) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (13/500:ℝ)*N/(Real.log N)^2 ≤
      ((((Ioc (N/2) N).filter fun q =>
        q.Prime ∧ (2*q-1).primeFactorsList.length ≤ 2 ∧
        ∀ r : ℕ, r.Prime → r ∣ 2*q-1 → (2*(N:ℝ))^(1/10:ℝ) ≤ r)).card : ℝ) :=
  dyadic_chen_erdos287_of_combined_upper (combined_upper_of_switched h)

end
end Erdos287PrimeTheory.Chen

#print axioms Erdos287PrimeTheory.Chen.ordinary_divisor_loss
#print axioms Erdos287PrimeTheory.Chen.dyadic_chen_erdos287_of_switched_upper
