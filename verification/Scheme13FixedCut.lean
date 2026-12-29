import Erdos287.Scheme13FixedTrials

/-!
The quantitative fixed-cutoff version of the common trial. The modulus
uses exactly d, for every d ≥ 12 K². Only the N-threshold may depend on d.
The estimates refer to the same weights as in Scheme13Models.
-/
namespace Erdos287.Scheme13FixedCut
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer
open Scheme11Grouped Scheme11Box Scheme12AuxRows Scheme12PairCost Scheme12DoubleBox
open Scheme13System Scheme13BasicRows Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments
open Scheme13Pair Scheme12Transfer Scheme11GroupLimits
open Scheme13TrialAssembly Scheme13ScaledTest Scheme11Applications Scheme5
open scoped Classical
noncomputable section

open Scheme13PairModel
open Scheme12AuxModel (Sites)
open private harmonic_small from Erdos287.Scheme10MaynardRemainder

variable {K k d W G m : ℕ} {a : ℕ} {b δ ε I J C : ℝ}

/-- Fix the first coordinate, then tend to infinity in the second. -/
def slice (d : ℕ) : Filter Stage := Filter.map (Prod.mk d) atTop

theorem atN {p : Stage → Prop} (h : ∀ᶠ n in atTop, p (d,n)) :
    ∀ᶠ x in slice d, p x := h

theorem index (d : ℕ) : ∀ᶠ x in slice d, x.1 = d :=
  atN (Eventually.of_forall fun _ => rfl)

theorem toN (d : ℕ) : Tendsto (fun x : Stage => x.2) (slice d) atTop :=
  fun _ h => h

theorem onSlice {α : Type*} {g : Stage → α} {u : Filter α}
    (h : Tendsto (fun n => g (d,n)) atTop u) : Tendsto g (slice d) u :=
  fun _ a => h a

theorem log_large (d : ℕ) : ∀ᶠ x in slice d, 1 < (x.2:ℝ) :=
  (castTop.comp (toN d)).eventually (eventually_gt_atTop 1)

set_option maxHeartbeats 1300000 in
theorem log_top (d W : ℕ) : Tendsto (mainLog W) (slice d) atTop :=
  by
    apply onSlice
    simp only [mainLog,sieve]
    exact scaleTop (P:=preMod W (d+1)) (sieve_pos W (d,0))

theorem base_positive (d K W : ℕ) : ∀ᶠ x in slice d, 0 < base K W x := by
  filter_upwards [(log_top d W).eventually (eventually_gt_atTop 0),log_large d] with x hx hn
  have := sieve_pos W x
  have hn' : 0 < (x.2:ℝ) := lt_trans zero_lt_one hn
  unfold base
  positivity

theorem radius_limit (d W : ℕ) (hb : 0 ≤ b) :
    Tendsto (fun x => sieveMass (sieve W x) (radius b x.2)/mainLog W x)
      (slice d) (𝓝 (b/2)) :=
  onSlice (Scheme12DoubleBox.sieveMass_limit (P:=fun _ => preMod W (d+1)) hb
    (Eventually.of_forall fun _ => sieve_pos W (d,0)) (logTop.const_div_atTop _))

theorem whole_limit (d W : ℕ) :
    Tendsto (fun x => sieveMass (sieve W x) x.2/mainLog W x) (slice d) (𝓝 1) := by
  simpa [radius] using radius_limit d W (by norm_num : (0:ℝ) ≤ 2)

theorem abel_zero (d W k : ℕ) (C : ℝ) :
    Tendsto (fun x => abelError k (sieve W x) x.2 C) (slice d) (𝓝 0) := by
  have haux : Tendsto (fun x : Stage => ((2+log (sieve W x))*exp 4)*
      (1+log (sieve W x))^2/log x.2*C) (slice d) (𝓝 0) := by
    apply onSlice
    simpa only [zero_mul,sieve] using (logTop.const_div_atTop
      (((2+log (preMod W (d+1)))*exp 4)*(1+log (preMod W (d+1)))^2)).mul_const C
  have hs := tendsto_finsetSum (range k) (fun j _ => (whole_limit d W).pow j)
  have m := hs.mul haux
  rw [mul_zero] at m
  refine m.congr ?_
  intro x
  have eq : (∑ a : sieveAtoms (sieve W x) x.2, (a.val.totient:ℝ)⁻¹) =
      sieveMass (sieve W x) x.2 :=
    Finset.sum_attach (sieveAtoms (sieve W x) x.2) (fun n => (n.totient:ℝ)⁻¹)
  simp only [abelError,mainLog,scale,← sum_div,eq]

theorem coeff_const (d : ℕ) (c : ℝ) :
    Tendsto (fun x => c/(x.1:ℝ)) (slice d) (𝓝 (c/d)) :=
  onSlice tendsto_const_nhds

theorem box_cost (d W k : ℕ) (c C : ℝ) :
    Tendsto (fun x => (sieveMass (sieve W x) x.2 / mainLog W x)^k *
        (c/(x.1:ℝ)) + abelError k (sieve W x) x.2 C) (slice d) (𝓝 (c/d)) := by
  simpa only [one_pow,one_mul,add_zero] using
    (((whole_limit d W).pow k).mul (coeff_const d c)).add (abel_zero d W k C)

set_option maxHeartbeats 1300000 in
theorem prime_factor (d : ℕ) (s : Span) (W : ℕ) (ha : 0 < a) :
    Tendsto (factor s W a) (slice d) (𝓝 (frac s)) :=
  by
    apply onSlice
    simp only [factor,mainLog,sieve]
    exact main_limit s ha (show 0 < preMod W (d+1) from sieve_pos W (d,0))

theorem endpoint_control (d : ℕ) (s : Span) (W : ℕ) (ha : 0 < a)
    {θ b : ℝ} (hd : 0 < δ) (hb : 0 ≤ b) (hlt : b+2*δ < θ) :
    ∀ᶠ x in slice d,
      Endpoint θ a (sieve W x) (cut δ x.2) (radius b x.2) (a*hi s x.2+1) ∧
      Endpoint θ a (sieve W x) (cut δ x.2) (radius b x.2) (a*lo s x.2) :=
  atN ((endpoints hd hb hlt a (preMod W (d+1)) (upper_big s ha)).and
    (endpoints hd hb hlt a (preMod W (d+1)) (Eventually.of_forall (lower_big s ha))))

theorem small_ratio (d : ℕ) {f : Stage → ℝ} {g : ℕ → ℝ} {K W : ℕ}
    (h : ∀ᶠ x in slice d, 0 ≤ f x ∧ f x ≤ g x.2)
    (lim : Tendsto (fun n => g n/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun x => f x/base K W x) (slice d) (𝓝 0) := by
  have he : Tendsto (fun x : Stage => g x.2/x.2*sieve W x) (slice d) (𝓝 0) := by
    apply onSlice
    simpa only [zero_mul,sieve] using lim.mul_const (preMod W (d+1):ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [h,base_positive d K W] with x hx hb using div_nonneg hx.1 hb.le
  filter_upwards [h,(log_top d W).eventually_ge_atTop 1,log_large d] with x hx hl hn
  have := sieve_pos W x
  have nh : 0 < (x.2:ℝ) := lt_trans zero_lt_one hn
  have hp : 0 < mainLog W x := zero_lt_one.trans_le hl
  unfold base
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  · exact mul_nonneg (hx.1.trans hx.2) (by positivity)
  · exact hx.2
  · exact le_mul_of_one_le_right nh.le (one_le_pow₀ hl)

theorem mass_error_zero (d : ℕ) {δ : ℝ} (hd : 0 < δ) (hl : 2*δ < 1) (K W : ℕ) :
    Tendsto (fun x => ((cut δ x.2:ℝ) * (harmonic (cut δ x.2):ℝ)^K *
       size K (cut δ x.2) (sieve W x))^2 / base K W x) (slice d) (𝓝 0) := by
  apply small_ratio d (g:=fun n => ((n:ℝ)^δ)^2 * log n ^ (20*K))
  · filter_upwards [log_large d,(logTop.comp (toN d)).eventually_ge_atTop 10] with x hn hlog
    have hN : 0 < x.2 := by exact_mod_cast lt_trans zero_lt_one hn
    obtain ⟨lt,ut⟩ := cut_bounds hd.le (by linarith) hn.le
    obtain ⟨hp,hh⟩ := harmonic_small hN hlog lt ut
    obtain ⟨sp,hs⟩ := size_bound K (sieve W x) hN hlog lt ut
    have hu : (cut δ x.2:ℝ) ≤ (x.2:ℝ)^δ := Nat.floor_le (by positivity)
    refine ⟨sq_nonneg _,?_⟩
    calc
      _ ≤ ((x.2:ℝ)^δ * (log x.2 ^ 2)^K * log x.2 ^ (8*K))^2 := by gcongr
      _ = _ := by
        rw [mul_assoc,mul_pow,← pow_mul,← pow_add,← pow_mul,show (2*K+8*K)*2=20*K by omega]
  have h := logPower (show 0 < 1-δ*(2:ℕ) by push_cast; linarith) (20*K)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [rpow_sub (by positivity : 0 < (n:ℝ)), rpow_mul_natCast (by positivity),rpow_one,div_div_eq_mul_div]
  ring

theorem prime_error_zero (d : ℕ) {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (K W : ℕ) (s : Span) {a : ℕ} (ha : 0 < a) :
    Tendsto (fun x => (size K (cut δ x.2) (sieve W x))^2*c*
       errScale (16*K+1) a (lo s x.2) (hi s x.2) / base K W x) (slice d) (𝓝 0) := by
  apply small_ratio d (g:=fun n => (log n)^(16*K)*c*errScale (16*K+1) a (lo s n) (hi s n))
  · filter_upwards [log_large d,(logTop.comp (toN d)).eventually_ge_atTop 10,
      (toN d).eventually (upper_big s ha)] with x hn hlog hu
    have hN : 0 < x.2 := by exact_mod_cast lt_trans zero_lt_one hn
    obtain ⟨lt,ut⟩ := cut_bounds hd.le hl hn.le
    obtain ⟨sp,hs⟩ := size_bound K (sieve W x) hN hlog lt ut
    have p := log_nonneg (hn.le.trans (Nat.cast_le.mpr hu))
    have q := log_nonneg (hn.le.trans (Nat.cast_le.mpr (lower_big s ha _)))
    have e : 0 ≤ errScale (16*K+1) a (lo s x.2) (hi s x.2) := by unfold errScale; positivity
    refine ⟨by positivity,?_⟩
    apply mul_le_mul_of_nonneg_right _ e
    apply mul_le_mul_of_nonneg_right _ hc
    exact (pow_le_pow_left₀ sp hs 2).trans_eq (by rw [← pow_mul,show 8*K*2=16*K by omega])
  have f := frac_pos s
  have u := endpoint_saving (16*K) (by positivity) (upper_big s ha) (upper_limit s a)
  have v := endpoint_saving (16*K) (by positivity) (Eventually.of_forall (lower_big s ha)) (lower_limit s a)
  have h := (u.add v).mul_const c
  rw [add_zero,zero_mul] at h
  apply h.congr
  intro n
  unfold errScale
  ring

/-- An error bounded by a function with a specified limit. -/
def Within (d : ℕ) (u : Stage → ℝ) (m r : ℝ) : Prop :=
  ∃ e : Stage → ℝ, Tendsto e (slice d) (𝓝 r) ∧ ∀ᶠ x in slice d, |u x - m| ≤ e x

theorem multiply {u v : Stage → ℝ} {m r a : ℝ} (ha : 0 < a)
    (h : Tendsto v (slice d) (𝓝 a)) (q : Within d u m r) :
    Within d (fun x => v x * u x) (a*m) (a*r) := by
  obtain ⟨e,lim,bnd⟩ := q
  have c := (h.mul lim).add (((h.sub_const a).abs).mul_const |m|)
  rw [sub_self,abs_zero,zero_mul,add_zero] at c
  refine ⟨_,c,?_⟩
  filter_upwards [bnd,h.eventually_const_lt ha] with x hx hp
  change |v x * u x - a * m| ≤ v x * e x + |v x - a| * |m|
  rw [show v x * u x - a*m = v x*(u x-m)+(v x-a)*m by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hp]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hp.le) le_rfl

theorem perturb {u v e : Stage → ℝ} {m r : ℝ}
    (q : Within d v m r) (lim : Tendsto e (slice d) (𝓝 0))
    (bnd : ∀ᶠ x in slice d, |u x - v x| ≤ e x) : Within d u m r := by
  obtain ⟨g,h,hg⟩ := q
  have a := lim.add h
  rw [zero_add] at a
  refine ⟨_,a,?_⟩
  filter_upwards [bnd,hg] with x hx hy
  exact (abs_sub_le _ _ _).trans (add_le_add hx hy)

def c₀ (K : ℕ) := 2*(K:ℝ)^2 + ((K*(K-1)/2:ℕ):ℝ)
def c₁ (K : ℕ) := 4*(K:ℝ)*(K-1:ℝ) + (K+1:ℝ)^2
def c₂ (K : ℕ) (b : ℝ) := (2/b)*(24*(K:ℝ)^2)

theorem large_cut (h : 12*K^2 ≤ d) : 12*(K:ℝ)^2 ≤ (d:ℝ) := by exact_mod_cast h

section First
variable {A : Fin K → ℕ} {f : V K → ℝ}

theorem ordinary_cost (hp : 0 < d) (hc : 12*K^2 ≤ d) (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) :
    Within d (fun x => alg W δ f ordinaryKernel x/(mainLog W x)^K)
      (mean (squareTest f)) (c₀ K / d) := by
  obtain ⟨C,_,h⟩ := Scheme11Box.ordinary_model_to_I t.smooth (t.simplex hu)
    zero_le_one (fun x _ => t.abs x)
  refine ⟨_,box_cost d W K (c₀ K) C,?_⟩
  filter_upwards [log_large d,index d] with x hn he
  have hx : 0 < x.1 := he.symm ▸ hp
  have hk : (K:ℝ)^2 ≤ (x.1:ℝ) := by
    rw [he]
    linarith only [large_cut hc,sq_nonneg (K:ℝ),Nat.cast_nonneg (α:=ℝ) K]
  have ht := (cut_bounds hd.le hu hn.le).2
  obtain ⟨r,law,inj⟩ := roots_exist (sys (x.1+1)) x.2
  have hz : ∀ u ∈ support x.2 (sieve W x), u ∉ support (cut δ x.2) (sieve W x) →
      valAt f x u = 0 := fun _ hr hn' => log_support t.vanishes hn hr hn'
  rw [alg,mass_model ht hz r law inj]
  have b := h hw.ne' hx hk hn
  rw [Nat.floor_natCast] at b
  simp only [one_pow,one_mul] at b
  exact b r inj

theorem marked_cost (hp : 0 < d) (hc : 12*K^2 ≤ d) (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (i : Fin K) :
    Within d (fun x => alg W δ f (primeKernel i) x/(mainLog W x)^(K+1))
      (mean (fun z => f z * integrate i f z)) (c₁ K / d) := by
  obtain ⟨C,_,h⟩ := Scheme11Box.prime_model_to_J t.smooth (t.simplex hu)
    zero_le_one (fun x _ => t.abs x) i
  refine ⟨_,box_cost d W (K+1) (c₁ K) C,?_⟩
  filter_upwards [log_large d,index d] with x hn he
  have hx : 0 < x.1 := he.symm ▸ hp
  have hk : 2*(K:ℝ)*(K-1:ℝ) ≤ (x.1:ℝ) := by
    rw [he]
    linarith only [large_cut hc,sq_nonneg (K:ℝ),Nat.cast_nonneg (α:=ℝ) K]
  have ht := (cut_bounds hd.le hu hn.le).2
  obtain ⟨r,law,inj⟩ := roots_exist (sys (x.1+1)) x.2
  have hz : ∀ u ∈ support x.2 (sieve W x), u ∉ support (cut δ x.2) (sieve W x) →
      valAt f x u = 0 := fun _ hr hn' => log_support t.vanishes hn hr hn'
  rw [alg,single_model ht hz r law inj]
  have b := h hw.ne' hx hk hn
  rw [Nat.floor_natCast] at b
  simp only [one_pow,one_mul] at b
  exact b r inj

theorem mass_cost (hp : 0 < d) (hD : 12*K^2 ≤ d) (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : 2*δ < 1) (s : Span) :
    Within d (fun x => (∑ n ∈ win s x.2, wgt W δ A f x n) / base K W x)
      (frac s * mean (squareTest f)) (frac s * (c₀ K / d)) := by
  refine perturb (multiply (frac_pos s) ((span_limit s).comp (toN d))
    (ordinary_cost hp hD hw sys t hd (by linarith))) (mass_error_zero d hd hu K W) ?_
  filter_upwards [(toN d).eventually (ordered s),base_positive d K W] with x hx hp
  let T := cut δ x.2
  let P := sieve W x
  let l := coefficients T P (valAt f x)
  have m := mass_error (sys (x.1+1)) l T hx
  have q : (∑ d ∈ support T P, |l d|) ≤
      (T:ℝ) * (harmonic T:ℝ)^K * size K T P := by
    simpa only [Fintype.card_fin,one_mul,size] using
      coefficient_total (T:=T) (P:=P) (y:=valAt f x) zero_le_one (fun _ _ => t.abs _)
  have h := m.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) q 2)
  have he : spanLen (lo s x.2) (hi s x.2)/x.2 *
      (alg W δ f ordinaryKernel x/(mainLog W x)^K) =
      spanLen (lo s x.2) (hi s x.2)/P * alg W δ f ordinaryKernel x/base K W x := by
    have pos := sieve_pos W x
    unfold base P
    field_simp
  simp only [Function.comp_apply]
  rw [he,← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right h hp.le

theorem single_cost (hp : 0 < d) (hD : 12*K^2 ≤ d) (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : 2*δ < 1/2) (s : Span) (i : Fin K) :
    Within d (fun x => (∑ n ∈ win s x.2, wgt W δ A f x n * prime (form A i n)) / base K W x)
      (frac s * mean (fun z => f z * integrate i f z)) (frac s * (c₁ K / d)) := by
  obtain ⟨θ,hθ,gθ⟩ := exists_between hu
  obtain ⟨c,hc,bv⟩ := single_log_saving (ι:=Fin K) gθ (16*K+1)
  have ha := (sys 0).slope i
  have hh : δ ≤ 1 := by linarith
  refine perturb (multiply (frac_pos s) (prime_factor d s W ha) (marked_cost hp hD hw sys t hd hh i))
     (prime_error_zero d hd hh hc.le K W s ha) ?_
  have ep := endpoint_control d s W ha hd (le_refl (0:ℝ)) (show 0+2*δ < θ by linarith)
  simp only [radius,zero_div,rpow_zero] at ep
  filter_upwards [(toN d).eventually (ordered s),base_positive d K W,log_large d,ep,
    (log_top d W).eventually (eventually_gt_atTop 0)] with x hx hp hn he hl
  have ht := (cut_bounds hd.le hh hn.le).2.trans (Nat.le_add_right x.2 s.shift)
  have h := bv (valAt f x) (sys (x.1+1)) ht hx (fun _ _ => t.abs _) he.1 he.2
  rw [Fintype.card_fin] at h
  have eq : factor s W (A i) x * (alg W δ f (primeKernel i) x/(mainLog W x)^(K+1)) =
      mainFactor (A i) (sieve W x) (lo s x.2) (hi s x.2) *
      alg W δ f (primeKernel i) x/base K W x := by
    have := sieve_pos W x
    unfold factor base
    rw [pow_succ]
    field_simp
  rw [eq,← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right h hp.le

end First

section Pairs
variable {f : V (k+2) → ℝ}
open private scale_identity from Erdos287.Scheme13PairModel

theorem principal_cost (d W k : ℕ) (hb : 0 < b) (m C : ℝ) :
    Tendsto (principalBound W k b m C) (slice d) (𝓝 (2/b*m + c₂ (k+2) b/d)) := by
  have h := (((tendsto_const_nhds (x:=m)).add (abel_zero d W (k+4) C)).add
    ((coeff_const d (2*(12*((k:ℝ)+2)^2))).mul ((whole_limit d W).pow (k+4)))).div
      (radius_limit d W hb.le) (by positivity)
  have e : (m + 2*(12*((k:ℝ)+2)^2)/d)/(b/2) = 2/b*m + c₂ (k+2) b/d := by
    unfold c₂
    push_cast
    ring
  rw [add_zero,one_pow,mul_one,e] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem principal_at (hp : 0 < d) (hc : 12*(k+2)^2 ≤ d) {A : Sites (Fin k) → ℕ} (hw : 0 < W)
    (sys : ∀ D, System A (preMod W D)) (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 2) :
    ∃ C, ∀ᶠ x in slice d, pairedForm W δ b f x ≤
      mainLog W x ^ (k+3) * principalBound W k b (mean (paired f)) C x := by
  obtain ⟨C,_,h⟩ := Scheme12Abel.main_to_C t.smooth zero_le_one t.bounds
  refine ⟨C,?_⟩
  filter_upwards [log_large d,index d,(log_top d W).eventually (eventually_gt_atTop 0)]
    with x hn he hl
  have hx : 0 < x.1 := he.symm ▸ hp
  have hcut : 12*((k:ℝ)+2)^2 ≤ (x.1:ℝ) := by
    rw [he]
    exact_mod_cast hc
  have hh := h (T:=cut δ x.2) (R:=radius b x.2) hw.ne' hx hn
  rw [Nat.floor_natCast] at hh
  obtain ⟨r,law,inj⟩ := roots_exist (sys (x.1+1)) x.2
  obtain ⟨hR,hRN⟩ := radius_bounds hb.le hb' hn.le
  have hdg := hh (sieve_pos W x) hl hcut (cut_bounds hd.le hu hn.le).2 hR hRN A r law inj
  exact hdg.trans_eq (scale_identity k _ _ _ _ _ hl)

set_option maxHeartbeats 2000000 in
theorem pair_error_at (d : ℕ) {A : Fin (k+2) → ℕ} (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hu : b+2*δ < 1/2) (s : Span)
    (e : Sites (Fin k) ≃ Fin (k+2)) :
    ∃ c > (0:ℝ), ∀ᶠ x in slice d, second s W δ A f (e none) (e (some none)) x ≤
      (mainFactor (A (e none)) (sieve W x) (lo s x.2) (hi s x.2) *
      pairedForm W δ b f x +
        (size (k+2) (cut δ x.2) (sieve W x))^2*c*
        errScale (16*(k+2)+1) (A (e none)) (lo s x.2) (hi s x.2)) / base (k+2) W x := by
  obtain ⟨θ,hθ,gθ⟩ := exists_between hu
  obtain ⟨c,hc,bv⟩ := pair_log_saving (ι:=Sites (Fin k)) gθ (16*(k+2)+1)
  have ha := (sys 0).slope (e none)
  refine ⟨c,hc,?_⟩
  filter_upwards [(toN d).eventually (ordered s),base_positive d (k+2) W,log_large d,
    endpoint_control d s W ha hd hb.le hθ] with x hx hp hn he
  have hL : x.2 ≤ lo s x.2 := Nat.le_add_right _ _
  have ht := (cut_bounds hd.le (by linarith) hn.le).2.trans hL
  obtain ⟨hR,hr⟩ := radius_bounds hb.le (by linarith) hn.le
  have h := bv (valPair f x) (system_comp (sys (x.1+1)) e)
    (show (none : Sites (Fin k)) ≠ some none by simp) ht hR (hr.trans hL) hx
      zero_le_one (fun _ _ => t.abs _) he.1 he.2
  unfold second
  apply div_le_div_of_nonneg_right _ hp.le
  simp_rw [pair_weight A e t W]
  simp only [Sites,Fintype.card_option,Fintype.card_fin,one_mul] at h
  exact h

set_option maxHeartbeats 1800000 in
theorem pair_cost (hp : 0 < d) (hD : 12*(k+2)^2 ≤ d) {A : Fin (k+2) → ℕ} (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hu : b+2*δ < 1/2) (s : Span)
    {i j : Fin (k+2)} (ne : i ≠ j) :
    ∃ g, Tendsto g (slice d) (𝓝 (frac s * (2/b*mean (paired f)+c₂ (k+2) b/d))) ∧
        ∀ᶠ x in slice d, second s W δ A f i j x ≤ g x := by
  obtain ⟨e,rfl,rfl⟩ := mark ne
  have ha := (sys 0).slope (e none)
  obtain ⟨C,main⟩ := principal_at hp hD hw (fun d => system_comp (sys d) e) t hd
    (by linarith) hb (by linarith)
  obtain ⟨c,hc,cost⟩ := pair_error_at d sys t hd hb hu s e
  have lim := ((prime_factor d s W ha).mul (principal_cost d W k hb (mean (paired f)) C)).add
    (prime_error_zero d hd (by linarith) hc.le (k+2) W s ha)
  rw [add_zero] at lim
  refine ⟨_,lim,?_⟩
  filter_upwards [(toN d).eventually (ordered s),base_positive d (k+2) W,main,cost,
    (log_top d W).eventually (eventually_gt_atTop 0)] with x hx hp hmain hcost hl
  apply hcost.trans
  rw [add_div]
  refine add_le_add ?_ le_rfl
  have hh := factor_nonneg (a:=A (e none)) (P:=sieve W x) hx
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmain hh) hp.le).trans_eq ?_
  unfold factor base
  rw [show k+3=k+2+1 by rfl, pow_succ (mainLog W x) (k+2),div_div_eq_mul_div]
  field_simp

end Pairs

/-- Divide through by the common mass without absorbing a cutoff
constant into the error tending to zero. -/
theorem ratio_cost {u : Stage → ℝ} {r c : ℝ} (hr : 0 < r) (hi : 0 < I)
    (v : Stage → ℝ) (q : Within d (fun x => u x/v x) (r*J) (r*(c/d)))
    (he : 0 < ε) :
    ∀ᶠ x in slice d, |u x/(v x*(r*I)) - J/I| ≤ c/I/d + ε := by
  obtain ⟨e,l,h⟩ := q
  have lim := l.div_const (r*I)
  rw [mul_div_mul_left _ _ hr.ne',show c/(d:ℝ)/I = c/I/d by ring] at lim
  filter_upwards [h,lim.eventually_le_const (lt_add_of_pos_right _ he)] with x hx he'
  refine le_trans ?_ he'
  have y := div_le_div_of_nonneg_right hx (mul_pos hr hi).le
  rw [← div_div,show J/I = (r*J)/(r*I) from (mul_div_mul_left _ _ hr.ne').symm,
    ← sub_div,abs_div,abs_of_pos (mul_pos hr hi)]
  exact y

theorem upper_cost {u : Stage → ℝ} {r c : ℝ} (hr : 0 < r) (hi : 0 < I)
    (v : Stage → ℝ)
    (q : ∃ g, Tendsto g (slice d) (𝓝 (r*(J+c/d))) ∧ ∀ᶠ x in slice d, u x/v x ≤ g x)
    (he : 0 < ε) :
    ∀ᶠ x in slice d, u x/(v x*(r*I)) ≤ J/I + (c/I/d + ε) := by
  obtain ⟨e,l,h⟩ := q
  have lim := l.div_const (r*I)
  rw [mul_div_mul_left _ _ hr.ne',add_div,show c/(d:ℝ)/I = c/I/d by ring] at lim
  filter_upwards [h,lim.eventually_le_const (lt_add_of_pos_right _ he)] with x hx he'
  rw [← add_assoc,← div_div]
  exact (div_le_div_of_nonneg_right hx (mul_pos hr hi).le).trans he'

theorem costs (hk : 2 ≤ K) (hb : 0 < b) (hu : b < 1/2) :
    c₀ K ≤ c₂ K b ∧ c₁ K ≤ c₂ K b := by
  have p : 2 ≤ (K:ℝ) := by exact_mod_cast hk
  have q : (4:ℝ) ≤ 2/b := (le_div_iff₀ hb).mpr (by linarith)
  have u := mul_le_mul_of_nonneg_right q (show 0 ≤ 24*(K:ℝ)^2 by positivity)
  have n : ((K*(K-1)/2:ℕ):ℝ) ≤ (K:ℝ)^2 := by
    exact_mod_cast (Nat.div_le_self _ _).trans
      (show K*(K-1) ≤ K^2 by rw [sq]; exact Nat.mul_le_mul_left K (Nat.sub_le _ _))
  unfold c₀ c₁ c₂
  constructor
  · linarith only [u,n,sq_nonneg (K:ℝ)]
  · nlinarith only [u,p,sq_nonneg (K:ℝ)]

def Precise (A : Fin G × Fin m → ℕ) (T : Finset ℕ) (d : ℕ)
    (b I J C ε : ℝ) (w : ℕ → ℝ) (H : ℝ) : Prop :=
  (0 < H ∧ ∀ n ∈ T, 0 ≤ w n) ∧
  |(∑ n ∈ T, w n)/H - 1| ≤ c₀ (G*m)/I/d + ε ∧
  (∀ g i, |(∑ n ∈ T, w n * (hit A n g i : ℝ))/H - J/I| ≤ c₁ (G*m)/I/d + ε) ∧
  (∀ g i j, i ≠ j → (∑ n ∈ T, w n * (hit A n g i : ℝ) *
    (hit A n g j : ℝ))/H ≤ (2/b)*C/I + (c₂ (G*m) b/I/d + ε))

variable {A : Fin G × Fin m → ℕ}

theorem trial_from_precise {T : Finset ℕ} {w : ℕ → ℝ} {H : ℝ}
    (hk : 2 ≤ G*m) (hb : 0 < b) (hu : b < 1/2) (hi : 0 < I)
    (e : Precise A T d b I J C ε w H) :
    Trial A T b I J C (c₂ (G*m) b/I/d+ε) w H := by
  obtain ⟨z,q⟩ := costs hk hb hu
  have cmp {x y : ℝ} (h : x ≤ y) : x/I/d+ε ≤ y/I/d+ε :=
    add_le_add (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hi.le)
      (Nat.cast_nonneg _)) le_rfl
  exact ⟨e.1,e.2.1.trans (cmp z),fun g i => (e.2.2.1 g i).trans (cmp q),e.2.2.2⟩

/- A single array with the literal fixed cutoff. The same polynomial
and the same denominator serve for every tolerance and every mark. -/
set_option maxHeartbeats 1800000 in
theorem fixed_estimates {f : V (k+2) → ℝ}
    (hk : G*m = k+2) (e : Fin (k+2) ≃ Fin G × Fin m)
    (hw : 0 < W) (sys : ∀ D, System (A ∘ e) (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hu : b+2*δ < 1/2)
    (hI : mean (squareTest f) = I) (hi : 0 < I)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (hC : mean (paired f) = C) (s : Span) (hD : 12*(k+2)^2 ≤ d) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Precise A (win s N) d b I J C ε
      (wgt W δ (A ∘ e) f (d,N)) (base (k+2) W (d,N) * (frac s * I)) := by
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hD
  let w := wgt W δ (A ∘ e) f
  let H := fun x => base (k+2) W x * (frac s * I)
  have fr := frac_pos s
  have ma : ∀ᶠ x in slice d,
      |(∑ n ∈ win s x.2, w x n)/H x - 1| ≤ c₀ (G*m)/I/d + ε := by
    have h := mass_cost hp hD hw sys t hd (by linarith) s
    rw [hI] at h
    have r := ratio_cost fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2, w x n) h he
    rw [div_self hi.ne'] at r
    rw [hk]
    exact r
  have si : ∀ᶠ x in slice d, ∀ g i,
      |(∑ n ∈ win s x.2, w x n * (hit A n g i:ℝ))/H x - J/I| ≤ c₁ (G*m)/I/d + ε := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => ?_
    simp_rw [hit_eq A e]
    have h := single_cost hp hD hw sys t hd (by linarith) s (e.symm (g,i))
    rw [hJ] at h
    rw [hk]
    exact ratio_cost fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2,
      w x n * prime (form (A ∘ e) (e.symm (g,i)) n)) h he
  have pa : ∀ᶠ x in slice d, ∀ g i j, i ≠ j →
      (∑ n ∈ win s x.2, w x n * (hit A n g i:ℝ)*(hit A n g j:ℝ))/H x ≤
      2/b*C/I + (c₂ (G*m) b/I/d + ε) := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i ≠ j
    · simp_rw [hit_eq A e]
      have h := pair_cost hp hD hw sys t hd hb hu s
        (e.symm.injective.ne (show (g,i) ≠ (g,j) by simp [ne]))
      rw [hC] at h
      have hh := upper_cost fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2,
        w x n * prime (form (A ∘ e) (e.symm (g,i)) n) *
          prime (form (A ∘ e) (e.symm (g,j)) n)) h he
      rw [hk]
      exact hh.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => False.elim (ne h)
  change ∀ᶠ x in slice d, Precise A (win s x.2) d b I J C ε (w x) (H x)
  filter_upwards [ma,si,pa,base_positive d (k+2) W] with x mass sing pair px
  exact ⟨⟨mul_pos px (mul_pos fr hi),fun n _ => common_nonneg _ _ _ _ _⟩,mass,sing,pair⟩

/-- Choose a single vanishing slack. No monotonicity or effective onset
for the predicate is required. -/
theorem slack {q : ℕ → ℝ → Prop} (h : ∀ ε > (0:ℝ), ∀ᶠ N in atTop, q N ε) :
    ∃ r : ℕ → ℝ, (∀ N, 0 < r N) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ᶠ N in atTop, q N (r N) := by
  let f := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hf (j) : 0 < f j := by unfold f; positivity
  let S := fun N : ℕ => insert 0 ((range (N+1)).filter (fun j => q N (f j)))
  have ne (N) : (S N).Nonempty := ⟨0,mem_insert_self _ _⟩
  let a := fun N => (S N).max' (ne N)
  have ha : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j,h _ (hf j)] with N hN hj
    exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩))
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa only [f,Function.comp_def,Nat.cast_add,Nat.cast_one,Nat.cast_succ] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  refine ⟨f ∘ a,fun N => hf _,ht.comp ha,?_⟩
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with N hN
  have b : a N ∈ S N := max'_mem _ (ne N)
  exact (mem_filter.mp ((mem_insert.mp b).resolve_left hN.ne')).2

/-- The base modulus and numbering of the sites may be chosen before
the span, test, radius and cutoff. -/
theorem uniform_cut (hk : 2 ≤ G*m) (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) :
    ∃ (e : Fin (G*m) ≃ Fin G × Fin m) (W : ℕ), 0 < W ∧
      (∀ D, System (A ∘ e) (preMod W D)) ∧
      ∀ (s : Span) (b δ : ℝ), 0 < b → 0 < δ → b+2*δ < 1/2 →
      ∀ n : ℕ, 0 < smoothValue (G*m) δ 0 n →
      ∀ d : ℕ, 12*(G*m)^2 ≤ d →
      ∃ r : ℕ → ℝ, (∀ N, 0 < r N) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ᶠ N : ℕ in atTop, let V := smoothValue (G*m) δ;
                          Precise A (win s N) d b (V 0 n) (V 1 n) (V 2 n) (r N)
                            (wgt W δ (A ∘ e) (scaledTest (G*m) δ n) (d,N))
                            (base (G*m) W (d,N) * (frac s * V 0 n)) := by
  obtain ⟨k,hk'⟩ : ∃ k, G*m = k+2 := ⟨G*m-2,by omega⟩
  rw [hk'] at hcap ⊢
  let e : Fin (k+2) ≃ Fin G × Fin m := Fintype.equivOfCardEq (by simp [hk'])
  obtain ⟨W,hW,sys⟩ := presieve_data (A:=A ∘ e) (fun z => hpos (e z)) (hinj.comp e.injective)
  refine ⟨e,W,hW,sys,?_⟩
  intro s b δ hb hd hu n hi d hD
  have h : δ ≤ 1 := by linarith
  have t : Test (scaledTest (k+2) δ n) δ :=
    ⟨scaled_c1 _ _ _,fun _ => scaled_bounds _,fun x e => scaled_symm x e,scaled_vanish hd hcap⟩
  exact slack (q:=fun N ε => Precise A (win s N) d b (smoothValue (k+2) δ 0 n)
    (smoothValue (k+2) δ 1 n) (smoothValue (k+2) δ 2 n) ε
    (wgt W δ (A ∘ e) (scaledTest (k+2) δ n) (d,N))
    (base (k+2) W (d,N) * (frac s * smoothValue (k+2) δ 0 n)))
    (fun _ he => fixed_estimates hk' e hW sys t hd hb hu (scaled_I hd h hcap) hi
      (scaled_J hd h hcap) (scaled_C hd h hcap) s hD he)

/-- Feed the bound with its actual presieve variable into the original
selection lemma. The only special case is a zero integral. -/
theorem quantitative_trials (s : Span)
    (hk : 2 ≤ G*m) (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hb : 0 < b) (hd : 0 < δ) (hu : b+2*δ < 1/2)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) :
    Trials A (win s) b δ := by
  obtain ⟨e,W,_,_,q⟩ := uniform_cut hk hpos hinj hcap
  refine Eventually.of_forall fun n => ?_
  dsimp only
  have non : 0 ≤ smoothValue (G*m) δ 0 n := by
    rw [← scaled_I hd (by linarith) hcap]
    exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  rcases non.eq_or_lt with h | hi
  · rw [← h]
    exact Scheme13FixedTrials.of_zero hpos s b _ _
  apply Scheme12Presieve.choose_presieve (B:=c₂ (G*m) b/smoothValue (G*m) δ 0 n)
  filter_upwards [eventually_ge_atTop (12*(G*m)^2)] with d hd'
  obtain ⟨r,_,lim,bnd⟩ := q s b δ hb hd hu n hi d hd'
  refine ⟨r,lim,?_⟩
  filter_upwards [bnd] with N hN
  exact ⟨_,_,trial_from_precise hk hb (by linarith) hi hN⟩

theorem sample_trials (hk : 2 ≤ G*m) (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hb : 0 < b) (hd : 0 < δ) (hu : b+2*δ < 1/2)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) :
    Trials A sampleWindow b δ :=
  quantitative_trials Scheme13FixedTrials.sample hk hpos hinj hb hd hu hcap

end
end Erdos287.Scheme13FixedCut
