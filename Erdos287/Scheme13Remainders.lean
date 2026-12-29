import Erdos287.Scheme13Limits
import Erdos287.Scheme10MaynardRemainder

/-! Rounding and both BV endpoints vanish after dividing by the common mass scale. -/
namespace Erdos287.Scheme13Remainders
open Finset Filter Topology Real Erdos287GapTheory.AffineSieve
open Scheme13Window Scheme13Limits Scheme13BasicRows
open private harmonic_small mass_bound from Erdos287.Scheme10MaynardRemainder
open scoped Classical
noncomputable section

def base (K W : ℕ) (x : Stage) := (x.2:ℝ) * (mainLog W x)^K / sieve W x

theorem base_pos (K W : ℕ) : ∀ᶠ x in stages, 0 < base K W x := by
  filter_upwards [(mainLogTop W).eventually (eventually_gt_atTop 0),big_log] with x hx hn
  have := sieve_pos W x
  have hn' : 0 < (x.2:ℝ) := lt_trans zero_lt_one hn
  unfold base
  positivity

theorem size_bound {N T : ℕ} (K P : ℕ) (hn : 0 < N) (hl : 10 ≤ log N)
    (ht : 1 ≤ T) (hu : T ≤ N) :
    0 ≤ size K T P ∧ size K T P ≤ log N ^ (8*K) := by
  obtain ⟨hp,hm⟩ := mass_bound P hn hl ht hu
  have hlt : 0 ≤ log T := log_nonneg (by exact_mod_cast ht)
  have hlt' : log T ≤ log N := log_le_log (by exact_mod_cast ht) (by exact_mod_cast hu)
  have hh : (1+log T)^2 ≤ log N ^ 4 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  unfold size
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (log N ^ 4)^K*(log N ^ 4)^K := by gcongr
    _ = _ := by rw [← pow_mul,← pow_add,← Nat.add_mul]

theorem logPower {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Tendsto (fun n : ℕ => (log n)^m / (n:ℝ)^t) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).comp
    ((tendsto_rpow_atTop ht).comp castTop)).div_const (t^m)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,one_mul,add_zero,log_rpow (by positivity : 0 < (n:ℝ)),mul_pow]
  field_simp

theorem scaled_err {f : Stage → ℝ} {g : ℕ → ℝ} {K W : ℕ}
    (h : ∀ᶠ x in stages, 0 ≤ f x ∧ f x ≤ g x.2)
    (lim : Tendsto (fun n => g n/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun x => f x/base K W x) stages (𝓝 0) := by
  have he : Tendsto (fun x : Stage => g x.2/x.2*sieve W x) stages (𝓝 0) := by
    apply fixed
    intro d
    simpa only [zero_mul,sieve] using lim.mul_const (preMod W (d+1):ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [h,base_pos K W] with x hx hb using div_nonneg hx.1 hb.le
  filter_upwards [h,(mainLogTop W).eventually_ge_atTop 1,big_log] with x hx hl hn
  have := sieve_pos W x
  have nh : 0 < (x.2:ℝ) := lt_trans zero_lt_one hn
  have hp : 0 < mainLog W x := zero_lt_one.trans_le hl
  unfold base
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  · exact mul_nonneg (hx.1.trans hx.2) (by positivity)
  · exact hx.2
  · exact le_mul_of_one_le_right nh.le (one_le_pow₀ hl)

theorem mass_limit {δ : ℝ} (hd : 0 < δ) (hl : 2*δ < 1) (K W : ℕ) :
    Tendsto (fun x => ((cut δ x.2:ℝ) * (harmonic (cut δ x.2):ℝ)^K *
       size K (cut δ x.2) (sieve W x))^2 / base K W x) stages (𝓝 0) := by
  apply scaled_err (g:=fun n => ((n:ℝ)^δ)^2 * log n ^ (20*K))
  · filter_upwards [big_log,(logTop.comp nTop).eventually_ge_atTop 10] with x hn hlog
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

theorem endpoint_saving (k : ℕ) {x : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ n in atTop, n ≤ x n) (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (log n)^k * (x n/(log (x n))^(k+1)) / n) atTop (𝓝 0) := by
  have ht : Tendsto x atTop atTop := tendsto_atTop_mono' _ hn tendsto_id
  have h := (hx.div ((scaled_log ht hc hx).pow k) (by simp)).div_atTop
    (logTop.comp ht)
  apply h.congr
  intro n
  simp only [Function.comp_apply,Pi.div_apply,pow_succ,div_pow,div_div_eq_mul_div]
  ring

theorem prime_limit {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (K W : ℕ) (s : Span) {a : ℕ} (ha : 0 < a) :
    Tendsto (fun x => (size K (cut δ x.2) (sieve W x))^2*c*
       errScale (16*K+1) a (lo s x.2) (hi s x.2) / base K W x) stages (𝓝 0) := by
  apply scaled_err (g:=fun n => (log n)^(16*K)*c*errScale (16*K+1) a (lo s n) (hi s n))
  · filter_upwards [big_log,(logTop.comp nTop).eventually_ge_atTop 10,
      nTop.eventually (upper_big s ha)] with x hn hlog hu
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

end
end Erdos287.Scheme13Remainders
