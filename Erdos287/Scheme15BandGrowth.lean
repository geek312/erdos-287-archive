import Erdos287.Scheme15BandDefs

/-! Uniformity of the three logarithmic thresholds on the moving
range log x < r ≤ 8 log x. -/
namespace Erdos287.Scheme15Band
open Real Filter
noncomputable section
set_option maxHeartbeats 1200000

theorem log_powers_small (k : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, a * (log x)^k ≤ x^b := by
  have sm := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hb).bound (inv_pos.mpr ha)
  filter_upwards [eventually_ge_atTop 2,sm] with x hx h
  have xp : 0 < x := by linarith
  have y := log_pos (show 1 < x by linarith)
  simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_pos (pow_pos y _),
    abs_of_pos (Real.rpow_pos_of_pos xp _)] at h
  exact (le_inv_mul_iff₀ ha).mp h

theorem log_step {x r : ℝ} (hx : 8 ≤ x) (lo : x < r) (hi : r ≤ 8*x) :
    log x < log r ∧ log r ≤ 2*log x := by
  have hp : 0<x := by linarith
  refine ⟨Real.log_lt_log hp lo,?_⟩
  rw [two_mul, ← Real.log_mul hp.ne' hp.ne']
  exact Real.log_le_log (hp.trans lo) (hi.trans (mul_le_mul_of_nonneg_right hx hp.le))

theorem log_envelope :
    ∀ᶠ x : ℝ in atTop,
      8 ≤ log x ∧ 10^7 ≤ log (log x) ∧ 10^7 ≤ log (log (log x)) ∧
      (log (log (log (log x))))^13 ≤ log (log (log x)) ∧
      48*log x*(log (log x))^14 ≤ (log x)^((11:ℝ)/10) := by
  have one := tendsto_log_atTop
  have two := one.comp one
  have three := one.comp two
  filter_upwards [one.eventually_ge_atTop 8, two.eventually_ge_atTop (10^7),
    three.eventually_ge_atTop (10^7),
    three.eventually (log_powers_small 13 1 1 (by norm_num) (by norm_num)),
    one.eventually (log_powers_small 14 48 (1/10) (by norm_num) (by norm_num))]
      with x hx hy hz ht hu
  refine ⟨hx,hy,hz,by simpa using ht,?_⟩
  have xp : 0 < log x := by linarith
  rw [show (11:ℝ)/10=1+1/10 by norm_num,Real.rpow_add xp,Real.rpow_one]
  rw [mul_comm 48,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu xp.le

theorem growth_of_bounds {H G : ℝ → ℝ}
    (ok : ∀ᶠ x : ℝ in atTop, log x ≤ H x ∧ 3*H x ≤ (log x)^((11:ℝ)/10) ∧
      ∀ r : ℝ, log x < r → r ≤ 8*log x → G r * r ≤ H x) : Growth H G :=
  ⟨tendsto_atTop_mono' atTop (ok.mono (fun _ h => h.1)) tendsto_log_atTop,ok⟩

theorem growth : Growth H₁ H₀ ∧ Growth H₂ H₁ ∧ Growth (fun x => F₀ x/4) H₂ := by
  refine ⟨growth_of_bounds ?_,growth_of_bounds ?_,growth_of_bounds ?_⟩
  · filter_upwards [log_envelope] with x h
    obtain ⟨a,b,_,_,up⟩ := h
    have ap : 0 < log x := by linarith
    have bp : 1 ≤ log (log x) := by linarith
    unfold H₁
    refine ⟨?_,le_trans ?_ up,?_⟩
    · nlinarith only [ap,mul_le_mul_of_nonneg_left (one_le_pow₀ bp (n:=12)) ap.le]
    · rw [← mul_assoc,← mul_assoc,show (3:ℝ)*16=48 by norm_num]
      gcongr
      norm_num
    intro r lo hi
    have rp₀ : 0 < r := ap.trans lo
    obtain ⟨_,hr⟩ := log_step a lo hi
    have rp := Real.log_pos (show 1 < r by linarith)
    unfold H₀
    calc
      _ ≤ (2*log (log x))^11*(8*log x) := by gcongr
      _ = 16*log x*(log (log x))^11 * 1024 := by ring
      _ ≤ 16*log x*(log (log x))^11 * log (log x) := by gcongr; linarith
      _ = _ := by ring
  · filter_upwards [log_envelope] with x h
    obtain ⟨a,b,c,_,up⟩ := h
    have ap : 0 < log x := by linarith
    have bp : 1 ≤ log (log x) := by linarith
    have cp : 1 ≤ log (log (log x)) := by linarith
    have zz := Real.log_le_self (show 0 ≤ log (log x) by linarith)
    unfold H₂
    refine ⟨?_,le_trans ?_ up,?_⟩
    · have v := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le bp (one_le_pow₀ cp (n:=13))) ap.le
      linarith
    · calc
        _ ≤ 3*(16*log x*log (log x)*(log (log x))^13) := by gcongr
        _ = _ := by ring
    intro r lo hi
    have rp₀ : 0 < r := ap.trans lo
    obtain ⟨l,u⟩ := log_step a lo hi
    obtain ⟨_,v⟩ := log_step (by linarith) l (by linarith)
    have r1 : 0 < log r := by linarith
    have rp₂ : 0 < log (log r) := by linarith
    unfold H₁
    calc
      _ ≤ 16*(2*log (log x))*(2*log (log (log x)))^12*(8*log x) := by gcongr
      _ = 16*log x*log (log x)*(log (log (log x)))^12 * 65536 := by ring
      _ ≤ 16*log x*log (log x)*(log (log (log x)))^12 * log (log (log x)) := by
        gcongr
        linarith
      _ = _ := by ring
  · filter_upwards [log_envelope] with x h
    obtain ⟨a,b,c,w,up⟩ := h
    have ap : 0 < log x := by linarith
    have bp : 1 ≤ log (log x) := by linarith
    have cp : 1 ≤ log (log (log x)) := by linarith
    have zz := Real.log_le_self (show 0 ≤ log (log x) by linarith)
    unfold F₀
    refine ⟨?_,le_trans ?_ up,?_⟩
    · have v := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le bp (one_le_pow₀ cp (n:=4))) ap.le
      linarith
    · have cz : (log (log (log x)))^4 ≤ (log (log x))^13 :=
        (pow_le_pow_left₀ (by linarith) zz 4).trans (pow_le_pow_right₀ bp (by decide))
      have v := mul_le_mul_of_nonneg_left cz (show 0 ≤ log x * log (log x) by positivity)
      nlinarith only [v,show 0 ≤ log x * (log (log x))^14 by positivity]
    intro r lo hi
    have rp₀ : 0 < r := ap.trans lo
    obtain ⟨l,u⟩ := log_step a lo hi
    obtain ⟨l',v⟩ := log_step (by linarith) l (by linarith)
    obtain ⟨_,u'⟩ := log_step (by linarith) l' (by linarith)
    have r1 : 0 < log r := by linarith
    have r2 : 0 < log (log r) := by linarith
    have r3 := Real.log_pos (show 1 < log (log r) by linarith)
    have wp := Real.log_pos (show 1 < log (log (log x)) by linarith)
    unfold H₂
    calc
      _ ≤ 16*(2*log (log x))*(2*log (log (log x)))*
          (2*log (log (log (log x))))^13*(8*log x) := by gcongr
      _ = 4*log x*log (log x)*log (log (log x))*(log (log (log (log x))))^13 *
          1048576 := by ring
      _ ≤ 4*log x*log (log x)*log (log (log x))*log (log (log x)) *
          (log (log (log x)))^2 := by
        have big : 1048576 ≤ (log (log (log x)))^2 := by nlinarith
        gcongr
      _ = _ := by ring

end
end Erdos287.Scheme15Band
