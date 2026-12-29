import Erdos287.Scheme13BasicRows
import Erdos287.Scheme10MaynardMass

/-! Prime mass in a fixed proportional interval, with both integer endpoints. -/
namespace Erdos287.Scheme13Window
open Finset Real Filter Topology Erdos287GapTheory Erdos287GapTheory.AffineSieve
open Scheme12AuxRows Scheme13BasicRows
noncomputable section

structure Span where
  shift : ℕ
  D : ℕ
  pos : 0 < D

def lo (s : Span) (N : ℕ) := N + s.shift
def hi (s : Span) (N : ℕ) := (s.D+1)*N/s.D
def win (s : Span) (N : ℕ) := Icc (lo s N) (hi s N)
def frac (s : Span) := 1 / (s.D:ℝ)
def scale (P N : ℕ) := residueDensity P * log N

theorem frac_pos (s : Span) : 0 < frac s := by
  have := s.pos
  unfold frac; positivity

theorem castTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
theorem logTop : Tendsto (fun N : ℕ => log N) atTop atTop := tendsto_log_atTop.comp castTop

theorem density_pos {P : ℕ} (hP : 0 < P) : 0 < residueDensity P := by
  have := Nat.totient_pos.mpr hP
  unfold residueDensity; positivity

theorem scaleTop {P : ℕ} (hP : 0 < P) : Tendsto (scale P) atTop atTop :=
  logTop.const_mul_atTop (density_pos hP)

theorem lo_limit (s : Span) : Tendsto (fun N : ℕ => (lo s N:ℝ)/N) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x:=(1:ℝ)) |>.add (castTop.const_div_atTop (s.shift:ℝ))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  simp only [lo,Nat.cast_add]
  field_simp

theorem hi_limit (s : Span) : Tendsto (fun N : ℕ => (hi s N:ℝ)/N) atTop (𝓝 (1+frac s)) := by
  have hp := s.pos
  have hd : 0 < (s.D:ℝ) := by exact_mod_cast hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => (1+frac s)-1/(n:ℝ)) atTop (𝓝 (1+frac s)) from
      by simpa using (tendsto_const_nhds (x:=(1+frac s))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hn
    have h : ((s.D:ℝ)+1)*N < (s.D:ℝ)*(hi s N + 1:ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ ((s.D+1)*N) hp
    unfold frac
    field_simp
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with N hn
    have h : (hi s N:ℝ)*s.D ≤ ((s.D:ℝ)+1)*N := by
      exact_mod_cast Nat.div_mul_le_self ((s.D+1)*N) s.D
    unfold frac
    field_simp
    nlinarith

theorem ordered (s : Span) : ∀ᶠ N in atTop, lo s N ≤ hi s N := by
  have h := (lo_limit s).eventually_lt (hi_limit s) (by linarith [frac_pos s])
  filter_upwards [h] with N hN
  exact Nat.cast_le.mp (le_of_not_gt fun he =>
    (not_lt_of_ge (div_le_div_of_nonneg_right he.le (Nat.cast_nonneg (α:=ℝ) N))) hN)

theorem span_limit (s : Span) :
    Tendsto (fun N : ℕ => spanLen (lo s N) (hi s N)/N) atTop (𝓝 (frac s)) := by
  have h := ((hi_limit s).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))).sub (lo_limit s)
  rw [add_zero,add_sub_cancel_left] at h
  simpa only [spanLen,sub_div,add_div,Pi.sub_apply,Pi.add_apply] using h

theorem upper_limit (s : Span) (a : ℕ) :
    Tendsto (fun N : ℕ => ((a*hi s N+1:ℕ):ℝ)/N) atTop (𝓝 (a*(1+frac s))) := by
  have h := ((hi_limit s).const_mul (a:ℝ)).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [add_zero] at h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_div,mul_div_assoc,Pi.add_apply] using h

theorem lower_limit (s : Span) (a : ℕ) :
    Tendsto (fun N : ℕ => ((a*lo s N:ℕ):ℝ)/N) atTop (𝓝 (a:ℝ)) := by
  simpa only [Nat.cast_mul,mul_div_assoc,mul_one] using (lo_limit s).const_mul (a:ℝ)

theorem theta_lower {U L : ℕ} (hl : 0 < L) (h : L ≤ U) :
    ((U.primeCounting:ℝ)-L.primeCounting)*log L ≤ Chebyshev.theta U - Chebyshev.theta L := by
  have sub : L.primesLE ⊆ U.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log,
    ←sum_sdiff_eq_sub sub]
  calc
    _ = ∑ _p ∈ U.primesLE \ L.primesLE, log L := by
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
        Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨u,v⟩ := mem_sdiff.mp hp
      have le : L ≤ p := le_of_not_ge (fun e => v (Nat.mem_primesLE.mpr
        ⟨e, Nat.prime_of_mem_primesLE u⟩))
      exact Real.log_le_log (by exact_mod_cast hl) (by exact_mod_cast le)

theorem theta_limit : Tendsto (fun n : ℕ => Chebyshev.theta n/(n:ℝ)) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [Scheme10Mass.theta_error (half_pos he),eventually_gt_atTop 0] with n h hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq, div_sub_one hp.ne', abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp |>.mpr h).trans_lt (half_lt_self he)

variable {x : ℕ → ℕ} {c : ℝ}

theorem scaled_theta (ht : Tendsto x atTop atTop)
    (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Chebyshev.theta (x n)/(n:ℝ)) atTop (𝓝 c) := by
  have h := (theta_limit.comp ht).mul hx
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply]
  field_simp

theorem scaled_log (ht : Tendsto x atTop atTop) (hc : 0 < c)
    (hx : Tendsto (fun n => (x n:ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => log (x n)/log n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add ((hx.log hc.ne').div_atTop logTop)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with n hn hp
  have hl := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hp)
  simp only [log_div (by positivity : (x n:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
  field_simp; ring

theorem lower_big (s : Span) {a : ℕ} (ha : 0 < a) (N : ℕ) : N ≤ a*lo s N :=
  (Nat.le_add_right N s.shift).trans (Nat.le_mul_of_pos_left _ ha)

theorem upper_big (s : Span) {a : ℕ} (ha : 0 < a) : ∀ᶠ N in atTop, N ≤ a*hi s N+1 := by
  filter_upwards [ordered s] with n hn
  exact (lower_big s ha n).trans ((Nat.mul_le_mul_left _ hn).trans (Nat.le_succ _))

theorem prime_window (s : Span) {a : ℕ} (ha : 0 < a) :
    Tendsto (fun N : ℕ =>
     ((((a*hi s N+1).primeCounting:ℝ)-(a*lo s N).primeCounting)*log N)/N)
     atTop (𝓝 (a*frac s)) := by
  let u := fun N => a*hi s N+1
  let v := fun N => a*lo s N
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono' _
    (show ∀ᶠ n in atTop, id n ≤ u n from upper_big s ha) tendsto_id
  have hs : Tendsto v atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall (fun n => lower_big s ha n)) tendsto_id
  have h := (scaled_theta ht (upper_limit s a)).sub (scaled_theta hs (lower_limit s a))
  rw [show (a:ℝ)*(1+frac s) - a = a*frac s by ring] at h
  have f := frac_pos s
  have g := h.div (scaled_log ht (by positivity) (upper_limit s a)) one_ne_zero
  have k := h.div (scaled_log hs (by positivity) (lower_limit s a)) one_ne_zero
  rw [div_one] at g k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g k ?_ ?_
  · filter_upwards [ordered s,ht.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1]
      with n hn hu hp
    have h1 := Real.log_pos (show 1 < (u n:ℝ) by exact_mod_cast hu)
    have h2 := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hp)
    have h3 := Scheme10Mass.theta_window (show v n ≤ u n from
      (Nat.mul_le_mul_left a hn).trans (Nat.le_succ _))
    change (Chebyshev.theta (u n)/n - Chebyshev.theta (v n)/n)/(log (u n)/log n) ≤
      (((u n).primeCounting:ℝ)-(v n).primeCounting)*log n/n
    rw [← sub_div]
    field_simp
    simpa only [mul_comm] using h3
  · filter_upwards [ordered s,hs.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1]
      with n hn hv hp
    have h1 := Real.log_pos (show 1 < (v n:ℝ) by exact_mod_cast hv)
    have h2 := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hp)
    have h3 := theta_lower (show 0 < v n by omega) (show v n ≤ u n from
      (Nat.mul_le_mul_left a hn).trans (Nat.le_succ _))
    change (((u n).primeCounting:ℝ)-(v n).primeCounting)*log n/n ≤
      (Chebyshev.theta (u n)/n - Chebyshev.theta (v n)/n)/(log (v n)/log n)
    rw [← sub_div]
    field_simp
    exact h3

theorem main_limit (s : Span) {a P : ℕ} (ha : 0 < a) (hp : 0 < P) :
    Tendsto (fun n : ℕ => mainFactor a P (lo s n) (hi s n) * P * scale P n / n)
      atTop (𝓝 (frac s)) := by
  have h := (prime_window s ha).div_const (a:ℝ)
  rw [mul_div_cancel_left₀ _ (by positivity : (a:ℝ) ≠ 0)] at h
  have := Nat.totient_pos.mpr hp
  apply h.congr
  intro n
  unfold mainFactor scale residueDensity
  field_simp


end
end Erdos287.Scheme13Window
