import Erdos287.Scheme12Bands
import Erdos287.Scheme11EntropyScale
import Erdos287.Scheme11Truncation

/-! Common omissions in arbitrary fixed bands above 1/e. At the longer
entropy cutoff the entire band estimate loses at most M/log M when the
multiples of primes from the entropy list are removed. -/
namespace Erdos287.Scheme12LongBands
open Finset Filter Real Scheme9Paths Scheme11EntropyScale
open scoped Topology

private def excluded (M T : ℕ) :=
  (entropyList M (3*T) ×ˢ Icc 1 (3*T)).image (fun z => z.2*z.1)

private theorem excluded_size {M T : ℕ} (ht : (3*T)^2 < M)
    (hc : (entropyList M (3*T)).card^4 ≤ M)
    (hl : log (M:ℝ) ^ 4 ≤ M) (hp : 0 < log (M:ℝ)) :
    ((excluded M T).card:ℝ)*log M ≤ M := by
  let c := (entropyList M (3*T)).card
  have hb : (excluded M T).card ≤ c * (3*T) := by
    unfold excluded
    exact card_image_le.trans (by rw [card_product,Nat.card_Icc]; simp [c])
  have hu : ((3*T:ℕ):ℝ)^2 ≤ M := by exact_mod_cast ht.le
  have hv : (c:ℝ)^4 ≤ M := by exact_mod_cast hc
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  calc
    _ ≤ ((c:ℝ)*((3*T:ℕ):ℝ)*log M)^4 := by
      have hbr : ((excluded M T).card:ℝ) ≤ (c:ℝ)*((3*T:ℕ):ℝ) := by exact_mod_cast hb
      gcongr
    _ = (c:ℝ)^4 * (((3*T:ℕ):ℝ)^2)^2 * log M ^ 4 := by ring
    _ ≤ (M:ℝ) * (M:ℝ)^2 * M := by gcongr
    _ = (M:ℝ)^4 := by ring

private theorem forced_list {A : Finset ℕ} {M T n p : ℕ} (ha : IsExceptionalSet A)
    (hm : A.max' ha.nonempty = M) (ht : (3*T)^2 < M) (tp : 0 < T)
    (hn : n ∈ A) (hp : p.Prime) (hd : p ∣ n) (hl : M < 3*T*p) :
    n ∈ excluded M T := by
  have b (a : ℕ) (h : a ∈ A) : 0 < a ∧ a ≤ M :=
    ⟨lt_of_lt_of_le (by decide : 0 < 2) (ha.two_le a h), (A.le_max' a h).trans_eq hm⟩
  have t : 0 < 3*T := by positivity
  have hmp : M < p*(3*T) := by rw [mul_comm]; exact hl
  have lp : M/(3*T) < p := (Nat.div_lt_iff_lt_mul t).mpr hmp
  have he := entropy_of_hit b ha.sum_inv_eq_one t ht hp lp hn hd
  have jlo : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (b n hn).1 hd) hp.pos
  have jhi : n/p < 3*T := by
    rw [Nat.div_lt_iff_lt_mul hp.pos,mul_comm]
    exact (b n hn).2.trans_lt hmp
  exact mem_image.mpr ⟨(p,n/p),mem_product.mpr ⟨he,mem_Icc.mpr ⟨jlo,jhi.le⟩⟩,
    Nat.div_mul_cancel hd⟩


/-- The cutoff is T(M) = floor(log M loglog M / (logloglog M)^2).
The error allowance for the whole list of discarded multiples is independent
of the endpoints and the density parameter. -/
theorem band_holes_explicit {a b c : ℝ} (ha : 1/3 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ, (∀ n ∈ H, a*M < (n:ℝ) ∧ (n:ℝ) ≤ b*M) ∧
      c*(b-a)*M*log (T M+1:ℝ)/log M - M/log (M:ℝ) ≤ (H.card:ℝ) ∧
      ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → Disjoint H A := by
  obtain ⟨N₀,hu⟩ := Scheme12Bands.many_holes ha hab hb hc hc1
  have mt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have q : Tendsto (fun n : ℕ => log (n:ℝ)^4 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp mt
  filter_upwards [eventually_gt_atTop 1, q.eventually_lt_const zero_lt_one,
    scales N₀, list_small] with M hm hs scale hlist
  have hm' : (1:ℝ) < M := by exact_mod_cast hm
  have hl := log_pos hm'
  have hs' : log (M:ℝ)^4 ≤ M := by
    simpa only [one_mul] using ((div_lt_iff₀ (zero_lt_one.trans hm')).mp hs).le
  obtain ⟨tp,hN,ht,_⟩ := scale
  obtain ⟨D,hD,htotal⟩ := hu M (T M) tp hN ht
  refine ⟨D \ excluded M (T M),?_,?_,?_⟩
  · intro n hn
    obtain ⟨lo,hi,_⟩ := hD n (mem_sdiff.mp hn).1
    exact ⟨lo,hi⟩
  · have hd := excluded_size ht hlist hs' hl
    have hcard : D.card ≤ (D \ excluded M (T M)).card + (excluded M (T M)).card := by
      have eq := card_sdiff_add_card_inter D (excluded M (T M))
      have small := card_le_card (inter_subset_right (s₁ := D) (s₂ := excluded M (T M)))
      omega
    have hcr : (D.card:ℝ) ≤ ((D \ excluded M (T M)).card:ℝ) + (excluded M (T M)).card :=
      by exact_mod_cast hcard
    rw [← sub_div,div_le_iff₀ hl]
    linarith only [htotal,hd,mul_le_mul_of_nonneg_right hcr hl.le]
  · intro A h hmax
    refine disjoint_left.mpr ?_
    intro n hn hnA
    obtain ⟨hnd,hout⟩ := mem_sdiff.mp hn
    obtain ⟨_,_,p,hp,hd,hp'⟩ := hD n hnd
    exact hout (forced_list h hmax ht tp hnA hp hd hp')

theorem band_holes {a b c : ℝ} (ha : Real.exp (-1) < a) (hab : a < b)
    (hb : b ≤ 1) (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ, (∀ n ∈ H, a*M < (n:ℝ) ∧ (n:ℝ) ≤ b*M) ∧
      c*(b-a)*M*Scheme11Truncation.rate M ≤ (H.card:ℝ) ∧
      ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → Disjoint H A := by
  have low : 1/3 ≤ a := by
    apply le_trans _ ha.le
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_d9])
  obtain ⟨r,cr,ru⟩ := exists_between hc1
  have rp := hc.trans cr
  have gap := mul_pos (sub_pos.mpr cr) (sub_pos.mpr hab)
  have mt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ll := tendsto_log_atTop.comp (tendsto_log_atTop.comp mt)
  filter_upwards [band_holes_explicit low hab hb rp ru, scales 0, eventually_gt_atTop 1,
    ll.eventually_ge_atTop (1/((r-c)*(b-a)))] with M bound scale hm hs
  obtain ⟨H,hi,size,miss⟩ := bound
  refine ⟨H,hi,le_trans ?_ size,miss⟩
  have h : 0 < log (M:ℝ) := log_pos (by exact_mod_cast hm)
  have hlog : log (log M) ≤ log (T M+1:ℝ) := log_le_log h
    (scale.2.2.2.trans (le_add_of_nonneg_right zero_le_one))
  have h₁ := mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (mul_nonneg rp.le (sub_nonneg.mpr hab.le)) (Nat.cast_nonneg M))
  have h₂ := mul_le_mul_of_nonneg_left ((div_le_iff₀ gap).mp hs) (Nat.cast_nonneg M)
  unfold Scheme11Truncation.rate
  rw [← mul_div_assoc,← sub_div]
  apply div_le_div_of_nonneg_right _ h.le
  simp only [Function.comp_apply] at h₂
  linarith only [h₁,h₂]



/-- Before the explicit M/log M cost, the logarithm of the cutoff
contains a second term, reduced by twice the next iterated logarithm. -/
theorem cutoff_gain : ∀ᶠ M : ℕ in atTop,
    log (log M) + log (log (log M)) - 2*log (log (log (log M))) ≤
      log (T M+1:ℝ) := by
  have mt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lt := tendsto_log_atTop.comp mt
  have ll := tendsto_log_atTop.comp lt
  have lll := tendsto_log_atTop.comp ll
  filter_upwards [lt.eventually_gt_atTop 0,ll.eventually_gt_atTop 0,
    lll.eventually_gt_atTop 0] with M hx hy hz
  change 0 < log M at hx
  change 0 < log (log M) at hy
  change 0 < log (log (log M)) at hz
  let x := log M * log (log M) / log (log (log M))^2
  have xp : 0 < x := by unfold x; positivity
  have h : log x ≤ log (T M+1:ℝ) := log_le_log xp (Nat.lt_floor_add_one x).le
  unfold x at h
  rw [log_div (mul_pos hx hy).ne' (pow_pos hz _).ne',log_mul hx.ne' hy.ne',
    log_pow,Nat.cast_ofNat] at h
  exact h

end Erdos287.Scheme12LongBands
