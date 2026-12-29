import Erdos287.Scheme15BandOptions

/-! Cutoff for internal incompatible pairs of row sites in the
(M/8,M] family of Note IV. The entropy exception list is independent
of the row, the sites and any witness path. -/
namespace Erdos287.Scheme15Band
open Filter Real Finset Scheme15Pin Scheme9Paths Scheme13EntropyTheta Scheme13Subpower
noncomputable section
set_option maxHeartbeats 1500000

theorem monotone_cutoff : ∀ᶠ p : ℕ in atTop, ∀ M : ℕ, p≤M → F₀ p ≤ F₀ M := by
  filter_upwards [xt.eventually_gt_atTop 0,yt.eventually_gt_atTop 0,
    zt.eventually_gt_atTop 0,eventually_gt_atTop 0] with p l h t n M mp
  have x1 : log p ≤ log M := log_le_log (by positivity) (Nat.cast_le.mpr mp)
  have x2 := log_le_log l x1
  have x3 := log_le_log h x2
  change 0 < log p at l
  change 0 < log (log p) at h
  change 0 < log (log (log p)) at t
  unfold F₀
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left x1 (by norm_num)) x2 h.le
    (mul_nonneg (by norm_num) (l.le.trans x1))) (pow_le_pow_left₀ t.le x3 _)
    (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (l.le.trans x1)) (h.le.trans x2))

theorem upper_band {ε : ℝ} (he : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∃ B : Finset ℕ, (B.card:ℝ) ≤ (M:ℝ)^ε ∧
      ∀ p i j : ℕ, p.Prime → M<p^2 → Conflict M p i j →
        (M:ℝ)/F₀ M < p ∧ (p ∉ B → (p:ℝ) ≤ (M:ℝ)/threshold M) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp monotone_cutoff
  filter_upwards [eventually_ge_atTop (N^2),conflict_short,bill he,Scheme13Subpower.range,
    xt.eventually_gt_atTop 0,yt.eventually_gt_atTop 0,wt.eventually_gt_atTop 0]
    with M big short cost data xl yl wl
  let t := 3*trunc M
  let B := entropyList M t
  have tp : 0<t := Nat.mul_pos (by norm_num) data.1
  have tr : (1:ℝ) ≤ t := by exact_mod_cast tp
  have card : (B.card:ℝ) ≤ (M:ℝ)^ε := by
    change (2:ℝ)*B.card*(t:ℝ) ≤ (M:ℝ)^ε at cost
    refine le_trans ?_ cost
    exact (le_mul_of_one_le_left (by positivity : 0≤(B.card:ℝ)) (by norm_num : (1:ℝ)≤2)).trans
      (le_mul_of_one_le_right (by positivity) tr)
  refine ⟨B,card,?_⟩
  intro p i j hp mp bad
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have pm : p≤M := by
    obtain ⟨S,s,h⟩ := bad.1
    have a := (site_iff hp).mp ((arith_mem.mp s).1 h)
    have ip : 0 < i := Nat.pos_of_ne_zero (by intro e; simp [e] at a)
    exact (Nat.le_mul_of_pos_right p ip).trans a.2
  have np : N ≤ p := by
    by_contra! h
    exact mp.not_ge ((Nat.pow_le_pow_left h.le 2).trans big)
  have v := (short p i j hp mp bad).trans_le (hN p np M pm)
  have fp : 0 < F₀ M := (div_nonneg (Nat.cast_nonneg _) pp.le).trans_lt v
  refine ⟨(div_lt_iff₀ fp).mpr (by rw [mul_comm];exact (div_lt_iff₀ pp).mp v),?_⟩
  intro out
  have ht : 0 < threshold M := by unfold threshold;positivity
  rw [le_div_iff₀ ht]
  by_contra! q
  have ut : threshold M ≤ (t:ℝ) := by simpa [t] using data.2.1
  have f : (M:ℝ) < p*(t:ℝ) := q.trans_le (mul_le_mul_of_nonneg_left ut pp.le)
  exact out (conflict_list hp mp tp ((Nat.div_lt_iff_lt_mul tp).mpr (by exact_mod_cast f)) bad)

end
end Erdos287.Scheme15Band
