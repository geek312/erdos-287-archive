import Erdos287.Scheme16MultiAux

/-! Three bootstrap steps suffice with the same constants as in the original cutoff. -/
namespace Erdos287.Scheme16Multi
open Real Finset Filter Scheme14Digit Scheme15Completion Scheme15Band
noncomputable section
set_option maxHeartbeats 2200000

variable {k : ℕ}

private theorem free_base (k : ℕ) {H : ℝ → ℝ} (t : Tendsto H atTop atTop) :
    ∀ᶠ p : ℕ in atTop, ∀ W : ℕ, H p ≤ (W:ℝ) →
      Base W ∧ FreeGrid k W (Nat.lcmUpto (cut W)) (κ W) ∧
      2 ≤ (W:ℝ)^((1:ℝ)/110) ∧ 1 ≤ log W := by
  have a := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((base.and (free_smooth_grid k)).and
    ((((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/110)).comp a).eventually_ge_atTop 2).and
      ((tendsto_log_atTop.comp a).eventually_ge_atTop 1)))
  filter_upwards [(t.comp a).eventually_ge_atTop K] with p h W lo
  obtain ⟨⟨b,g⟩,r,l⟩ := hK W (Nat.cast_le.mp (h.trans lo))
  exact ⟨b,g,r,l⟩

theorem free_initial : Stable k H₀ := by
  have t : Tendsto H₀ atTop atTop :=
    (tendsto_pow_atTop (show (11:ℕ)≠0 by decide)).comp tendsto_log_atTop
  apply free_threshold_of_local t
  filter_upwards [free_base k t,base_size] with p ok size hp W lo _ wp
  obtain ⟨b,g,_⟩ := ok W lo
  refine free_expansion (R:=∅) hp wp b g (by simp) (by simp)
    ((small_cut b).trans_le wp) (by simpa [modulus] using size W lo) ?_
  simpa using b.2.1.le

theorem free_bootstrap {H G : ℝ → ℝ} (growth : Growth H G) (prev : Stable k G) :
    Stable k H := by
  obtain ⟨C,cp,band⟩ := prime_band
  obtain ⟨N,hN⟩ := eventually_atTop.mp prev
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have l := tendsto_log_atTop.comp t
  have ll := tendsto_log_atTop.comp l
  apply free_threshold_of_local growth.1
  filter_upwards [band,free_base k growth.1,t.eventually growth.2,l.eventually_gt_atTop 1,
      l.eventually_ge_atTop N,ll.eventually_ge_atTop (8*C^2),
      t.eventually (log_powers_small 1 9 1 (by norm_num) (by norm_num))]
    with p bnd ok grow xp large xl high hp W lo hu wp
  change 1<log p at xp
  change (N:ℝ) ≤ log p at large
  change 9*(log p)^1 ≤ (p:ℝ)^(1:ℝ) at high
  rw [pow_one,Real.rpow_one] at high
  obtain ⟨b,g,big,wl⟩ := ok W lo
  have one : 1 ≤ (W:ℝ) := by exact_mod_cast (show 1≤W by have := b.1;omega)
  have top := hu.trans grow.2.1
  obtain ⟨small,sub⟩ := scale_cut big one (zero_lt_one.trans xp) top
  obtain ⟨R,pr,sz,cost⟩ := bnd
  have cutp : cut W < p := by exact_mod_cast (show (cut W:ℝ)<p by linarith only [small,xp,high])
  have outside : p ∉ R := fun e => by linarith only [(pr _ e).2.2,high,xp]
  refine free_expansion hp wp b g ?_ outside cutp (sz.trans large_modulus) ?_
  · intro r hr
    obtain ⟨prime,rl,rh⟩ := pr _ hr
    have above : cut W < r := by exact_mod_cast small.trans rl
    have rp := Nat.cast_pos (α:=ℝ) |>.mpr prime.pos
    refine ⟨prime,above,sub _ rl,hN r (by exact_mod_cast large.trans rl.le) prime _ ?_ ?_⟩
    · exact (le_div_iff₀ rp).mpr ((grow.2.2 _ rl rh).trans lo)
    exact (sub _ rl).trans_lt (Nat.cast_lt.mpr above)
  · exact (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ)≤2)).trans
      (scale_price cp xp xl wl top)

theorem free_fourth_cutoff : Stable k (fun x => F₀ x/4) :=
  free_bootstrap growth.2.2 (free_bootstrap growth.2.1 (free_bootstrap growth.1 free_initial))

end
end Erdos287.Scheme16Multi
