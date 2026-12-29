import Erdos287.Scheme16PinDefs

/-! Row choices and a scaled correction grid. -/
namespace Erdos287.Scheme16Pin
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
noncomputable section
set_option maxHeartbeats 1500000

open ArithmeticFunction hiding log
open scoped Classical

variable {M d W t p b C : ℕ}

theorem on_scales {P : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, P n) :
    ∀ᶠ M : ℕ in atTop, ∀ d W, Scale M d W → P W := by
  obtain ⟨n,h⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop ((6*n+6)^2)] with M big d W scale
  have v := (Nat.le_sqrt'.mpr big).trans scale.rise
  exact h W (by omega)

theorem log_room (hc : 0 < C) :
    ∀ᶠ V : ℕ in atTop, 4*(2*C)*(budget (2*C)+1) ≤ V ∧
      ∀ p : ℕ, p.Prime → p ≤ V → 2*C*((Nat.log 2 p+1)*budget (2*C)) ≤ V := by
  let B : ℝ := 8*C*budget (2*C)
  have bp : 0<B := by unfold B budget;positivity
  have e := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).def (one_div_pos.mpr bp)
  filter_upwards [eventually_ge_atTop (4*(2*C)*(budget (2*C)+1)),
    tendsto_natCast_atTop_atTop.eventually e] with V big little
  refine ⟨big,?_⟩
  intro p pr pv
  simp only [Real.norm_eq_abs,abs_of_nonneg (log_natCast_nonneg V),Real.rpow_one,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) V),one_div,inv_mul_eq_div] at little
  have ln := log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr pv)
  have low := mul_le_mul_of_nonneg_right (bits_cost pr)
    (show 0 ≤ (2:ℝ)*C*(budget (2*C):ℝ) by positivity)
  have high := mul_le_mul_of_nonneg_right ln bp.le
  have endp : 2*(C:ℝ)*(((Nat.log 2 p+1:ℕ):ℝ)*budget (2*C)) ≤ V := by
    unfold B at *
    linarith only [low,high,(le_div_iff₀ bp).mp little]
  exact_mod_cast endp

def Ample (C M W : ℕ) :=
  ∀ (p b : ℕ), p.Prime → cut W < p^(b+1) → p^(b+1) ≤ Nat.sqrt M →
    M/(p^(b+1)) ≤ C*(row M W (p^(b+1))).card

def Ready (C M W t : ℕ) (U : Finset ℕ) : Prop :=
  U ⊆ row M W t ∧ (U.card:ℝ) ≤ 4*budget (2*C)*vonMangoldt t ∧
    ∀ p b : ℕ, p.Prime → t = p^(b+1) → Covers p U U.card

theorem row_ready (hc : 0<C) :
    ∀ᶠ M : ℕ in atTop, ∀ W, Ample C M W →
      ∀ t : ℕ, ∃ U : Finset ℕ, cut W < t → t ≤ Nat.sqrt M → Ready C M W t U := by
  obtain ⟨L,h⟩ := eventually_atTop.mp (log_room hc)
  filter_upwards [eventually_ge_atTop (L^2)] with M big W dense t
  by_cases e : cut W < t ∧ t ≤ Nat.sqrt M ∧ ∃ p b : ℕ, p.Prime ∧ t = p^(b+1)
  · obtain ⟨l,u,p,b,hp,rfl⟩ := e
    have pt := pow_pos hp.pos (b+1)
    have vl := (Nat.le_div_iff_mul_le pt).mpr
      ((Nat.mul_le_mul_left _ u).trans (Nat.sqrt_le M))
    obtain ⟨size,bit⟩ := h _ ((Nat.le_sqrt'.mpr big).trans vl)
    have pv := (Nat.le_self_pow (by omega : b+1 ≠ 0) p).trans (u.trans vl)
    obtain ⟨U,sub,small,cov⟩ := reserve_list hp pv hc size
      (dense p b hp l u) (bit p hp pv) (by
        intro j hj
        obtain ⟨r,w,_⟩ := mem_filter.mp hj
        exact ⟨(mem_Icc.mp r).2,hp.coprime_iff_not_dvd.mp
          (Nat.Coprime.of_dvd_left (dvd_pow_self _ (by omega : b+1 ≠ 0)) w)⟩)
    refine ⟨U,fun _ _ => ⟨sub,?_,?_⟩⟩
    · rwa [vonMangoldt_apply_pow (by omega : b+1 ≠ 0),vonMangoldt_apply_prime hp]
    · intro q j hq eq
      have d : p ∣ q := hp.dvd_of_dvd_pow (eq ▸ dvd_pow_self _ (by omega : b+1 ≠ 0))
      exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp d) ▸ cov
  · refine ⟨∅,fun l u => ⟨empty_subset _,?_,?_⟩⟩
    · simp only [card_empty,Nat.cast_zero]
      exact mul_nonneg (by positivity) (vonMangoldt_nonneg)
    intro p b hp ht
    exact False.elim (e ⟨l,u,p,b,hp,ht⟩)

end
end Erdos287.Scheme16Pin

