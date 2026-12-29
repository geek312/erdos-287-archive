import Erdos287.Scheme16CensusMain

/-! Natural density of admissible maxima. For n above M/log M the moving threshold n/(2 F₀(n)) is at least M/(log M)^4. -/
namespace Erdos287.Scheme16Census
open Filter Finset Real Scheme15Band
noncomputable section
set_option maxHeartbeats 1200000

open scoped Topology

abbrev good (n : ℕ) := n ∣ Nat.lcmUpto ⌊(n:ℝ)/(2*F₀ n)⌋₊

def survivors (M : ℕ) := (Icc 1 M).filter good

theorem prefix_cover :
    ∀ᶠ M : ℕ in atTop,
     Icc 1 M ⊆ survivors M ∪ (Icc 1 ⌊(M:ℝ)/log M⌋₊ ∪ Bad M 1 ((M:ℝ)/(log M)^4)) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp scale
  have mt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [typical,mt.eventually (log_powers_small 1 ((N:ℝ)+1) 1
    (by positivity) (by norm_num))] with M w t n hn
  obtain ⟨p,u⟩ := mem_Icc.mp hn
  have mp := zero_lt_one.trans w.mp
  have xp := log_pos w.mp
  rw [Real.rpow_one, pow_one] at t
  have below : (N:ℝ)+1 ≤ (M:ℝ)/log M := (le_div_iff₀ xp).mpr t
  by_cases small : (n:ℝ) ≤ (M:ℝ)/log M
  · exact mem_union_right _ (mem_union_left _ (mem_Icc.mpr ⟨p,Nat.le_floor small⟩))
  have big := (not_le.mp small).le
  have hn' : N ≤ n := by exact_mod_cast (show (N:ℝ) ≤ n by linarith only [below,big])
  obtain ⟨l,s⟩ := h n hn'
  have ln : 0 ≤ log n := log_nonneg (by exact_mod_cast p)
  have m := log_le_log (show (0:ℝ)<n by exact_mod_cast p) (Nat.cast_le.mpr u)
  have upper : 2*F₀ n ≤ (log M)^3 := s.trans (pow_le_pow_left₀ ln m _)
  have v : (M:ℝ)/(log M)^4 ≤ (n:ℝ)/(2*F₀ n) := by
    calc
      _ = ((M:ℝ)/log M)/(log M)^3 := by rw [div_div,← pow_succ']
      _ ≤ _ := div_le_div₀ (by positivity) big (zero_lt_one.trans_le l) upper
  by_cases dv : n ∣ Nat.lcmUpto ⌊(M:ℝ)/(log M)^4⌋₊
  · exact mem_union_left _ (mem_filter.mpr ⟨hn,dv.trans (Scheme14Digit.mono_lcm
      (Nat.floor_mono v))⟩)
  exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hn,dv⟩))

theorem prefix_rate :
    ∀ᶠ M : ℕ in atTop, 1-(4*log (log M)/log M+101/log M) ≤
        ((survivors M).card:ℝ)/M ∧ ((survivors M).card:ℝ)/M ≤ 1 := by
  filter_upwards [large_sqrt,big,typical,prefix_cover] with M sq b w sub
  have mp := zero_lt_one.trans w.mp
  have xp := log_pos w.mp
  have x := w.xl
  have mp' : 1 ≤ M := by exact_mod_cast w.mp.le
  have hi := (abs_le.mp (cutoff_count (b _ (one_le_pow₀ x) le_rfl) sq.1
    (le_refl 1) mp')).2
  rw [log_pow,Nat.cast_one,Nat.cast_ofNat] at hi
  have ci := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _)))
  have cu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
    (show survivors M ⊆ Icc 1 M from filter_subset _ _))
  simp only [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_add] at ci cu
  have fl := Nat.floor_le (show 0≤(M:ℝ)/log M by positivity)
  rw [le_div_iff₀ mp,div_le_one mp]
  refine ⟨?_,cu⟩
  have pos : 0≤log (log M)/log M := div_nonneg (log_nonneg x) xp.le
  simp only [div_eq_mul_inv _ (log M)] at ci hi fl pos ⊢
  linarith only [ci,hi,fl,pos]

theorem maxima_good_prime_powers_density_one :
    Tendsto (fun M : ℕ => (((Icc 1 M).filter good).card:ℝ)/M) atTop (𝓝 1) := by
  have xt := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have r : Tendsto (fun M : ℕ => 4*log (log M)/log M+101/log M) atTop (𝓝 0) := by
    have a := ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp xt).const_mul 4
    have c := ((tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero).comp xt).const_mul 101
    simpa [Function.comp_def,div_eq_mul_inv,mul_assoc] using a.add c
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub r
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (prefix_rate.mono fun _ k => k.1) (prefix_rate.mono fun _ k => k.2)

end
end Erdos287.Scheme16Census
