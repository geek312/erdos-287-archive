import Erdos287.Scheme16PinDefs

/-! Thin stride version of the two-neighbour estimate. The test primes
stop at the thirtieth root of the original maximum, so this applies to
the final coordinate of a four-factor box at the new scale. -/
namespace Erdos287.Scheme16PinNeighbors
open Erdos287.Scheme15Neighbor Finset Filter Real
noncomputable section
set_option maxHeartbeats 1600000

variable {p d j M n N : ℕ} {ε : ℝ}

def tiny (M : ℝ) := ps (M^((1:ℝ)/30)) \ ps (limit M)

theorem tiny_large (C : ℝ) :
    ∀ᶠ M : ℝ in atTop, C ≤ freq (tiny M) ∧ 2*log M ≤ limit M := by
  obtain ⟨B,h⟩ := Mertens.sum_prime_div_eq_log_log
  have tl := Real.tendsto_log_atTop
  have tl2 := tl.comp tl
  have t : Tendsto (fun M : ℝ => (log M)^((3:ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp tl
  have little := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<3/4)).def
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [tl.eventually_ge_atTop 4, tl2.eventually_ge_atTop
    (4*(C+2*B-log (1/30))),eventually_gt_atTop 1, t.eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/30)).eventually_ge_atTop 2,
    tl.eventually little] with M l l2 mp lim mx sm
  change 4*(C+2*B-log (1/30)) ≤ log (log M) at l2
  have lp := Real.log_pos mp
  have a : 2 ≤ limit M := by
    unfold limit; linarith only [lim,add_one_le_exp ((log M)^((3:ℝ)/4))]
  have low := (abs_le.mp (h _ mx)).1
  have high := (abs_le.mp (h _ a)).2
  have le : freq (ps (M^((1:ℝ)/30))) ≤ freq (tiny M) + freq (ps (limit M)) := by
    rw [freq,tiny,freq,freq]
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show ps (M^((1:ℝ)/30)) ⊆ ps (M^((1:ℝ)/30)) \ ps (limit M) ∪ ps (limit M) from
        fun i hi => mem_union.mpr (or_iff_not_imp_right.mpr fun e => mem_sdiff.mpr ⟨hi,e⟩))
      (fun _ _ _ => by positivity)) ?_
    rw [sum_union sdiff_disjoint]
  rw [log_rpow (zero_lt_one.trans mp), log_mul (by norm_num) lp.ne'] at low
  rw [show log (log (limit M)) = ((3:ℝ)/4)*log (log M) by
      rw [limit,log_exp,log_rpow lp]] at high
  constructor
  · unfold freq ps at le
    unfold freq
    linarith only [le,l2,low,high]
  unfold limit
  rw [← log_le_iff_le_exp (by positivity : 0 < 2*log M),log_mul (by norm_num) lp.ne']
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg lp.le ((3:ℝ)/4))] at sm
  linarith only [sm,le_abs_self (log (log M)),lim,log_two_lt_d9]

theorem without_slope {d M : ℕ} (dp : 0 < d) (dm : d ≤ M)
    (mx : 1 < (M:ℝ)) (sz : 2*log M ≤ limit M) :
    freq ((tiny M).filter fun p => p ∣ d) ≤ 1 := by
  let S := (tiny M).filter fun p => p ∣ d
  have sub : S ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨inb,dv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_sdiff.mp inb).1).2,dv,dp.ne'⟩
  have pos (p) (hp : p ∈ d.primeFactors) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  have sm : (∑ p ∈ S, log p) ≤ log M := by
    refine (sum_le_sum_of_subset_of_nonneg sub
      (fun p hp _ => log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos))).trans ?_
    rw [← Real.log_prod (fun p hp => (pos p hp).ne')]
    apply log_le_log (prod_pos pos)
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr ((Nat.le_of_dvd dp (Nat.prod_primeFactors_dvd d)).trans dm)
  apply le_of_mul_le_mul_right _ (Real.log_pos mx)
  rw [one_mul, freq, sum_mul]
  refine (sum_le_sum ?_).trans sm
  intro p hp
  have pp := (Nat.mem_primeFactors.mp (sub hp)).1
  have pl : limit M < (p:ℝ) := by
    by_contra! h
    exact (mem_sdiff.mp (mem_filter.mp hp).1).2 (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨pp.pos,Nat.le_floor h⟩,pp⟩)
  have ep : 2 ≤ (p:ℝ) := by exact_mod_cast pp.two_le
  have hp' := pos p (sub hp)
  rw [one_div,inv_mul_le_iff₀ hp']
  have t := log_le_log (by norm_num : (0:ℝ)<2) ep
  nlinarith only [t,log_two_gt_d9,sz,pl,hp']

theorem score_small (s : Bool) (mn : form d j s ≤ M) (hn : 0 < form d j s)
    (big : huge M (form d j s)) :
    score (root d s) ((tiny M).filter fun p => ¬p ∣ d) j ≤ 1 := by
  obtain ⟨q,hq⟩ := solitary mn hn big
  simp only [score,hits,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le_one.mpr
  apply card_le_one.mpr
  have f (p : ℕ) (h : p ∈ ((tiny M).filter fun p => ¬p ∣ d).filter
      (fun p => j ≡ root d s p [MOD p])) : p = q := by
    obtain ⟨h,r⟩ := mem_filter.mp h
    obtain ⟨b,nd⟩ := mem_filter.mp h
    obtain ⟨x,y⟩ := mem_sdiff.mp b
    have pp := (mem_filter.mp x).2
    refine hq p pp ?_ (class_divides s pp nd hn r)
    by_contra! le
    exact y (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,Nat.le_floor le⟩,pp⟩)
  exact fun i hi k hk => (f i hi).trans (f k hk).symm

theorem uniform (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (d N : ℕ), 0 < d → d ≤ M → (M:ℝ)^((1:ℝ)/15) ≤ N →
      ∀ (s : Bool) (B : Finset ℕ), B ⊆ range N →
      (∀ j ∈ B, 0 < form d j s ∧ form d j s ≤ M ∧ huge M (form d j s)) →
      (B.card:ℝ) ≤ ε*N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (tiny_large (5+8/ε)),
    eventually_gt_atTop (1:ℕ)] with M tinyok hm d N dp dm size s B sub bad
  let P := (tiny M).filter fun p => ¬p ∣ d
  have mx : 1 < (M:ℝ) := by exact_mod_cast hm
  have hi := without_slope dp dm mx tinyok.2
  have tot : freq ((tiny M).filter fun p => p ∣ d) + freq P = freq (tiny M) :=
    sum_filter_add_sum_filter_not _ _ _
  have count : 4+8/ε ≤ freq P := by linarith only [tinyok.1,hi,tot]
  have pr (p) (hp : p ∈ P) : Nat.Prime p := (mem_filter.mp
    (mem_sdiff.mp (mem_filter.mp hp).1).1).2
  have sm : (P.card:ℝ)^2 ≤ N := by
    have a : P ⊆ Ioc 0 ⌊(M:ℝ)^((1:ℝ)/30)⌋₊ :=
      fun _ h => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
    have b : (P.card:ℝ) ≤ (M:ℝ)^((1:ℝ)/30) :=
      (Nat.cast_le.mpr (by simpa only [Nat.card_Ioc,tsub_zero] using card_le_card a)).trans
        (Nat.floor_le (by positivity))
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) b 2).trans ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
    exact size
  have a := rare (root d s) pr sm (by linarith [show 0 < (8:ℝ)/ε by positivity]) sub
    (fun j h => score_small s (bad j h).2.1 (bad j h).1 (bad j h).2.2)
  apply le_of_mul_le_mul_right _ (show 0 < (8:ℝ)/ε by positivity)
  refine (mul_le_mul_of_nonneg_left (by linarith only [count] : 8/ε ≤ freq P)
    (Nat.cast_nonneg (α:=ℝ) B.card)).trans (a.trans_eq ?_)
  field_simp


end
end Erdos287.Scheme16PinNeighbors
