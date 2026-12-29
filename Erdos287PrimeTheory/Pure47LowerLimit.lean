import Erdos287PrimeTheory.ParameterizedDyadicChen

/-! The sharp lower-sieve coefficient at prime distribution level 4/7.
The real sieve parameter is chosen strictly below the endpoint before
taking a window limit. -/

open Filter Finset Chen.LinearSieve
open scoped Topology Classical
namespace Erdos287PrimeTheory.Pure47
open RoughSieve ContinuousRosser ParameterizedChen
noncomputable section
local notation "C₂" => ErdosSeriesLimit.twinPrimeConstant
private abbrev z := ParameterizedChen.cutoff (3/11)

private theorem cutoff_increases : Tendsto z atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/11)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)))

private theorem cutoff_log_ratio : Tendsto (fun N : ℕ => Real.log (z N)/Real.log N) atTop (𝓝 (3/11:ℝ)) := by
  let t (N : ℕ) := (2*(N:ℝ))^(3/11:ℝ)
  have H : Tendsto t atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/11)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small := (tendsto_const_nhds (x:=Real.log 2)).div_atTop logs
  have plus := small.const_mul (3/11:ℝ)
  have upper := (tendsto_const_nhds (x:=(3/11:ℝ))).add plus
  have lower := upper.sub small
  simp only [mul_zero,add_zero,sub_zero] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  all_goals filter_upwards [H.eventually_ge_atTop 2,eventually_gt_atTop (1:ℕ)] with N ht hn
  all_goals
    have Lp := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
    have hh := log_floor_cutoff_bounds (t N) ht
    have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have eqn : Real.log (t N) = (3/11:ℝ)*(Real.log 2+Real.log N) := by
      dsimp [t]; rw [Real.log_rpow (by positivity),Real.log_mul (by norm_num) hN.ne']
    change 0 < Real.log (z N) ∧ _ at hh
    rw [eqn] at hh
    obtain ⟨_,h₁,h₂,_⟩ := hh
    change Real.log (z N) ≤ _ at h₁
    change _ ≤ Real.log (z N)+Real.log 2 at h₂
    simp only [Function.comp_apply]
    field_simp
    linarith

private abbrev normalization := (22/3:ℝ)*C₂*Real.exp (-Real.eulerMascheroniConstant)

private theorem normalized_product : Tendsto (fun N : ℕ =>
    sieveProduct (oddPrimes (z N)) primeDensity (z N+1)*Real.log N)
    atTop (𝓝 normalization) := by
  have h := (product_limit.comp cutoff_increases).div cutoff_log_ratio (by norm_num)
  rw [show (2*C₂*Real.exp (-Real.eulerMascheroniConstant))/(3/11) = normalization by
    unfold normalization; ring] at h
  apply h.congr'
  filter_upwards [cutoff_increases.eventually_gt_atTop 1,eventually_gt_atTop (1:ℕ)] with N hz hn
  have hz' := Real.log_pos (show (1:ℝ)<z N by exact_mod_cast hz)
  have hn' := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  change (sieveProduct (oddPrimes (z N)) primeDensity (z N+1)*Real.log (z N))/(Real.log (z N)/Real.log N) = _
  field_simp

private theorem base_at_subcritical {s c : ℝ} (level : HasPrimeDistributionLevel (4/7))
    (hs : 2<s) (hs' : s<44/21) (hc : 2*c < lowerInitial s*normalization) :
    ∀ᶠ N : ℕ in atTop, c*N/(Real.log N)^2 ≤ ((companions N 3 (3/11)).card:ℝ) := by
  have hK : 0<normalization := by unfold normalization; positivity [twin_constant_pos]
  obtain ⟨r,hr,hr'⟩ := exists_between ((div_lt_iff₀ hK).mpr hc)
  have hrK := (div_lt_iff₀ hK).mp hr
  let η := (r*normalization/2-c)/2
  have hη : 0<η := by dsimp [η]; linarith
  have low := (normalized_product.const_mul r).eventually_const_lt
    (show 2*(c+η) < r*normalization by dsimp [η]; linarith)
  let D := fun N => (z N:ℝ)^s
  have hd : Tendsto D atTop atTop := (tendsto_rpow_atTop (show 0<s by linarith)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_increases)
  have ratio := eventually_ratio_lower (fun N => oddPrimes (z N)) z D hs (by linarith) hd
    (cutoff_increases.eventually_ge_atTop 2) ((parameter_power s).comp cutoff_increases)
    (fun _ _ => primes) (fun _ _ hp => (sizes hp).1) hr'
  let β := ((3/11:ℝ)*s+4/7)/2
  have cap := ParameterizedChen.supported (α:=3/11) (s:=s) (β:=β) (by linarith) (by dsimp [β]; linarith)
  have err := ParameterizedChen.level_error level (β:=β) (by dsimp [β]; linarith) (by dsimp [β]; linarith) hη
  filter_upwards [low,ratio,cap,err,hd.eventually_gt_atTop 1,eventually_gt_atTop (1:ℕ)] with N wt rat hcap herr hD hn
  let V := sieveProduct (oddPrimes (z N)) primeDensity (z N+1)
  let R := rosserEval (oddPrimes (z N)) primeDensity (z N+1) false (D N)
  have L := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have vp : 0<V := primeDensity_sieveProduct_pos _ (fun _ => primes) (fun _ hp => (sizes hp).1) _
  change r ≤ R/V at rat
  change 2*(c+η) < r*(V*Real.log (N:ℝ)) at wt
  have pol : 2*(c+η) ≤ R*Real.log N := by
    linarith only [wt,mul_le_mul_of_nonneg_right ((le_div_iff₀ vp).mp rat) L.le]
  have hw := count_times_log (N:=N) (z:=z N) (D:=D N) hD (hcap.trans_lt (Nat.lt_floor_add_one _))
  have h := mul_le_mul_of_nonneg_right ((sub_le_sub_left herr _).trans hw) L.le
  rw [sub_mul,div_mul_cancel₀ _ L.ne'] at h
  apply le_trans _ (Nat.cast_le.mpr (ParameterizedChen.count_le (N:=N) (k:=4) (α:=3/11) (by decide) (by norm_num)))
  apply (div_le_iff₀ (sq_pos_of_pos L)).mpr
  change ((N:ℝ)/2*R)*Real.log N-η*N ≤ (count N (z N):ℝ)*Real.log N*Real.log N at h
  nlinarith only [h,mul_le_mul_of_nonneg_left pol (Nat.cast_nonneg (α:=ℝ) N)]

/-- Every coefficient below the limiting lower-sieve coefficient at 4/7
is attained, uniformly for all sufficiently large integral windows. -/
theorem four_sevenths_base_below {b : ℝ} (level : HasPrimeDistributionLevel (4/7))
    (hb : b < (7/2)*Real.log (23/21)) :
    ∀ᶠ N : ℕ in atTop, b*C₂*N/(Real.log N)^2 ≤ ((companions N 3 (3/11)).card:ℝ) := by
  let S : ℝ := 44/21
  have alg : lowerInitial S*normalization = 2*((7/2)*Real.log (23/21))*C₂ := by
    unfold lowerInitial normalization
    rw [show S-1=23/21 by dsimp [S]; norm_num]
    have cancel : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
      rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    dsimp [S]
    linear_combination (norm:=ring_nf) (7*Real.log (23/21)*C₂)*cancel
  have target : 2*(b*C₂) < lowerInitial S*normalization := by
    rw [alg]; linarith only [mul_lt_mul_of_pos_right hb twin_constant_pos]
  have cont : ContinuousAt lowerInitial S := by unfold lowerInitial; fun_prop (disch := norm_num [S])
  have near := (cont.tendsto.mul_const normalization).eventually_const_lt target
  have above : ∀ᶠ s : ℝ in 𝓝[<] S, 2<s := (lt_mem_nhds (show 2<S by norm_num [S])).filter_mono nhdsWithin_le_nhds
  have below : ∀ᶠ s : ℝ in 𝓝[<] S, s<S := self_mem_nhdsWithin
  obtain ⟨s,lo,hi,margin⟩ := (above.and (below.and (near.filter_mono nhdsWithin_le_nhds))).exists
  exact base_at_subcritical level lo hi margin

/-- The limiting lower coefficient exceeds the switched upper coefficient
by more than 0.012 in twin-prime-constant units. -/
theorem four_sevenths_margin :
    3/250+4*tripleVolume (1/4) < (7/2)*Real.log (23/21) := by
  have bound := Real.abs_log_sub_add_sum_range_le (x:=-(2/21:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ,abs_le] at bound
  linarith only [bound.1,bound.2,tripleVolume_enclosure.2]

/-- Combining the sharp lower profile with any upper bound on the actual
three-prime loss gives every smaller net coefficient after subtraction. -/
theorem two_factors_below_margin {b J : ℝ}
    (level : HasPrimeDistributionLevel (4/7))
    (hb : b+J < (7/2)*Real.log (23/21))
    (loss : ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop,
      ((roughTriples N (3/11)).card:ℝ) ≤ (J+ε)*C₂*((N:ℝ)/(Real.log N)^2)) :
    ∀ᶠ N : ℕ in atTop, b*C₂*((N:ℝ)/(Real.log N)^2) ≤
      ((companions N 2 (3/11)).card:ℝ) := by
  let ε := ((7/2)*Real.log (23/21) - (b+J))/2
  have he : 0<ε := by dsimp [ε]; linarith
  have hbelow : b+J+ε < (7/2)*Real.log (23/21) := by dsimp [ε]; linarith
  filter_upwards [four_sevenths_base_below level hbelow,loss ε he] with N H T
  rw [three_factor_partition,Nat.cast_add] at H
  rw [mul_div_assoc] at H
  linarith only [H,T]

end
end Erdos287PrimeTheory.Pure47

