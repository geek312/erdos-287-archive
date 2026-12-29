import Erdos287PrimeTheory.Vendor.Medium
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SumIntegralComparisons

/-! Uniform prime-character sums on the small-conductor range of the switched sieve. -/
open Filter Finset Real OAI.LargePrimeGaps
open scoped Topology Classical Interval
namespace Erdos287PrimeTheory.Chen
noncomputable section

private def unitMain {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ := if χ=1 then 1 else 0
private def thetaTerm {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  if n.Prime then χ (n:ZMod d)*(log n:ℝ) else 0

private lemma theta_prefix_compare {d : ℕ} (χ : DirichletCharacter ℂ d)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖∑ n ∈ range (k+1), (thetaTerm χ n-unitMain χ)‖ ≤
      ‖primeCharacterError k χ‖ + 2*sqrt k*log k + 1 := by
  let T := Ioc 0 k
  let f := fun n : ℕ => χ (n:ZMod d)*(ArithmeticFunction.vonMangoldt n:ℂ)
  have htheta : (∑ n ∈ range (k+1), thetaTerm χ n) = ∑ n ∈ T.filter Nat.Prime, f n := by
    rw [sum_filter]
    have hr : range (k+1) = insert 0 T := by ext n; simp [T]
    rw [hr,sum_insert (by simp [T])]
    simp only [thetaTerm,Nat.not_prime_zero,if_false,zero_add]
    apply sum_congr rfl
    intro n _
    by_cases hn : n.Prime <;> simp [f,hn,ArithmeticFunction.vonMangoldt_apply_prime]
  have ham : primeCharacterPrefix (k:ℝ) χ = ∑ n ∈ T, f n := by simp [primeCharacterPrefix,T,f]
  have hsplit := sum_filter_add_sum_filter_not (s:=T) (p:=Nat.Prime) (f:=f)
  have hbad : ‖∑ n ∈ T.filter (fun n => ¬n.Prime), f n‖ ≤ 2*sqrt k*log k := by
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g:=fun n=>ArithmeticFunction.vonMangoldt n) ?_) ?_)
    · intro n _
      simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    · have h := Chebyshev.psi_sub_theta_le (by exact_mod_cast hk : 1 ≤ (k:ℝ))
      simpa [Chebyshev.psi_sub_theta_eq_sum_not_prime,T] using h
  have eqn : (∑ n ∈ range (k+1), (thetaTerm χ n-unitMain χ)) =
      primeCharacterError k χ - (∑ n ∈ T.filter (fun n => ¬n.Prime), f n) - unitMain χ := by
    rw [sum_sub_distrib,htheta,primeCharacterError,ham,← hsplit]
    by_cases ht : χ=1
    · simp [unitMain,ht]; ring
    · simp [unitMain,ht]
  have hunit : ‖unitMain χ‖ ≤ 1 := by unfold unitMain; split <;> norm_num
  rw [eqn]
  exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add le_rfl hbad)) hunit)

private lemma discrete_abel_bound (g : ℕ → ℂ) (w : ℕ → ℝ) {m n : ℕ} (hmn : m≤n)
    {E : ℝ} (hE : 0≤E)
    (hw : ∀ i ∈ Icc m n, 0≤w i ∧ w i≤1)
    (hdec : ∀ i ∈ Ico m n, w (i+1)≤w i)
    (hprefix : ∀ k ∈ Icc m n, ‖∑ j ∈ range k, g j‖ ≤ E) :
    ‖∑ i ∈ Ico m n, (w i) • g i‖ ≤ 3*E := by
  rcases hmn.eq_or_lt with rfl|hmn
  · simpa using (show 0≤3*E by positivity)
  let G := fun k => ∑ j ∈ range k, g j
  have hi : m≤n-1 := by omega
  have fm := hw m (mem_Icc.mpr ⟨le_rfl,hmn.le⟩)
  have fn' := hw (n-1) (mem_Icc.mpr ⟨hi,by omega⟩)
  have point (k i : ℕ) (hk : k ∈ Icc m n) (hi : i ∈ Icc m n) :
      ‖w i • G k‖ ≤ E := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i hi).1]
    exact (mul_le_mul_of_nonneg_left (hprefix k hk) (hw i hi).1).trans
      (mul_le_of_le_one_left hE (hw i hi).2)
  have hvar : ‖∑ i ∈ Ico m (n-1), (w (i+1)-w i) • G (i+1)‖ ≤ E := by
    calc
      _ ≤ ∑ i ∈ Ico m (n-1), (w i-w (i+1))*E := by
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i hi'
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi'
        have h := hdec i (mem_Ico.mpr ⟨h₁,by omega⟩)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
        exact mul_le_mul_of_nonneg_left (hprefix _ (mem_Icc.mpr ⟨by omega,by omega⟩)) (sub_nonneg.mpr h)
      _ = (w m-w (n-1))*E := by rw [← sum_mul,sum_Ico_eq_sub _ hi,sum_range_sub',sum_range_sub']; ring
      _ ≤ E := mul_le_of_le_one_left hE (by linarith)
  rw [sum_Ico_by_parts w g hmn]
  exact ((norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add
    (point n (n-1) (mem_Icc.mpr ⟨hmn.le,le_rfl⟩) (mem_Icc.mpr ⟨hi,by omega⟩))
    (point m m (mem_Icc.mpr ⟨le_rfl,hmn.le⟩) (mem_Icc.mpr ⟨le_rfl,hmn.le⟩)))) hvar)).trans_eq (by ring)

private abbrev recipLog (t : ℝ) := 1/log t

/-- The mesh of unit intervals introduces a bounded endpoint error, uniformly
in both real cutoffs. -/
private lemma reciprocal_log_quadrature {l u : ℝ} (hl : 1≤log l) (hl' : 1<l) (hlu : l≤u) :
    |(∑ i ∈ Ico ⌈l⌉₊ ⌈u⌉₊, recipLog i) - ∫ t in l..u, recipLog t| ≤ 3 := by
  let m := ⌈l⌉₊
  let n := ⌈u⌉₊
  have hlm : l≤(m:ℝ) := Nat.le_ceil _
  have hun : u≤(n:ℝ) := Nat.le_ceil _
  have hmn : m≤n := Nat.ceil_mono hlu
  have hm1 : (m:ℝ)<l+1 := Nat.ceil_lt_add_one (by linarith)
  have hn1 : (n:ℝ)<u+1 := Nat.ceil_lt_add_one (by linarith)
  have ant : AntitoneOn recipLog (Set.Ici l) := by
    intro x hx y hy hxy
    exact one_div_le_one_div_of_le (log_pos (hl'.trans_le hx)) (log_le_log ((zero_lt_one.trans hl').trans_le hx) hxy)
  have hw (x : ℝ) (hx : l≤x) : 0≤recipLog x ∧ recipLog x≤1 := by
    have h := hl.trans (log_le_log (by linarith) hx)
    exact ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr h⟩
  have ant' := ant.mono (show Set.Icc (m:ℝ) n ⊆ Set.Ici l from fun x hx=>hlm.trans hx.1)
  have low := ant'.integral_le_sum_Ico hmn
  have hi := ant'.sum_le_integral_Ico hmn
  have eqn : (∑ i ∈ Ico m n, (recipLog i - recipLog (i+1:ℕ))) = recipLog m-recipLog n := by
    rw [sum_Ico_eq_sub _ hmn,sum_range_sub',sum_range_sub']; ring
  rw [sum_sub_distrib] at eqn
  have ha (x y : ℝ) (hx : l≤x) (hxy : x≤y) : IntervalIntegrable recipLog MeasureTheory.volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact continuousOn_const.div (continuousOn_id.log (fun t ht => (by linarith [ht.1] : 0<t).ne'))
      (fun t ht => (log_pos (by linarith [ht.1])).ne')
  have corr (x y : ℝ) (hx : l≤x) (hxy : x≤y) (hshort : y≤x+1) :
      |∫ t in x..y, recipLog t| ≤ 1 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=y) (C:=1) (f:=recipLog) (by
      intro t ht
      rw [Set.uIoc_of_le hxy] at ht
      rw [Real.norm_eq_abs,abs_of_nonneg (hw t (hx.trans ht.1.le)).1]
      exact (hw t (hx.trans ht.1.le)).2)
    simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (sub_nonneg.mpr hxy)] using h.trans (by
      rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith : 1*|y-x|≤1)
  have c₁ := abs_le.mp (corr l m le_rfl hlm hm1.le)
  have c₂ := abs_le.mp (corr u n hlu hun hn1.le)
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (ha l m le_rfl hlm) (ha m n hlm (by exact_mod_cast hmn))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (ha l u le_rfl hlu) (ha u n hlu hun)
  change |(∑ i ∈ Ico m n, recipLog i) - _| ≤ 3
  apply abs_le.mpr
  constructor <;> linarith only [low,hi,eqn,(hw m hlm).2,(hw n (hlu.trans hun)).1,c₁.1,c₁.2,c₂.1,c₂.2,h₁,h₂]

private lemma fourth_prefix (K A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (k d : ℕ) (χ : DirichletCharacter ℂ d),
      0<d → χ.IsPrimitive → (d:ℝ)≤(log X)^K → X^(1/4:ℝ)≤k → (k:ℝ)≤X →
      ‖∑ n ∈ range (k+1), (thetaTerm χ n-unitMain χ)‖ ≤ C*k/(log X)^A := by
  obtain ⟨M,hM,x₀,h₀,sw⟩ := siegelWalfisz (↑(A+1:ℕ)) (↑(2*K+2:ℕ)) (by positivity) (by positivity)
  refine ⟨M*4^A+3,by positivity,?_⟩
  have small := (isLittleO_log_rpow_rpow_atTop ((A+1:ℕ):ℝ) (by norm_num : (0:ℝ)<1/8)).bound
    (by norm_num : (0:ℝ)<1)
  have fourth := tendsto_rpow_atTop (by norm_num : 0<(1/4:ℝ))
  filter_upwards [eventually_gt_atTop (1:ℝ),fourth.eventually_ge_atTop x₀,
    (tendsto_log_atTop.comp fourth).eventually_ge_atTop 4,tendsto_log_atTop.eventually_ge_atTop 1,
    small] with X hX hbig hfour hLX hsmall k d χ hd hp hdK hlo hhi
  change 4≤log (X^(1/4:ℝ)) at hfour
  have xp : 0<X := by linarith
  have kp : 0<(k:ℝ) := (rpow_pos_of_pos xp _).trans_le hlo
  have k₀ : x₀≤(k:ℝ) := hbig.trans hlo
  have kL : 4≤log k := hfour.trans (log_le_log (rpow_pos_of_pos xp _) hlo)
  have pL : 0<log (k:ℝ) := by linarith
  have pX : 0<log X := log_pos hX
  have LX4 : log X ≤ 4*log (k:ℝ) := by
    have h := log_le_log (rpow_pos_of_pos xp _) hlo
    rw [log_rpow xp] at h
    linarith
  have compK : (d:ℝ) ≤ (log k)^(2*K+2:ℕ) := calc
    _ ≤ (log X)^K := hdK
    _ ≤ ((log k)^2)^K := pow_le_pow_left₀ pX.le (by nlinarith) _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have sav := sw k k₀ d hd (by simpa only [Real.rpow_natCast] using compK) χ hp
  rw [Real.rpow_neg pL.le,Real.rpow_natCast,← div_eq_mul_inv] at sav
  have factor : (log X)^A ≤ (4:ℝ)^A*(log k)^(A+1) := calc
    _ ≤ (4*log (k:ℝ))^A := pow_le_pow_left₀ pX.le LX4 _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1≤log (k:ℝ))
        (Nat.le_succ A)) (by positivity)
  have main : ‖primeCharacterError k χ‖*(log X)^A ≤ M*4^A*k := calc
    _ ≤ (M*k/(log k)^(A+1))*((4:ℝ)^A*(log k)^(A+1)) := by gcongr
    _ = _ := by field_simp
  have small' : (log X)^(A+1) ≤ X^(1/8:ℝ) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,one_mul,
      abs_of_nonneg (pow_nonneg pX.le (A+1)),abs_of_nonneg (rpow_nonneg xp.le (1/8:ℝ))] using hsmall
  have hu : X^(1/8:ℝ) ≤ sqrt k := by
    rw [sqrt_eq_rpow,show (1/8:ℝ)=(1/4)*(1/2) by norm_num,rpow_mul xp.le]
    exact rpow_le_rpow (rpow_nonneg xp.le _) hlo (by norm_num)
  have logkX := log_le_log kp hhi
  have lpower := small'.trans hu
  have hcorr : log (k:ℝ)*(log X)^A ≤ sqrt k := calc
    _ ≤ log X*(log X)^A := by gcongr
    _ = (log X)^(A+1) := by ring
    _ ≤ _ := lpower
  have hsqrt : sqrt k≤(k:ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr (h₀.le.trans k₀))
  have hone : (log X)^A ≤ (k:ℝ) :=
    (pow_le_pow_right₀ hLX (by omega : A≤A+1)).trans (lpower.trans hsqrt)
  apply (le_div_iff₀ (pow_pos pX _)).mpr
  have base := mul_le_mul_of_nonneg_right (theta_prefix_compare χ k (by exact_mod_cast h₀.le.trans k₀))
      (pow_nonneg pX.le A)
  nlinarith only [base,main,hone,mul_le_mul_of_nonneg_left hcorr (sqrt_nonneg (k:ℝ)),sq_sqrt kp.le]

/-- Uniform unweighted prime-character estimate for the half-open real
interval of a switched row, including the principal logarithmic integral. -/
theorem small_prime_character_interval (K A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) (χ : DirichletCharacter ℂ d) (l u : ℝ),
      0<d → χ.IsPrimitive → (d:ℝ)≤(log X)^K → X^(1/3:ℝ)≤l → l≤u → u≤X →
      ‖(∑ v ∈ (Ico ⌈l⌉₊ ⌈u⌉₊).filter Nat.Prime, χ (v:ZMod d)) -
        (if χ=1 then ((∫ t in l..u, 1/log t : ℝ):ℂ) else 0)‖ ≤ C*u/(log X)^A := by
  obtain ⟨C,hC,hpre⟩ := fourth_prefix K A
  refine ⟨3*C+3,by positivity,?_⟩
  have tiny := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (by norm_num : (0:ℝ)<1/3)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [hpre,tiny,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : 0<(1/12:ℝ))).eventually_ge_atTop 2,
    (tendsto_log_atTop.comp (tendsto_rpow_atTop (by norm_num : 0<(1/3:ℝ)))).eventually_ge_atTop 1]
      with X hpre hsmall hX hr hlog d χ l u hd hp hdK hlo hlu hhi
  let m := ⌈l⌉₊
  let n := ⌈u⌉₊
  let w := fun k : ℕ => recipLog k
  let g := fun k : ℕ => thetaTerm χ k-unitMain χ
  let L := (log X)^A
  have xp : 0<X := by linarith
  have hLp : 0<L := pow_pos (log_pos hX) _
  have fourth : 1 ≤ X^(1/4:ℝ) := one_le_rpow hX.le (by norm_num)
  have onegap : X^(1/4:ℝ)+1 ≤ X^(1/3:ℝ) := by
    rw [show (1/3:ℝ)=1/4+1/12 by norm_num,rpow_add xp]
    nlinarith only [mul_le_mul_of_nonneg_left hr (zero_le_one.trans fourth),fourth]
  have l1 : 1<l := by linarith
  have logl : 1≤log l := hlog.trans (log_le_log (rpow_pos_of_pos xp _) hlo)
  have mpos : 0 < m := Nat.ceil_pos.mpr (by linarith)
  have hmn : m≤n := Nat.ceil_mono hlu
  have uh : (n:ℝ)<u+1 := Nat.ceil_lt_add_one (by linarith)
  have ml : l≤(m:ℝ) := Nat.le_ceil l
  have point (i : ℕ) (hi : m ≤ i) : 1≤log (i:ℝ) :=
    logl.trans (log_le_log (by linarith) (ml.trans (by exact_mod_cast hi)))
  have hab : ‖∑ i ∈ Ico m n, w i • g i‖ ≤ 3*(C*u/L) := by
    apply discrete_abel_bound g w hmn (div_nonneg (mul_nonneg hC.le (by linarith)) hLp.le)
    · intro i hi
      have h := point i (mem_Icc.mp hi).1
      exact ⟨div_nonneg zero_le_one (by linarith),(div_le_one (by linarith)).mpr h⟩
    · intro i hi
      have h := point i (mem_Ico.mp hi).1
      apply one_div_le_one_div_of_le (by linarith)
      apply log_le_log
      · exact_mod_cast mpos.trans_le (mem_Ico.mp hi).1
      · exact_mod_cast Nat.le_succ i
    · intro j hj
      obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      have lo : X^(1/4:ℝ)≤(k:ℝ) := by
        have h : (m:ℝ)≤(k:ℝ)+1 := by exact_mod_cast hj₁
        linarith
      have hi : (k:ℝ)≤u := by
        have h : (k:ℝ)+1≤(n:ℝ) := by exact_mod_cast hj₂
        linarith
      exact (hpre k d χ hd hp hdK lo (hi.trans hhi)).trans (by gcongr)
  let S := ∑ i ∈ (Ico m n).filter Nat.Prime, χ (i:ZMod d)
  let J := (∫ t in l..u, recipLog t)
  let W := ∑ i ∈ Ico m n, w i
  have eqn : (∑ i ∈ Ico m n, w i • g i) = S - (W:ℂ)*unitMain χ := by
    dsimp [S,W,g]
    rw [sum_filter,Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have h := point i (mem_Ico.mp hi).1
    have hz : ((log (i:ℝ):ℝ):ℂ)≠0 := by exact_mod_cast (show log (i:ℝ)≠0 by linarith)
    simp only [thetaTerm,w,recipLog,Complex.ofReal_div,Complex.ofReal_one]
    split_ifs <;> field_simp [hz] <;> ring
  have quadr := reciprocal_log_quadrature logl l1 hlu
  have qerr : ‖((W:ℂ)-(J:ℂ))*unitMain χ‖ ≤ 3 := by
    rw [← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hχ : χ=1
    · simpa only [unitMain,if_pos hχ,norm_one,mul_one] using (show |W-J|≤3 from quadr)
    · simp [unitMain,hχ]
  have tot : ‖S-(J:ℂ)*unitMain χ‖ ≤ 3*(C*u/L)+3 := by
    rw [eqn] at hab
    have P : S-(J:ℂ)*unitMain χ = S-(W:ℂ)*unitMain χ + ((W:ℂ)-(J:ℂ))*unitMain χ := by ring
    rw [P]
    exact (norm_add_le ..).trans (add_le_add hab qerr)
  have LH : L ≤ u := le_trans (b:=X^(1/3:ℝ)) (by
    simpa only [L,Real.rpow_natCast,Real.norm_eq_abs,one_mul,abs_of_nonneg (pow_nonneg (log_pos hX).le A),
      abs_of_nonneg (rpow_nonneg xp.le (1/3:ℝ))] using hsmall) (hlo.trans hlu)
  have hfinal : 3*(C*u/L)+3 ≤ (3*C+3)*u/L := by
    apply (le_div_iff₀ hLp).mpr
    field_simp [hLp.ne']; nlinarith
  have h := tot.trans hfinal
  by_cases hχ : χ=1 <;> simpa [S,J,L,unitMain,hχ,recipLog,m,n] using h

#print axioms small_prime_character_interval
end
end Erdos287PrimeTheory.Chen
