import Erdos287.Scheme13ClosedGRHFar

/-! Thirteen rows. Explicit presieve and continuous box comparison at the increased dimension. -/
namespace Erdos287.Scheme17ThirteenFarCDF
open Real Finset Erdos287GapTheory.AffineSieve Scheme12Relative Scheme12ExplicitFar
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {P : ℕ} {N h u b K : ℝ}

theorem constant_bounds (hp : 0 < P) (hl : log P ≤ dy 82000) :
    (residueDensity P)⁻¹ ≤ dy 164002 ∧ ((2+log P)*exp 4)*(1+log P)^2 ≤ dy 246010 := by
  have lp := log_nonneg (show (1:ℝ) ≤ P by exact_mod_cast hp)
  have two : 2 ≤ dy 82000 := by
    simpa only [dy,pow_one] using dy_mono (show 1 ≤ 82000 by decide)
  have hf : 2 + log P ≤ dy 82001 := by
    have e : dy 82001 = dy 82000*2 := pow_succ (2:ℝ) 82000
    linarith only [e,two,hl]
  have hz : (1+log P)^2 ≤ dy 164002 := by
    have t : 1+log P ≤ dy 82001 := by linarith
    rw [sq,show dy 164002 = dy 82001*dy 82001 from (dy_add 82001 82001).symm]
    exact mul_self_le_mul_self (by positivity) t
  have he : exp 4 ≤ dy 6 := by
    apply (Real.le_log_iff_exp_le (dy_pos 6)).mp
    unfold dy; rw [log_pow]; norm_num; linarith [Real.log_two_gt_d9]
  refine ⟨(inv_density_le hp).trans hz,?_⟩
  have main := mul_le_mul (mul_le_mul hf he (exp_pos 4).le (dy_pos _).le) hz
    (sq_nonneg _) (mul_nonneg (dy_pos _).le (dy_pos _).le)
  rw [dy_add,dy_add] at main
  exact main.trans (dy_mono (by decide))

theorem err_bound (hp : 0 < P) (hl : log P ≤ dy 82000) (hx : dy 299999 ≤ log N) :
    err P N ≤ 1/dy 23524 := by
  have xp := (dy_pos _).trans_le hx
  rw [err,div_le_div_iff₀ xp (dy_pos 23524),one_mul]
  have hmul := mul_le_mul_of_nonneg_right (constant_bounds hp hl).2 (dy_pos 23524).le
  rw [dy_add] at hmul
  exact hmul.trans ((dy_mono (by decide : 246010+23524 ≤ 299999)).trans hx)

theorem scaled_cdf (hnn : 0 ≤ N) (hp : 0 < P) (hl : log P ≤ dy 82000) (hx : dy 299999 ≤ log N)
    (hs : 1/dy 11524 ≤ h) (hu : 0 ≤ u) :
    |cdf P N u-u|/h ≤ 1/dy 12000 := by
  have xp := (dy_pos _).trans_le hx
  have hn : 1<N := (Real.log_pos_iff hnn).mp xp
  have hh := (one_div_pos.mpr (dy_pos _)).trans_le hs
  rw [div_le_iff₀ hh]
  apply ((sieve_cdf hp hn hu).trans (err_bound hp hl hx)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (one_div_pos.mpr (dy_pos 12000)).le)
  rw [div_mul_div_comm,one_mul,dy_add]

theorem mass_lower (hnn : 0 ≤ N) (hp : 0 < P) (hl : log P ≤ dy 82000) (hx : dy 299999 ≤ log N)
    (hb : 447/1000 ≤ b) : (1-τ)*b/2 ≤ cdf P N (b/2) := by
  have hn : 1<N := (Real.log_pos_iff hnn).mp ((dy_pos _).trans_le hx)
  have small : 1/dy 23524 ≤ 1/dy 26 :=
    one_div_le_one_div_of_le (dy_pos _) (dy_mono (by decide))
  have c : |cdf P N (b/2)-b/2| ≤ 1/dy 26 :=
    (sieve_cdf hp hn (show 0 ≤ b/2 by linarith)).trans ((err_bound hp hl hx).trans small)
  have l := (abs_le.mp c).1
  rw [show dy 26 = 67108864 by norm_num [dy]] at l
  unfold τ; linarith only [l,hb]

theorem tilted_error (hk : K ≤ dy 11504) : 8*K*(1/dy 12000) ≤ 1 := by
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (dy_pos _),one_mul]
  apply (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 8)).trans
  rw [show (8:ℝ) = dy 3 by norm_num [dy],dy_add]
  exact dy_mono (by decide)


/-- A decreasing finite step function is a nonnegative mixture of indicators
of initial intervals. Only the total mass of the jumps is charged. -/
theorem step_bracket (hnn : 0 ≤ N) (hp : 0 < P) (hl : log P ≤ dy 82000)
    (hx : dy 299999 ≤ log N) (hs : 1/dy 11524 ≤ h) {ι : Type*} (s : Finset ι)
    (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hcap : (∑ i ∈ s,w i) ≤ 1) :
    |(∑ i ∈ s,w i * (cdf P N (h*t i)/h)) - ∑ i ∈ s,w i*t i| ≤ 1/dy 12000 := by
  have hh := (one_div_pos.mpr (dy_pos _)).trans_le hs
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_of_le_one_left (one_div_pos.mpr (dy_pos 12000)).le hcap)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw i hi)]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  have bound := scaled_cdf hnn hp hl hx hs (mul_nonneg hh.le (ht i hi))
  rw [show ∀ a : ℝ, |a|/h = |a/h| from fun a => by rw [abs_div,abs_of_pos hh]] at bound
  simpa only [sub_div,mul_div_cancel_left₀ _ hh.ne'] using bound

end
end Erdos287.Scheme17ThirteenFarCDF

namespace Erdos287.Scheme17ThirteenFarPresieve
open Finset Real Erdos287GapTheory.AffineSieve Scheme11Grouped
open Scheme12ExplicitFar Scheme12FarAssembly Scheme17ThirteenFarCDF Scheme13SparseLayouts
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {ι : Type*} [Fintype ι] {A : ι → ℕ} {K n d : ℕ}

theorem precut_log (hk : (K:ℝ) ≤ dy 11504) :
    ((precut K+1:ℕ):ℝ) ≤ dy 23029 := by
  have e : (1000000:ℝ) ≤ dy 20 := by norm_num [dy]
  have h : (K:ℝ)^2 ≤ dy (11504+11504) := by
    rw [← dy_add,sq]
    exact mul_self_le_mul_self (by positivity) hk
  have a := mul_le_mul e h (sq_nonneg _) (dy_pos _).le
  rw [dy_add] at a
  unfold precut
  push_cast
  exact (add_le_add a (dy_one (20+(11504+11504)))).trans_eq (dy_double _)

theorem numeric (hk : (K:ℝ) ≤ dy 11504) :
    (K:ℝ)*((K:ℝ)+1)*(2*dy 58000) + ((precut K+1:ℕ):ℝ)*log 4 ≤ dy 82000 := by
  have ka := (add_le_add hk (dy_one 11504)).trans_eq (dy_double _)
  have h := mul_le_mul hk ka (by positivity) (dy_pos _).le
  have b := mul_le_mul_of_nonneg_right h (dy_pos 58001).le
  rw [dy_add,dy_add] at b
  have f := mul_le_mul (precut_log hk) (show log 4 ≤ dy 1 by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow,dy,pow_one]
    push_cast; linarith [log_two_lt_d9]) (log_nonneg (by norm_num)) (dy_pos _).le
  rw [dy_add] at f
  have r : 2*dy 58000 = dy 58001 := by rw [two_mul,dy_double]
  rw [r]
  exact (add_le_add (b.trans (dy_mono (by decide : _ ≤ 81999)))
    (f.trans (dy_mono (by decide : _ ≤ 81999)))).trans_eq (dy_double _)

theorem premod_log {U P : ℕ} (hp : 0 < P) (hu : 4 ≤ U) (bound : U ≤ tower 58000)
    (hk : (K:ℝ) ≤ dy 11504) (h : P ≤ ((U^2)^(K+1))^K * 4^(precut K+1)) :
    log P ≤ dy 82000 := by
  have up : 0 < U := by omega
  have hg := log_le_log (by positivity : 0 < (P:ℝ)) (Nat.cast_le.mpr h)
  have hs : log U ≤ dy 58000 := tower_log_le (h:=58000) up bound
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_pow, log_pow,log_pow,log_pow,log_pow] at hg
  push_cast at hg
  refine hg.trans (le_trans ?_ (numeric hk))
  rw [Nat.cast_add,Nat.cast_one]
  rw [mul_assoc (K:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs zero_le_two) (add_nonneg (Nat.cast_nonneg K) zero_le_one))
     (Nat.cast_nonneg K)) le_rfl

end
end Erdos287.Scheme17ThirteenFarPresieve

namespace Erdos287.Scheme17ThirteenBoxLaw
open Finset MeasureTheory Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel Ordinary PrimeConditioned Maynard.Cube Transfer
open Scheme17ThirteenFarCDF Scheme10.KernelBox
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {P : ℕ} {N h W : ℝ}

theorem compare_cut (hnn : 0 ≤ N) (hp : 0 < P) (hl : log P ≤ dy 82000)
    (hx : dy 299999 ≤ log N) (hs : 1/dy 11524 ≤ h) (hw : 1 < W)
    (hc : h*(W-1) ≤ 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 (W-1)))
    (hm : Measurable f) (hd : AntitoneOn f (Set.Icc 0 (W-1))) (h0 : f 0 = 1)
    (he : ∀ y ∈ Set.Icc 0 (W-1), 0 ≤ f y) :
    |total P N (cut N h W f) / (residueDensity P * log N * h) -
      ∫ y in Set.Icc 0 (W-1), f y| ≤ 1/dy 12000 := by
  have hn := (Real.log_pos_iff hnn).mp ((dy_pos _).trans_le hx)
  have hh := (one_div_pos.mpr (dy_pos _)).trans_le hs
  let s := (sieveAtoms P N).filter (fun i => arg N h i ≤ W-1)
  let w := fun i : ℕ => (i.totient:ℝ)⁻¹ / (residueDensity P * log N * h)
  have eq : total P N (cut N h W f) / (residueDensity P * log N * h) =
      ∑ i ∈ s, w i * f (arg N h i) := by
    unfold s total w
    rw [sum_filter, sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold cut
    split <;> simp only [div_eq_mul_inv] <;> ring
  rw [eq]
  apply Scheme13Layer.compare (sub_nonneg.mpr hw.le) hf hm hd h0 he
  · intro i hi
    exact ⟨arg_nonneg hn hh i,(mem_filter.mp hi).2⟩
  intro u hu
  have uh := (mul_le_mul_of_nonneg_left hu.2 hh.le).trans hc
  have se : s.filter (fun i => arg N h i ≤ u) = sieveAtoms P (N^(h*u)) := by
    rw [← atoms_le hn hh uh]
    ext i
    simp only [s,mem_filter]
    exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,b.trans hu.2⟩,b⟩⟩
  rw [← sum_filter,se]
  unfold w
  rw [← sum_div,← div_div]
  change |cdf P N (h*u)/h - u| ≤ _
  have b := step_bracket hnn hp hl hx hs ({0} : Finset ℕ) (fun _ => 1) (fun _ => u)
    (fun _ _ => zero_le_one) (fun _ _ => hu.1) (by simp)
  simpa only [sum_singleton,one_mul] using b

end
end Erdos287.Scheme17ThirteenBoxLaw

namespace Erdos287.Scheme17ThirteenTilt
open Finset MeasureTheory Real Erdos287GapTheory.AffineSieve
open Scheme17ThirteenFarCDF Scheme10.KernelBox Scheme17ThirteenBoxLaw
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {P : ℕ} {N h W : ℝ}

structure SharpMoments (P : ℕ) (N h W : ℝ) : Prop where
  first : log W - 1/dy 12000 ≤ total P N (value N h W)/(residueDensity P*log N*h)
  second : |total P N (fun r => value N h W r ^ 2)/(residueDensity P*log N*h) -
      (1-1/W)| ≤ 1/dy 12000
  tilted : total P N (fun r => tilted N h W r * value N h W r ^ 2) /
     (residueDensity P*log N*h) ≤ (1-1/W) * exp (drift W) + 1/dy 12000

theorem three_moments (hnn : 0 ≤ N) (hp : 0 < P) (hl : log P ≤ dy 82000)
    (hx : dy 299999 ≤ log N) (hs : 1/dy 11524 ≤ h) (hw : 1 < W)
    (hc : h*(W-1) ≤ 1) : SharpMoments P N h W := by
  have gm : Measurable g := by unfold g; fun_prop
  have g0 : g 0 = 1 := by simp [g]
  have step := @compare_cut P N h W hnn hp hl hx hs hw hc
  constructor
  · have u := @step g g_cont gm g_anti g0 (fun _ hy => g_nonneg hy.1)
    rw [box_first hw] at u
    unfold value
    exact sub_le_iff_le_add'.mpr (by linarith only [(abs_le.mp u).1])
  · have u := @step (fun y => (g y)^2) (g_cont.pow 2) (gm.pow_const 2)
      (fun _ ha _ hb h => pow_le_pow_left₀ (g_nonneg hb.1) (g_anti ha hb h) _)
      (by rw [g0,one_pow]) (fun _ _ => sq_nonneg _)
    have e : cut N h W (fun y => (g y)^2) = fun r => value N h W r ^ 2 := by
      funext r
      unfold value cut
      split <;> simp
    rw [e,box_second hw] at u
    exact u
  · have u := @step (fun y => exp (y/W)*(g y)^2)
      ((Real.continuous_exp.comp_continuousOn (continuousOn_id.div_const W)).mul (g_cont.pow 2)) (by fun_prop)
      (tilted_anti hw) (by simp [g0]) (fun _ _ => by positivity)
    have e : cut N h W (fun y => exp (y/W)*(g y)^2) =
        fun r => tilted N h W r * value N h W r ^ 2 := by
      funext r
      unfold value cut tilted
      split <;> simp
    rw [e] at u
    unfold drift
    linarith only [(abs_le.mp u).2,box_mgf hw]

end
end Erdos287.Scheme17ThirteenTilt

