import Erdos287.Scheme12Relative
import Erdos287.Scheme12ExplicitFar
import Erdos287GapTheory.SieveNormalization

/-! Normalized sieve masses and nonnegative mixtures of initial intervals.
Large dyadic powers are compared by their exponents. -/
namespace Erdos287.Scheme12FarCDF
open Real Finset Erdos287GapTheory.AffineSieve Scheme12Relative Scheme12ExplicitFar
noncomputable section

def dy (n : ℕ) : ℝ := (2:ℝ)^n

theorem dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity

theorem dy_mono {n m : ℕ} (h : n ≤ m) : dy n ≤ dy m :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

theorem dy_add (m n : ℕ) : dy m * dy n = dy (m+n) := (pow_add _ _ _).symm

theorem log_onset_general {N h : ℕ} (big : tower (h+1) ≤ N) :
    dy h ≤ log N := by
  have hn : 0 < tower (h+1) := by unfold tower; positivity
  apply le_trans _ (Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < tower (h+1))
    (by exact_mod_cast big : (tower (h+1):ℝ) ≤ N))
  unfold tower
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  unfold dy
  have hh : (1:ℝ) ≤ 2*log 2 := by linarith [Real.log_two_gt_d9]
  simpa only [mul_one,mul_assoc] using mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^h)

theorem log_onset {N : ℕ} (big : tower 40000 ≤ N) : dy 39999 ≤ log N := by
  apply log_onset_general (h:=39999)
  exact Eq.mp (congrArg (fun n => tower n ≤ N) (show 40000 = 39999+1 by decide)) big

variable {P : ℕ} {N h u b K : ℝ}

def err (P : ℕ) (N : ℝ) := ((2+log P)*exp 4)*(1+log P)^2/log N

def cdf (P : ℕ) (N u : ℝ) := sieveMass P (N^u)/(residueDensity P*log N)

theorem constant_bounds (hp : 0 < P) (hl : log P ≤ dy 7100) :
    (residueDensity P)⁻¹ ≤ dy 14202 ∧ ((2+log P)*exp 4)*(1+log P)^2 ≤ dy 21310 := by
  have lp := log_nonneg (show (1:ℝ) ≤ P by exact_mod_cast hp)
  have two : 2 ≤ dy 7100 := by
    simpa only [dy,pow_one] using dy_mono (show 1 ≤ 7100 by decide)
  have hf : 2 + log P ≤ dy 7101 := by
    have e : dy 7101 = dy 7100*2 := pow_succ (2:ℝ) 7100
    linarith only [e,two,hl]
  have hz : (1+log P)^2 ≤ dy 14202 := by
    have t : 1+log P ≤ dy 7101 := by linarith
    rw [sq,show dy 14202 = dy 7101*dy 7101 from (dy_add 7101 7101).symm]
    exact mul_self_le_mul_self (by positivity) t
  have he : exp 4 ≤ dy 6 := by
    apply (Real.le_log_iff_exp_le (dy_pos 6)).mp
    unfold dy; rw [log_pow]; norm_num; linarith [Real.log_two_gt_d9]
  refine ⟨(inv_density_le hp).trans hz,?_⟩
  have main := mul_le_mul (mul_le_mul hf he (exp_pos 4).le (dy_pos _).le) hz
    (sq_nonneg _) (mul_nonneg (dy_pos _).le (dy_pos _).le)
  rw [dy_add,dy_add] at main
  exact main.trans (dy_mono (by decide))

theorem err_bound (hp : 0 < P) (hl : log P ≤ dy 7100) (hx : dy 39999 ≤ log N) :
    err P N ≤ 1/dy 5890 := by
  have xp := (dy_pos _).trans_le hx
  rw [err,div_le_div_iff₀ xp (dy_pos 5890),one_mul]
  have hmul := mul_le_mul_of_nonneg_right (constant_bounds hp hl).2 (dy_pos 5890).le
  rw [dy_add] at hmul
  exact hmul.trans ((dy_mono (by decide : 21310+5890 ≤ 39999)).trans hx)

theorem scaled_cdf (hnn : 0 ≤ N) (hp : 0 < P) (hl : log P ≤ dy 7100) (hx : dy 39999 ≤ log N)
    (hs : 1/dy 890 ≤ h) (hu : 0 ≤ u) :
    |cdf P N u-u|/h ≤ 1/dy 5000 := by
  have xp := (dy_pos _).trans_le hx
  have hn : 1<N := (Real.log_pos_iff hnn).mp xp
  have hh := (one_div_pos.mpr (dy_pos _)).trans_le hs
  rw [div_le_iff₀ hh]
  apply ((sieve_cdf hp hn hu).trans (err_bound hp hl hx)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (one_div_pos.mpr (dy_pos 5000)).le)
  rw [div_mul_div_comm,one_mul,dy_add]

theorem mass_lower (hnn : 0 ≤ N) (hp : 0 < P) (hl : log P ≤ dy 7100) (hx : dy 39999 ≤ log N)
    (hb : 447/1000 ≤ b) : (1-τ)*b/2 ≤ cdf P N (b/2) := by
  have hn : 1<N := (Real.log_pos_iff hnn).mp ((dy_pos _).trans_le hx)
  have small : 1/dy 5890 ≤ 1/dy 26 :=
    one_div_le_one_div_of_le (dy_pos _) (dy_mono (by decide))
  have c : |cdf P N (b/2)-b/2| ≤ 1/dy 26 :=
    (sieve_cdf hp hn (show 0 ≤ b/2 by linarith)).trans ((err_bound hp hl hx).trans small)
  have l := (abs_le.mp c).1
  rw [show dy 26 = 67108864 by norm_num [dy]] at l
  unfold τ; linarith only [l,hb]

theorem tilted_error (hk : K ≤ dy 873) : 8*K*(1/dy 5000) ≤ 1 := by
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (dy_pos _),one_mul]
  apply (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 8)).trans
  rw [show (8:ℝ) = dy 3 by norm_num [dy],dy_add]
  exact dy_mono (by decide)


/-- A decreasing finite step function is a nonnegative mixture of indicators
of initial intervals. Only the total mass of the jumps is charged. -/
theorem step_bracket (hnn : 0 ≤ N) (hp : 0 < P) (hl : log P ≤ dy 7100)
    (hx : dy 39999 ≤ log N) (hs : 1/dy 890 ≤ h) {ι : Type*} (s : Finset ι)
    (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hcap : (∑ i ∈ s,w i) ≤ 1) :
    |(∑ i ∈ s,w i * (cdf P N (h*t i)/h)) - ∑ i ∈ s,w i*t i| ≤ 1/dy 5000 := by
  have hh := (one_div_pos.mpr (dy_pos _)).trans_le hs
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_of_le_one_left (one_div_pos.mpr (dy_pos 5000)).le hcap)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw i hi)]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  have bound := scaled_cdf hnn hp hl hx hs (mul_nonneg hh.le (ht i hi))
  rw [show ∀ a : ℝ, |a|/h = |a/h| from fun a => by rw [abs_div,abs_of_pos hh]] at bound
  simpa only [sub_div,mul_div_cancel_left₀ _ hh.ne'] using bound

theorem mass_lower_onset {M : ℕ} (hp : 0 < P) (hl : log P ≤ dy 7100)
    (big : tower 40000 ≤ M) (hb : 447/1000 ≤ b) :
    (1-τ)*b/2 ≤ sieveMass P ((M:ℝ)^(b/2))/(residueDensity P*log M) :=
  mass_lower (Nat.cast_nonneg M) hp hl (log_onset big) hb

theorem tilted_error_far : 8*(5*dy 870)*(1/dy 5000) ≤ 1 := by
  apply tilted_error
  have h := mul_le_mul_of_nonneg_right (show (5:ℝ) ≤ dy 3 by norm_num [dy]) (dy_pos 870).le
  rw [dy_add] at h
  exact h

end
end Erdos287.Scheme12FarCDF
