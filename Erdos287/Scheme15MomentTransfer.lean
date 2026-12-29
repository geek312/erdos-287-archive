import Erdos287.Scheme15Boxes

/-! Charges are unestimated finite sums, prior to the spectral and short twist
bounds. The eighth power allows for three applications of Cauchy. -/
namespace Erdos287.Scheme15Spectral
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1400000

open Scheme15Poly Scheme15Rough

variable {β α t e δ : ℝ} {F : ℕ} [NeZero F]

def Residual (F : ℕ) [NeZero F] (δ : ℝ) (d X : ℕ) (R : ℝ) : Prop :=
  R = 0 ∨ ∃ (k : ℕ) (f : Fin k → Factor) (V : ℝ) (H r s : ℕ) (a : (ZMod F)ˣ),
    0<V ∧ Admissible δ X f V H r s ∧ R = average X f H r s a d / V^2

def Large (F : ℕ) [NeZero F] (A : ℕ → ℝ) (β α t δ : ℝ) (a d X : ℕ) (z : ℝ) : Prop :=
  ∃ e R S : ℝ, Envelope β α t e ∧ Residual F δ d X R ∧ Charge A (-e-t/2) X S ∧
    (|z| * (log X)^a / X)^8 ≤ 1 + (log X)^(8*a+d) * (R + S + (X:ℝ)^(e+t/2))

theorem residual_le (rv : RoughShortTwistVariance) (F : ℕ) [NeZero F]
    (h : 0 < δ) (u : δ < 1) (a d : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ X : ℕ in atTop, ∀ R, Residual F δ d X R →
      (log X)^a * R ≤ B := by
  obtain ⟨B,p,w⟩ := rv F δ h u a d
  refine ⟨B,p,?_⟩
  filter_upwards [w,eventually_ge_atTop 2] with X b hx R m
  have x : (2:ℝ) ≤ X := by exact_mod_cast hx
  have l := log_pos (show (1:ℝ)<X by linarith)
  rcases m with rfl|⟨k,f,V,H,r,s,c,v,j,rfl⟩
  · simpa using p.le
  have bound := b k f V H r s c j
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  gcongr
  linarith

theorem paid (h : 0<δ) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, (log X)^k * (X:ℝ)^(-δ) ≤ 1 := by
  have d : 0 < δ/((k:ℝ)+1) := by positivity
  have w := (isLittleO_log_rpow_atTop d).def zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually w, eventually_ge_atTop 2] with X u hx
  have xx : (2:ℝ) ≤ X := by exact_mod_cast hx
  have x : 1 ≤ (X:ℝ) := by linarith
  have xp := zero_lt_one.trans_le x
  have l := log_pos (show (1:ℝ)<X by linarith)
  simp only [norm_eq_abs,abs_of_pos l,abs_of_nonneg (rpow_nonneg xp.le _),one_mul] at u
  rw [Real.rpow_neg xp.le,← div_eq_mul_inv,div_le_one (by positivity)]
  refine (pow_le_pow_left₀ l.le u k).trans ?_
  rw [← Real.rpow_mul_natCast xp.le]
  apply Real.rpow_le_rpow_of_exponent_le x
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem large_estimate (li : LichtmanQuintilinearBound) (rv : RoughShortTwistVariance)
    (p : Strip β α t) (F : ℕ) [NeZero F] (A : ℕ → ℝ) (h : 0 < δ) (u : δ < 1)
    (a d : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ X : ℕ in atTop, ∀ z, Large F A β α t δ a d X z →
      |z| ≤ B*X/(log X)^a := by
  let j := 8*a+d
  have tp := p.tp
  obtain ⟨B,b,r⟩ := residual_le rv F h u j d
  obtain ⟨C,c,s⟩ := savings li A (show 0<t/2 by positivity)
  let K := 1+B+C+1
  have kp : 1 ≤ K := by unfold K;linarith
  refine ⟨K,zero_lt_one.trans_le kp,?_⟩
  filter_upwards [r,paid (show 0<t/2/2 by positivity) j,eventually_ge_atTop 2]
    with X ok pay hx z cert
  have xx : (2:ℝ) ≤ X := by exact_mod_cast hx
  have x : 1 ≤ (X:ℝ) := by linarith
  have xp := zero_lt_one.trans_le x
  have l := log_pos (show (1:ℝ)<X by linarith)
  obtain ⟨e,R,S,eok,re,⟨k,t',w,m,v,eq⟩,out⟩ := cert
  have eg := envelope_le p eok
  have spec := s X (by omega) S ⟨k,t',w,m,
    v.trans (Real.rpow_le_rpow_of_exponent_le x (by linarith)),eq⟩
  have lv : 0 ≤ (log X)^j := by positivity
  have cost : (log X)^j * S ≤ C := by
    refine (mul_le_mul_of_nonneg_left spec lv).trans ?_
    rw [mul_left_comm]
    apply mul_le_of_le_one_right c.le
    rwa [neg_div]
  have rem : (log X)^j * (X:ℝ)^(e+t/2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le x
      (show e+t/2 ≤ -(t/2/2) by linarith)) lv).trans pay
  have u₁ : (|z| * (log X)^a / X)^8 ≤ K := by
    refine out.trans ?_
    change 1+(log X)^j*(R+S+(X:ℝ)^(e+t/2)) ≤ 1+B+C+1
    linarith only [ok R re,cost,rem]
  rw [le_div_iff₀ (by positivity),← div_le_iff₀ xp]
  apply (pow_le_pow_iff_left₀ (by positivity) (zero_le_one.trans kp) (by decide : 8≠0)).mp
  exact u₁.trans (le_self_pow₀ kp (by decide : 8≠0))

end
end Erdos287.Scheme15Spectral
