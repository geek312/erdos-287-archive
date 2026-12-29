import Mathlib

/-! Logarithmic minor-arc parameters for the explicit Vaughan inequality. -/
open Filter Real
namespace Erdos287PrimeTheory.Vinogradov
noncomputable section

/-- The right side of Vaughan's Type I and Type II estimate, with equal cutoffs. -/
def envelope (n q u : ℕ) : ℝ :=
  Chebyshev.psi u +
    (32*((n:ℝ)/q+u+q)*log (2*(u:ℝ)*q)*log n +
     16*((n:ℝ)/q+u*u+q)*log (2*(u:ℝ)*u*q)*log ((u:ℝ)*u)) +
    6*((Nat.log 2 n:ℝ)+1)*√n*log n*
      √(((n:ℝ)/u+n/u+n/q+q)*log (2*(n:ℝ)*q))

private theorem envelope_le {n q u : ℕ} (X L H : ℝ)
    (hX : 2≤X) (hL : 1≤L) (hLX : L=log X) (hH : 1≤H)
    (hn : 0<n) (hnX : (n:ℝ)≤2*X)
    (hq : H^2≤q) (hqX : (q:ℝ)≤X/H^2)
    (hu : H^2≤u) (hu2 : (u:ℝ)*u≤X/H^2) : envelope n q u ≤ 2000*(X/H)*L^3 := by
  let Z := X/H^2
  have xp : 0<X := by linarith
  have hp : 0<H := by linarith
  have lp : 0<L := by linarith
  have Zpos : 0<Z := by dsimp [Z]; positivity
  have H2 : 1≤H^2 := one_le_pow₀ hH
  have up : 1≤(u:ℝ) := H2.trans hu
  have qp : 1≤(q:ℝ) := H2.trans hq
  have uZ : (u:ℝ)≤Z := (le_mul_of_one_le_left (by positivity) up).trans hu2
  have zX : Z ≤ X := div_le_self xp.le H2
  have zW : Z ≤ X/H := div_le_div_of_nonneg_left xp.le hp (by nlinarith)
  have nu : (n:ℝ)/u ≤ 2*Z := calc
    _ ≤ (2*X)/H^2 := div_le_div₀ (by positivity) hnX (by positivity) hu
    _ = _ := by dsimp [Z]; ring
  have nq : (n:ℝ)/q ≤ 2*Z := calc
    _ ≤ (2*X)/H^2 := div_le_div₀ (by positivity) hnX (by positivity) hq
    _ = _ := by dsimp [Z]; ring
  have uX := uZ.trans zX
  have qX := hqX.trans zX
  have uvX := hu2.trans zX
  have logpow (x : ℝ) (hx : 0<x) {k : ℕ} (bound : x≤X^k) : log x ≤ k*L := by
    simpa [hLX,log_pow] using log_le_log hx bound
  have ln : log n ≤ 2*L := logpow _ (by exact_mod_cast hn) (hnX.trans (by nlinarith))
  have luv : log ((u:ℝ)*u) ≤ L := by simpa [hLX] using log_le_log (by positivity) uvX
  have lq (y : ℝ) (yp : 0<y) (yX : y≤X) : log (2*y*q) ≤ 3*L := by
    apply logpow _ (by positivity)
    calc 2*y*q ≤ X*X*X := by gcongr
         _ = X^3 := by ring
  have lnq : log (2*(n:ℝ)*q) ≤ 4*L := by
    apply logpow _ (by positivity)
    calc 2*(n:ℝ)*q ≤ X*(X^2)*X := by gcongr; exact hnX.trans (by nlinarith)
         _ = X^4 := by ring
  have l2 : (1/2:ℝ)<log 2 := by linarith [Real.log_two_gt_d9]
  have dyad : (Nat.log 2 n:ℝ)+1 ≤ 5*L := by
    have h := natLog_le_logb n 2
    rw [logb] at h
    have h' := (le_div_iff₀ (by linarith : 0<log 2)).mp h
    nlinarith only [ln,h',hL,mul_nonneg (Nat.cast_nonneg (Nat.log 2 n)) (sub_nonneg.mpr l2.le)]
  have psi : Chebyshev.psi u ≤ 8*Z := by
    have l4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    exact (Chebyshev.psi_le_const_mul_self (by positivity)).trans (by gcongr; linarith)
  have d1 : (n:ℝ)/q +u+q ≤ 4*Z := by linarith only [nq,uZ,hqX]
  have d2 : (n:ℝ)/q +(u:ℝ)*u+q ≤ 4*Z := by linarith only [nq,hu2,hqX]
  have d3 : (n:ℝ)/u+n/u+n/q+q ≤ 7*Z := by linarith only [nq,nu,hqX]
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have mul1 {a b : ℝ} (ha : 1≤a) (hb : 1≤b) : 1≤a*b := one_le_mul_of_one_le_of_one_le ha hb
  have lu0 : 0≤log (2*(u:ℝ)*q) := log_nonneg (mul1 (mul1 (by norm_num) up) qp)
  have luu0 : 0≤log ((u:ℝ)*u) := log_nonneg (mul1 up up)
  have luuq0 : 0≤log (2*(u:ℝ)*u*q) := log_nonneg (mul1 (mul1 (mul1 (by norm_num) up) up) qp)
  have lnq0 : 0≤log (2*(n:ℝ)*q) := log_nonneg (mul1 (mul1 (by norm_num) n1) qp)
  have ln0 : 0≤log (n:ℝ) := log_nonneg n1
  have lu3 := lq _ (by positivity) uX
  have luu3 : log (2*(u:ℝ)*u*q) ≤ 3*L := by
    simpa only [mul_assoc] using lq (u*u) (by positivity) uvX
  have h1 : 32*((n:ℝ)/q+u+q)*log (2*(u:ℝ)*q)*log n ≤
      32*(4*Z)*(3*L)*(2*L) := by gcongr
  have h2 : 16*((n:ℝ)/q+u*u+q)*log (2*(u:ℝ)*u*q)*log ((u:ℝ)*u) ≤
      16*(4*Z)*(3*L)*L := by gcongr
  have sn : √(n:ℝ) ≤ 2*√X := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [hnX,Real.sq_sqrt xp.le,xp.le]⟩
  have root : √(((n:ℝ)/u+n/u+n/q+q)*log (2*(n:ℝ)*q)) ≤ 6*L*√Z := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc _ ≤ (7*Z)*(4*L) := by gcongr
         _ ≤ (6*L*√Z)^2 := by
           rw [mul_pow,Real.sq_sqrt Zpos.le]
           nlinarith only [mul_nonneg Zpos.le (show 0≤L^2-L by nlinarith),mul_nonneg Zpos.le lp.le]
  have h3 : 6*((Nat.log 2 n:ℝ)+1)*√n*log n*
        √(((n:ℝ)/u+n/u+n/q+q)*log (2*(n:ℝ)*q)) ≤
      6*(5*L)*(2*√X)*(2*L)*(6*L*√Z) := by gcongr
  have roots : √X*√Z=X/H := by
    dsimp [Z]
    rw [Real.sqrt_div xp.le,Real.sqrt_sq hp.le,← mul_div_assoc,Real.mul_self_sqrt xp.le]
  have h3' : 6*(5*L)*(2*√X)*(2*L)*(6*L*√Z) = 720*(X/H)*L^3 := by
    rw [←roots]; ring
  have le3 : L^2≤L^3 := pow_le_pow_right₀ hL (by decide)
  have W := div_nonneg xp.le hp.le
  have both : Z*L^2 ≤ (X/H)*L^3 := mul_le_mul zW le3 (by positivity) W
  have zlast : Z ≤ (X/H)*L^3 := zW.trans (le_mul_of_one_le_right W (one_le_pow₀ hL))
  unfold envelope
  linarith only [psi,h1,h2,h3,h3',both,zlast,show 0≤(X/H)*L^3 by positivity]

/-- Every reduced approximation with a denominator in the middle logarithmic
range admits cutoffs giving an arbitrary logarithmic saving, uniformly in
the prefix endpoint up to twice the window scale. -/
theorem eventually_envelope (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ u : ℕ, 0<u ∧ ∀ n q : ℕ, 0<n → n≤2*N →
      (log N)^(2*(A+3)) ≤ q → (q:ℝ)≤ N/(log N)^(2*(A+3)) →
      envelope n q u ≤ 2000*N/(log N)^A := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have small := ht.eventually ((isLittleO_log_rpow_rpow_atTop (6*(A+3):ℕ) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/4))
  filter_upwards [small,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with N small hL hn
  let L := log (N:ℝ)
  let H := L^(A+3)
  change 1≤L at hL
  have Lp : 0<L := by linarith
  have H1 : 1≤H := one_le_pow₀ hL
  have Hp : 0<H := by linarith
  have id2 : L^(2*(A+3))=H^2 := by dsimp [H]; rw [←pow_mul]; ring_nf
  have id6 : L^(6*(A+3))=H^6 := by dsimp [H]; rw [←pow_mul]; ring_nf
  change ‖L^((6*(A+3):ℕ):ℝ)‖ ≤ (1/4:ℝ)*‖(N:ℝ)^(1:ℝ)‖ at small
  rw [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),id6] at small
  let u := ⌈H^2⌉₊
  have hu : H^2≤u := Nat.le_ceil _
  have ub : (u:ℝ)≤2*H^2 := by
    have h := Nat.ceil_lt_add_one (by positivity : 0≤H^2)
    dsimp [u]
    linarith only [h,one_le_pow₀ (n:=2) H1]
  refine ⟨u,?_,?_⟩
  · have : (0:ℝ)<u := lt_of_lt_of_le (by positivity) hu
    exact_mod_cast this
  intro n q npos nle qlo qhi
  change L^(2*(A+3)) ≤ q at qlo
  change (q:ℝ)≤N/L^(2*(A+3)) at qhi
  rw [id2] at qlo qhi
  have u2 : (u:ℝ)*u ≤ N/H^2 := by
    apply (le_div_iff₀ (by positivity : 0<H^2)).mpr
    calc _ ≤ (2*H^2)*(2*H^2)*H^2 := by gcongr
         _ ≤ _ := by linarith only [small]
  have b := envelope_le (N:ℝ) L H (by exact_mod_cast hn) hL rfl H1 npos
    (by exact_mod_cast nle) qlo qhi hu u2
  apply b.trans_eq
  change 2000*((N:ℝ)/L^(A+3))*L^3 = 2000*N/L^A
  rw [pow_add]
  field_simp

end
end Erdos287PrimeTheory.Vinogradov