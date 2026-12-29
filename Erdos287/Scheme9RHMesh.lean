import Erdos287.Scheme7GRHConsequences

/-!
# Explicit high-scale consequences of a one-sided prime-gap bound

The hypothesis RHPrimeGapBound remains an analytic input throughout.
-/

namespace Erdos287.Scheme9RH

open Scheme7 Scheme2

set_option exponentiation.threshold 5000
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

private theorem log_ten_bound : Real.log 10 < 7/3 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 10^3)
    (by norm_num : (10 : ℝ)^3 < 2^10)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

set_option maxHeartbeats 1200000 in
private theorem large_scale {x : ℝ} (hx : 224*10^1998 < x) :
    (10^996 + 1 : ℝ) * Real.log x ≤ 7/20 * Real.sqrt x := by
  have xp : 0 < x := by linarith
  have root : 14*10^999 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by norm_num) xp.le).mpr
    linarith
  have upper := Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt x / 10^1000 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt xp.le,
    Real.log_pow] at upper
  norm_num at upper
  linarith only [upper, root, log_ten_bound]

/-- The existing linear chain already gives the claimed strength above the
certified cutoff. -/
theorem unit_steps_gt_10_pow_996_of_cutoff {A : Finset ℕ} (hA : IsExceptionalSet A)
    (hM : 224*10^1998 < A.max' hA.nonempty) (gap : RHPrimeGapBound) :
    10^996 < unitSteps A := by
  change 10^996 + 1 ≤ _
  refine unitSteps_ge_gap_chain hA (by omega) ?_ gap
  have hm : (224 : ℝ)*10^1998 < A.max' hA.nonempty := by exact_mod_cast hM
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using large_scale hm


private noncomputable def shape (t : ℝ) := 1/5 + 218/1000*t + 7/100*t^2
private noncomputable def major (t : ℝ) := 45/100 + 27/100*t

/-- A quadratic grid gains a factor 47/35 over the previous linear chain.
The upper envelope for the square root allows for rounding each grid point. -/
theorem quadratic_mesh {A : Finset ℕ} (hA : IsExceptionalSet A) {r : ℕ}
    (hM : 2*10^200 < A.max' hA.nonempty) (hr : 0 < r)
    (size : 1000*r ≤ A.max' hA.nonempty)
    (scale : (r : ℝ) * Real.log (A.max' hA.nonempty) ≤
        (47/100 : ℝ) * Real.sqrt (A.max' hA.nonempty))
    (gap : RHPrimeGapBound) : r ≤ unitSteps A := by
  let M := A.max' hA.nonempty
  change 2*10^200 < M at hM
  change 1000*r ≤ M at size
  change (r : ℝ) * Real.log M ≤ (47/100 : ℝ) * Real.sqrt M at scale
  have big : (1000000 : ℝ) ≤ M := by exact_mod_cast (show 1000000 ≤ M by omega)
  have rp : 0 < (r : ℝ) := by exact_mod_cast hr
  have mp : 0 < (M : ℝ) := by linarith
  have log_pos := Real.log_pos (show 1 < (M : ℝ) by linarith)
  let v (i : ℕ) := (i : ℝ)/(r : ℝ)
  let u (i : ℕ) := ⌊(M : ℝ)*shape (v i)⌋₊ + 1
  have lo (i : ℕ) : (M : ℝ)*shape (v i) < (u i : ℝ) := by
    dsimp [u]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hi (i : ℕ) : (u i : ℝ) ≤ (M : ℝ)*shape (v i) + 1 := by
    dsimp [u]
    rw [Nat.cast_add, Nat.cast_one]
    gcongr
    exact Nat.floor_le (by unfold shape v; positivity)
  have low : M < 5*u 0 := by
    have h := lo 0
    norm_num [v,shape] at h
    exact_mod_cast (show (M : ℝ) < 5*u 0 by linarith)
  have top : 2*u r ≤ M := by
    have h := hi r
    simp only [v,div_self rp.ne',shape] at h
    exact_mod_cast (show (2 : ℝ)*u r ≤ M by linarith)
  have step (i : ℕ) : (u i : ℝ) + Real.sqrt (u i) * Real.log M < u (i+1) := by
    let t := v i
    let b := major t
    have tp : 0 ≤ t := by dsimp [t,v]; positivity
    have bp : 0 ≤ b := by dsimp [b,major]; positivity
    have sq : shape t + 1/1000 ≤ b^2 := by
      unfold b major shape
      nlinarith [sq_nonneg t]
    have rt : Real.sqrt (u i) ≤ Real.sqrt M * b := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt mp.le]
      have k := mul_le_mul_of_nonneg_left sq mp.le
      have hh : (u i : ℝ) ≤ (M : ℝ)*shape t + 1 := hi i
      linarith only [hh,k,big]
    have prod : Real.sqrt (u i) * Real.log M * (r : ℝ) ≤ (M : ℝ)*(47/100*b) := by
      calc
        _ ≤ (Real.sqrt M*b) * Real.log M * (r : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rt log_pos.le) rp.le
        _ = (Real.sqrt M*b) * ((r : ℝ)*Real.log M) := by ring
        _ ≤ (Real.sqrt M*b) * (47/100 * Real.sqrt M) :=
          mul_le_mul_of_nonneg_left scale (by positivity)
        _ = (Real.sqrt M)^2 * (47/100*b) := by ring
        _ = _ := by rw [Real.sq_sqrt mp.le]
    have inc : (shape (v (i+1))-shape (v i)) * (r : ℝ) ≥ 47/100*b + 1/1000 := by
      have h : v (i+1) = t+1/(r : ℝ) := by dsimp [t,v]; push_cast; ring
      rw [h]
      have ident : (shape (t+1/(r : ℝ))-shape t)*(r : ℝ) =
          218/1000+14/100*t+7/100/(r : ℝ) := by
        unfold shape
        field_simp
        ring
      change (shape (t+1/(r : ℝ))-shape t)*(r : ℝ) ≥ _
      rw [ident]
      unfold b major
      linarith [show (0 : ℝ) < 7/100/(r : ℝ) by positivity]
    have side : (1000 : ℝ)*r ≤ M := by exact_mod_cast size
    apply (mul_lt_mul_iff_left₀ rp).mp
    linarith only [prod, side, mul_le_mul_of_nonneg_left inc mp.le,
      mul_le_mul_of_nonneg_right (hi i) rp.le, mul_lt_mul_of_pos_right (lo (i+1)) rp]
  have mono : StrictMono u := strictMono_nat_of_lt_succ fun i => by
    have e := mul_nonneg (Real.sqrt_nonneg (u i)) log_pos.le
    exact_mod_cast (show (u i : ℝ) < u (i+1) by linarith only [step i, e])
  have supply (x y : ℕ) (hx : 10^190 ≤ x) (hu : x ≤ M)
      (h : (x : ℝ) + Real.sqrt x * Real.log M ≤ y) :
      ∃ p : ℕ, Nat.Prime p ∧ x ≤ p ∧ p ≤ y := by
    obtain ⟨p,hp,l,up⟩ := gap x (by exact_mod_cast hx)
    have pos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have bd := mul_le_mul_of_nonneg_left
      (Real.log_le_log pos (show (x : ℝ) ≤ M by exact_mod_cast hu)) (Real.sqrt_nonneg x)
    exact ⟨p,hp,by exact_mod_cast l.le,
      by exact_mod_cast (show (p : ℝ) ≤ y by linarith only [up,bd,h])⟩
  refine unitSteps_ge_of_chain hA (by change 200 ≤ M; omega) u (mono.strictMonoOn _) low top ?_ ?_
  · intro i hi'
    have s := mono.monotone hi'.le
    have b := mono.monotone (Nat.zero_le i)
    exact supply (u i) _ (by omega) (by omega) (step i).le
  · intro i hi'
    have s := mono.monotone hi'.le
    have b := mono.monotone (Nat.zero_le i)
    apply supply (2*u i) (2*u (i+1)) (by omega) (by omega)
    have rt : Real.sqrt ((2*u i : ℕ) : ℝ) ≤ 2*Real.sqrt (u i) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (u i)]
    have k := mul_le_mul_of_nonneg_right rt log_pos.le
    push_cast at k ⊢
    linarith only [k,step i]

private theorem quadratic_scale {x : ℝ} (hx : 10^2000 < x) :
    (10^996 + 1 : ℝ) * Real.log x ≤ 47/100 * Real.sqrt x := by
  have xp : 0 < x := by linarith
  have root : 10^1000 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by norm_num) xp.le).mpr
    linarith
  have upper := Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt x / 10^1000 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt xp.le,
    Real.log_pow] at upper
  norm_num at upper
  linarith only [upper, root, log_ten_bound]

/-- A round-number cutoff using the quadratic chain. -/
theorem unit_steps_gt_10_pow_996 {A : Finset ℕ} (hA : IsExceptionalSet A)
    (hM : 10^2000 < A.max' hA.nonempty) (gap : RHPrimeGapBound) :
    10^996 < unitSteps A := by
  change 10^996 + 1 ≤ _
  refine quadratic_mesh hA (by omega) (by positivity) (by omega) ?_ gap
  have hm : (10 : ℝ)^2000 < A.max' hA.nonempty := by exact_mod_cast hM
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using quadratic_scale hm

end Erdos287.Scheme9RH
