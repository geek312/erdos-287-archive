import Mathlib

/-! Iterated box integrals. The remaining simplex capacity is tracked by
the sum x of the coordinates integrated so far. -/
namespace Erdos287.Scheme10Tensor
open MeasureTheory Set Real
noncomputable section

def fold (W : ℝ) (w : ℝ → ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | n+1, f, x => ∫ y in Icc 0 (W-1), fold W w n f (x+y) * w y

variable {W : ℝ} {w f : ℝ → ℝ}
structure Weight (W : ℝ) (w : ℝ → ℝ) : Prop where
  cont : ContinuousOn w (Icc 0 (W-1))
  nn : ∀ y ∈ Icc 0 (W-1), 0 ≤ w y

def mass (W : ℝ) (w : ℝ → ℝ) := ∫ y in Icc 0 (W-1), w y

theorem mass_nn (p : Weight W w) : 0 ≤ mass W w :=
  setIntegral_nonneg measurableSet_Icc p.nn

private theorem iw (p : Weight W w) (hf : Antitone f) (x : ℝ) :
    IntegrableOn (fun y => f (x+y) * w y) (Icc 0 (W-1)) := by
  have t : Antitone (fun y => f (x+y)) := fun _ _ h => hf (by gcongr)
  exact ((t.antitoneOn _).integrableOn_isCompact isCompact_Icc).mul_continuousOn p.cont isCompact_Icc

theorem fold_anti (p : Weight W w) (hf : Antitone f) (n : ℕ) :
    Antitone (fold W w n f) := by
  induction n with
  | zero => simpa [fold] using hf
  | succ n ih =>
    intro x y h
    simp only [fold]
    apply setIntegral_mono_on (iw p ih y) (iw p ih x) measurableSet_Icc
    exact fun t ht => mul_le_mul_of_nonneg_right (ih (by gcongr)) (p.nn t ht)

theorem fold_nonneg (p : Weight W w) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : ℝ) :
    0 ≤ fold W w n f x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    rw [fold]
    exact setIntegral_nonneg measurableSet_Icc (fun y hy => mul_nonneg (ih _) (p.nn y hy))

theorem fold_le (p : Weight W w) (hf : Antitone f) {a : ℝ} (ha : ∀ x, f x ≤ a)
    (n : ℕ) (x : ℝ) : fold W w n f x ≤ a * mass W w ^ n := by
  induction n generalizing x with
  | zero => simpa [fold] using ha x
  | succ n ih =>
    rw [fold,pow_succ,← mul_assoc]
    refine le_trans (setIntegral_mono_on (iw p (fold_anti p hf n) x)
      (iw p (antitone_const (c := a * mass W w ^ n)) x) measurableSet_Icc
      (fun t ht => mul_le_mul_of_nonneg_right (ih _) (p.nn t ht))) ?_
    rw [integral_const_mul]
    exact le_rfl

theorem fold_full (p : Weight W w) (hf : Antitone f) {a T : ℝ} (ha : ∀ x ≤ T, a ≤ f x)
    (n : ℕ) (x : ℝ) (hx : x + n * (W-1) ≤ T) : a * mass W w ^ n ≤ fold W w n f x := by
  induction n generalizing x with
  | zero => simpa [fold] using ha x (by simpa using hx)
  | succ n ih =>
    rw [fold,pow_succ,← mul_assoc]
    push_cast at hx
    refine le_trans ?_ (setIntegral_mono_on (iw p (antitone_const (c := a * mass W w ^ n)) x)
      (iw p (fold_anti p hf n) x) measurableSet_Icc (fun t ht =>
        mul_le_mul_of_nonneg_right (ih _ (by linarith [ht.2])) (p.nn t ht)))
    rw [integral_const_mul]
    exact le_rfl

set_option maxHeartbeats 1200000 in
theorem fold_tail (p : Weight W w) (hw : 0 < W) (hf : Antitone f)
    (hnn : ∀ x, 0 ≤ f x) {a T u : ℝ} (ha : 0 ≤ a) (h : ∀ x ≤ T, a ≤ f x)
    (mgf : (∫ y in Icc 0 (W-1), exp (y/W)*w y) ≤ mass W w * exp u)
    (n : ℕ) (x : ℝ) :
    a * mass W w ^ n * (1-exp ((x-T)/W+n*u)) ≤ fold W w n f x := by
  have hq := mass_nn p
  induction n generalizing x with
  | zero =>
    simp only [fold,pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
    by_cases ht : x ≤ T
    · exact (mul_le_of_le_one_right ha (sub_le_self _ (exp_pos _).le)).trans (h x ht)
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr
        (one_le_exp_iff.mpr (div_nonneg (by linarith) hw.le)))).trans (hnn x)
  | succ n ih =>
    rw [fold]
    let b := a * mass W w ^ n
    let d := b * exp ((x-T)/W+n*u)
    have hd : 0 ≤ d := by unfold d b; positivity
    have h1 : IntegrableOn (fun y => b*w y) (Icc 0 (W-1)) :=
      (continuousOn_const.mul p.cont).integrableOn_Icc
    have h2 : IntegrableOn (fun y => d*(exp (y/W)*w y)) (Icc 0 (W-1)) :=
      (continuousOn_const.mul ((show ContinuousOn (fun y : ℝ => exp (y/W))
        (Icc 0 (W-1)) by fun_prop).mul p.cont)).integrableOn_Icc
    calc
      _ = b * mass W w - d*(mass W w * exp u) := by
          push_cast; rw [pow_succ,show (x-T)/W+((n:ℝ)+1)*u=(x-T)/W+n*u+u by ring,exp_add]
          unfold d b; ring
      _ ≤ b * mass W w - d*(∫ y in Icc 0 (W-1), exp (y/W)*w y) := by gcongr
      _ = ∫ y in Icc 0 (W-1), (b*w y - d*(exp (y/W)*w y)) := by
          rw [integral_sub h1 h2,integral_const_mul,integral_const_mul]; rfl
      _ ≤ _ := by
          apply setIntegral_mono_on (h1.sub h2) (iw p (fold_anti p hf n) x) measurableSet_Icc
          intro y hy
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (x+y)) (p.nn y hy))
          dsimp [d,b]
          rw [show (x+y-T)/W+n*u=(x-T)/W+n*u+y/W by ring,exp_add ((x-T)/W+n*u) (y/W)]
          exact le_of_eq (by ring)

end
end Erdos287.Scheme10Tensor
