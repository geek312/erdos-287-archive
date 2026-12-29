import Erdos287.Scheme15RoughCharacter

/-! The analytic input concerns one rough Dirichlet series at a time.
The residual is at half-integer endpoints. -/
namespace Erdos287.Scheme15Rough
open MeasureTheory Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def OpenStrip (F X : ℕ) : Prop :=
  ∀ (n : ℕ) [NeZero n], n ≤ F * X → ∀ χ : DirichletCharacter ℂ n,
    χ.IsPrimitive → ∀ s : ℂ, 1/2 < s.re → s.re < 1 → χ.LFunction s ≠ 0

theorem strip_of_grh (g : Scheme7.DirichletGRH) (F X : ℕ) : OpenStrip F X := by
  intro n _ _ χ prim s hs hi hz
  exact hs.ne' (g n χ prim s (by linarith) hi hz)

def line (ε t : ℝ) : ℂ := (((1:ℝ)/2 + ε):ℂ) + t * Complex.I

def edge (f : Factor) (ε t : ℝ) : ℂ :=
  (((f.hi:ℝ)+1/2:ℝ):ℂ)^(line ε t) - (((f.lo:ℝ)-1/2:ℝ):ℂ)^(line ε t)

def vertical (D : ℂ → ℂ) (ε t : ℝ) : ℂ :=
  D (line ε t) / ((2 * Real.pi:ℂ) * line ε t)

def segment (X : ℕ) : Set ℝ := Set.Icc (-((X:ℝ)^3)) ((X:ℝ)^3)

variable {F h : ℕ}

/-- Truncated formula, continuation and a weighted vertical mean.
No estimates for sums over tuples or moduli are assumed. -/
def PerronData (X r : ℕ) (ε : ℝ) (f : Factor) (χ : DirichletCharacter ℂ h)
    (ψ : DirichletCharacter ℂ F) : Prop :=
  ∃ D : ℂ → ℂ, DifferentiableOn ℂ D {s | 1/2 < s.re} ∧
    (∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => if n = 0 then 0 else
      twisted X r f.tag χ ψ n / (n:ℂ)^s) (D s)) ∧
    ‖interval X r f χ ψ -
      ∫ t in segment X, edge f ε t * vertical D ε t‖ ≤ 1 ∧
    IntegrableOn (fun t => ‖vertical D ε t‖) (segment X) ∧
    (∫ t in segment X, ‖vertical D ε t‖) ≤ (X:ℝ)^ε

def RoughPerron (onset : ℕ → ℝ → ℕ) : Prop :=
  ∀ F : ℕ, ∀ [NeZero F], ∀ ε : ℝ, 0 < ε → ε < 1/4 → ∀ X : ℕ,
    onset F ε ≤ X → OpenStrip F X → ∀ (h : ℕ) [NeZero h], h ≤ X → h.Coprime F →
    ∀ (χ : DirichletCharacter ℂ h) (ψ : DirichletCharacter ℂ F), χ ≠ 1 →
    ∀ r : ℕ, 1 ≤ r → r ≤ X → ∀ f : Factor, 1 ≤ f.lo → f.lo ≤ f.hi →
      f.hi ≤ X → PerronData X r ε f χ ψ

private theorem endpoint {x y X ε t : ℝ} (yp : 0 < y) (yx : y ≤ 2*x)
    (xX : x ≤ X) (ep : 0 < ε) (eu : ε ≤ 1) :
    ‖(y:ℂ)^(line ε t)‖ ≤ 4 * √x * X^ε := by
  have xp : 0 < x := by linarith
  have Xp : 0 < X := by linarith
  have sq : √y ≤ 2 * √x := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,Real.sq_sqrt xp.le]
    linarith
  have pow : y^ε ≤ 2 * X^ε := by
    refine (Real.rpow_le_rpow yp.le (show y ≤ 2 * X by linarith) ep.le).trans ?_
    rw [Real.mul_rpow (by norm_num) Xp.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) eu
  have re : (line ε t).re = 1/2 + ε := by simp [line]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos yp,re,Real.rpow_add yp,← Real.sqrt_eq_rpow]
  exact (mul_le_mul sq pow (by positivity) (by positivity)).trans_eq (by ring)

theorem edge_le {X : ℕ} {f : Factor} {ε : ℝ} (ep : 0 < ε) (eu : ε ≤ 1)
    (fl : 1 ≤ f.lo) (fh : f.lo ≤ f.hi) (fu : f.hi ≤ X) (t : ℝ) :
    ‖edge f ε t‖ ≤ 8 * √(f.hi:ℝ) * (X:ℝ)^ε := by
  have a : (1:ℝ) ≤ f.lo := by exact_mod_cast fl
  have b : (f.lo:ℝ) ≤ f.hi := by exact_mod_cast fh
  have c : (f.hi:ℝ) ≤ X := by exact_mod_cast fu
  have left := endpoint (t:=t) (show 0 < (f.lo:ℝ) - 1/2 by linarith)
    (by linarith) c ep eu
  have right := endpoint (t:=t) (show 0 < (f.hi:ℝ) + 1/2 by linarith)
    (by linarith) c ep eu
  exact ((norm_sub_le _ _).trans (add_le_add right left)).trans_eq (by ring)

theorem interval_le {X r : ℕ} {f : Factor} {ε : ℝ}
    {χ : DirichletCharacter ℂ h} {ψ : DirichletCharacter ℂ F}
    (ep : 0 < ε) (eu : ε ≤ 1) (large : 10 ≤ (X:ℝ)^ε)
    (fl : 1 ≤ f.lo) (fh : f.lo ≤ f.hi) (fu : f.hi ≤ X)
    (d : PerronData X r ε f χ ψ) :
    ‖interval X r f χ ψ‖ ≤ √(f.hi:ℝ) * ((X:ℝ)^ε)^3 := by
  obtain ⟨D,_,_,res,integ,mean⟩ := d
  let T := (X:ℝ)^ε
  let b := √(f.hi:ℝ)
  have b1 : 1 ≤ b := Real.one_le_sqrt.mpr (by exact_mod_cast fl.trans fh)
  have T1 : 1 ≤ T := by change 1 ≤ (X:ℝ)^ε; linarith
  have z : 1 ≤ b * T^2 := one_le_mul_of_one_le_of_one_le b1 (one_le_pow₀ T1)
  have bound : ‖∫ t in segment X, edge f ε t * vertical D ε t‖ ≤ 8 * b * T * T := by
    refine (norm_integral_le_of_norm_le
      (g:= fun t => 8*b*T*‖vertical D ε t‖) (integ.const_mul _) ?_).trans ?_
    · filter_upwards with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (edge_le ep eu fl fh fu t) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left mean (by unfold b T; positivity)
  refine ((norm_le_norm_sub_add _ _).trans (add_le_add res bound)).trans ?_
  change 1 + 8 * b * T * T ≤ b * T^3
  have gain : 10 * (b*T^2) ≤ T * (b*T^2) := mul_le_mul_of_nonneg_right large (by linarith)
  linarith

end
end Erdos287.Scheme15Rough
