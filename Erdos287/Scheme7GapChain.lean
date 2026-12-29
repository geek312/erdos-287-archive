import Erdos287.Scheme2ParityLock
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# A uniform mesh for the two prime scales

Use the absolute gap estimate directly. The shorter intervals start
below M/2, so it suffices to take a mesh just above √(M/2) log M.
The same mesh doubled handles the larger scale.
-/

namespace Erdos287.Scheme7

open Scheme2

/-- A one-sided gap of at most √x log x suffices for any integral
number of blocks up to (7/20)√M / log M. -/
theorem unitSteps_ge_gap_chain {A : Finset ℕ} (hA : IsExceptionalSet A)
    (hM : 2*10^200 < A.max' hA.nonempty) {r : ℕ}
    (hscale : (r : ℝ) * Real.log (A.max' hA.nonempty) ≤
        (7/20 : ℝ) * Real.sqrt (A.max' hA.nonempty))
    (hgap : ∀ x : ℝ, 10^190 ≤ x → ∃ p : ℕ, Nat.Prime p ∧ x < p ∧
        (p : ℝ) ≤ x + Real.sqrt x * Real.log x) :
    r ≤ unitSteps A := by
  let M := A.max' hA.nonempty
  change 2*10^200 < M at hM
  change (r : ℝ) * Real.log M ≤ (7/20 : ℝ) * Real.sqrt M at hscale
  have big : (1000000 : ℝ) ≤ M := by exact_mod_cast (show 1000000 ≤ M by omega)
  have sqrt_big : 1000 ≤ Real.sqrt M := (Real.le_sqrt (by norm_num)
    (by positivity)).mpr (by norm_num; omega)
  have log_big : 1 ≤ Real.log M :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  have log_pos : 0 ≤ Real.log M := by linarith
  let Z := Real.sqrt M * Real.log M
  have Zbig : 1000 ≤ Z := by
    simpa [Z] using mul_le_mul sqrt_big log_big (by norm_num) (Real.sqrt_nonneg _)
  let d := ⌊(5/7 : ℝ) * Z⌋₊
  have dlo : (71/100 : ℝ) * Z ≤ d := by
    have h := Nat.lt_floor_add_one ((5/7 : ℝ) * Z)
    change _ < (d : ℝ) + 1 at h
    linarith only [h,Zbig]
  have dp : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith only [dlo,Zbig])
  have dhi : (d : ℝ) ≤ (5/7 : ℝ) * Z :=
    Nat.floor_le (by linarith only [Zbig])
  have fit : 4 * (r*d) ≤ M := by
    have h := mul_le_mul_of_nonneg_left dhi (Nat.cast_nonneg (α := ℝ) r)
    have k := mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg M)
    dsimp [Z] at h
    have fit' : (4 : ℝ) * (r*d : ℝ) ≤ M := by
      nlinarith only [h,k,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) M)]
    exact_mod_cast fit'
  let u (i : ℕ) := M/5+1+i*d
  have step (i : ℕ) : u (i+1) = u i+d := by simp [u,Nat.succ_mul,Nat.add_assoc]
  have mono : StrictMono u :=
    strictMono_nat_of_lt_succ (fun i => by rw [step]; omega)
  have hi : 2*u r ≤ M := by dsimp [u]; omega
  have supply (x w : ℕ) (hx : 10^190 ≤ x) (h : x ≤ M)
      (hw : Real.sqrt x * Real.log M ≤ w) :
      ∃ p : ℕ, Nat.Prime p ∧ x ≤ p ∧ p ≤ x+w := by
    obtain ⟨p,hp,lo,up⟩ := hgap x (by exact_mod_cast hx)
    have pos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have gap := mul_le_mul_of_nonneg_left (Real.log_le_log pos
      (show (x : ℝ) ≤ M by exact_mod_cast h)) (Real.sqrt_nonneg x)
    refine ⟨p,hp,by exact_mod_cast lo.le,?_⟩
    exact_mod_cast (show (p : ℝ) ≤ (x : ℝ) + w by linarith only [up,gap,hw])
  refine unitSteps_ge_of_chain hA (by change 200 ≤ M; omega) u (mono.strictMonoOn _)
    (by change M < 5*u 0; simp [u]; omega) hi ?_ ?_
  · intro i hi'
    have small : 2*u i ≤ M := by have := mono.monotone hi'.le; omega
    have small' : (2 : ℝ)*u i ≤ M := by exact_mod_cast small
    have rt : Real.sqrt (u i) ≤ (71/100 : ℝ) * Real.sqrt M := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      linarith only [small',big]
    rw [step]
    apply supply (u i) d (by dsimp [u]; omega) (by omega)
    apply le_trans (mul_le_mul_of_nonneg_right rt log_pos)
    rwa [mul_assoc]
  · intro i hi'
    have small : 2*u i ≤ M := by have := mono.monotone hi'.le; omega
    rw [step,Nat.mul_add 2 (u i) d]
    apply supply (2*u i) (2*d) (by dsimp [u]; omega) small
    have rt := Real.sqrt_le_sqrt (show ((2*u i : ℕ) : ℝ) ≤ M by exact_mod_cast small)
    apply le_trans (mul_le_mul_of_nonneg_right rt log_pos)
    change Z ≤ ((2*d : ℕ) : ℝ)
    push_cast
    linarith only [dlo,Zbig]

end Erdos287.Scheme7
