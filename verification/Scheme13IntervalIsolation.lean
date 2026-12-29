import verification.Scheme13VariableLevel
import Erdos287.Scheme11EntropyLock

/-! Joint isolation on the whole continuous interval of normalized
parameters. An omitted pair for the larger maximum is also absent
from every representation up to the smaller maximum. -/
namespace Erdos287.Scheme13IntervalIsolation
open Filter Real Finset Scheme13FamilyLimits Scheme13Near
noncomputable section
set_option maxHeartbeats 1500000
variable {B r R : ℝ} {M N : ℕ} {x y : ℝ}

def Interval (M : ℕ) (x : ℝ) : Prop :=
  ∃ A : Finset ℕ, ∃ h : IsExceptionalSet A, A.max' h.nonempty = M ∧
    exp 1 * ((A.min' h.nonempty:ℝ)-1) ≤ x ∧ x ≤ M

theorem Interval.exceptional (h : Interval M x) : ExceptionalMax M := by
  obtain ⟨A,a,b,_⟩ := h
  exact ⟨A,a,b⟩

theorem Interval.high (h : Interval M x) : x ≤ M := by
  obtain ⟨_,_,_,_,u⟩ := h
  exact u

theorem Interval.at_miss (h : Interval M x) {z : ℕ} (miss : Scheme13Omission.Missing N z)
    (hm : M ≤ N) (hz : z < M) : exp 1 * z ≤ x := by
  obtain ⟨A,a,rfl,t,_⟩ := h
  exact (mul_le_mul_of_nonneg_left (lower_of_miss a miss hm hz) (exp_pos 1).le).trans t

def Isolated (r R : ℝ) :=
  ∃ Z : ℕ, ∀ M ≥ Z, ∀ N ≥ Z, ∀ x y : ℝ, Interval M x → Interval N y →
    r*x ≤ y → y ≤ R*x → False

theorem joint (f : Reach B) (hp : 0 < B) (hr : 1/(exp 1*B) < r) (hR : r < R) :
    Isolated r R := by
  have rp := lt_trans (show 0 < 1/(exp 1*B) by positivity) hr
  have Rp := rp.trans hR
  have ep := exp_pos 1
  have t : 1/(r*exp 1) < B := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity)).mp hr]
  obtain ⟨c,l,u⟩ := exists_between t
  have cp : 0 < c := lt_trans (by positivity) l
  have cr : 1 < r * (exp 1*c) := by linarith only [(div_lt_iff₀ (by positivity)).mp l]
  obtain ⟨Z,h⟩ := eventually_atTop.mp ((f c cp u).and (Scheme13Far.far (r*R)))
  have small {W : ℕ} (hw : Z ≤ W) {w : ℝ} (a : Interval W w) : (W:ℝ) < r*w := by
    obtain ⟨z,q,zu,miss⟩ := (h W hw).1
    have t := a.at_miss miss le_rfl (by exact_mod_cast zu)
    calc
      (W:ℝ) ≤ r*(exp 1*c)*W := le_mul_of_one_le_left (by positivity) cr.le
      _ = r*(exp 1*(c*W)) := by ring
      _ < r*(exp 1*z) := by gcongr
      _ ≤ r*w := by gcongr
  refine ⟨Z,fun M hm N hn x y a b lo hi => ?_⟩
  have mn : M ≤ N := by exact_mod_cast ((small hm a).le.trans (lo.trans b.high))
  rcases le_or_gt (2*(M:ℝ)) N with far|near
  · apply (h M hm).2 N far _ ⟨a.exceptional,b.exceptional⟩
    calc
      (N:ℝ) ≤ r*y := (small hn b).le
      _ ≤ r*(R*x) := by gcongr
      _ ≤ r*(R*M) := by gcongr; exact a.high
      _ = _ := by ring
  obtain ⟨z,hz,hz',miss⟩ := (h N hn).1
  rcases lt_or_ge z M with z₁|z₁
  · have p := a.at_miss miss mn z₁
    have q : (N:ℝ) < r*x := by
      calc
        (N:ℝ) ≤ r*(exp 1*c)*N := le_mul_of_one_le_left (by positivity) cr.le
        _ = r*(exp 1*(c*N)) := by ring
        _ < r*(exp 1*z) := by gcongr
        _ ≤ r*x := by gcongr
    exact q.not_ge (lo.trans b.high)
  · apply rule_out miss le_rfl _ hz' b.exceptional
    rw [div_le_iff₀ ep]
    have v : (M:ℝ) ≤ z := by exact_mod_cast z₁
    nlinarith [exp_one_gt_d9,Nat.cast_nonneg (α:=ℝ) z]

theorem unconditional {r R : ℝ} (hr : 3/exp 1 < r) (hR : r < R) : Isolated r R := by
  have s : Reach (1/3) := fun _ h u => equal_spacing h u
  refine joint s (by norm_num) ?_ hR
  rwa [show 1/(exp 1*(1/3)) = 3/exp 1 by field_simp]

end
end Erdos287.Scheme13IntervalIsolation
