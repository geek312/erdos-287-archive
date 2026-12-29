import verification.Scheme13CriticalDual
import Erdos287.Scheme13ExpThird

/-! A single missing-pair statement interpolates between the unconditional
density result and the endpoint of the one-window argument. -/
namespace Erdos287.Scheme13FamilyLimits
open Filter Finset Real Scheme13ParameterLimit Scheme13FlexibleSupply
open Scheme13FlexibleGeometry Scheme13Near Scheme13Omission Scheme11Isolation
noncomputable section
set_option maxHeartbeats 1100000

variable {B c θ α r : ℝ}

def reach (θ : ℝ) := θ/(2-θ)

def Reach (B : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → c < B →
    ∀ᶠ Y : ℕ in atTop, ∃ z : ℕ, c*Y < z ∧ (z:ℝ) < Y ∧ Missing Y z

theorem baseline : Reach (reach (1/2)) := by
  rw [show reach (1/2) = 1/3 by norm_num [reach]]
  exact fun _ h u => equal_spacing h u

theorem of_family (ht : 0 < θ) (hu : θ ≤ 1) (hp : 0 < α) (ha : α ≤ 1)
    (f : Family θ α) : Reach (reach θ) := by
  intro c hc cb
  have h : 2/θ < 1+1/c := by
    rw [div_lt_iff₀ ht, add_mul, one_mul, div_mul_eq_mul_div]
    have v := (lt_div_iff₀ (by linarith : 0 < 2-θ)).mp cb
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ hc]
    linarith
  obtain ⟨G,d,hd,hg,lo,hi⟩ := counts ht hu h
  have hl : c*((G-d:ℕ):ℝ) < d := by
    rw [Nat.cast_sub (by omega : d ≤ G)]
    rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_lt_iff_lt_add',lt_div_iff₀ hc] at hi
    linarith
  obtain ⟨m,dsp,mp,z⟩ := ((f G (by omega)).and_eventually
    (eventual_supply hd hg lo hu hp ha)).exists
  exact equal_at hc hl mp (z dsp)

theorem first_lower (f : Reach B) (hc : 0 < c) (hu : c < B) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M →
      c*M < (A.min' h.nonempty:ℝ)-1 := by
  filter_upwards [f c hc hu] with M hm A ha h
  obtain ⟨z,lo,hi,miss⟩ := hm
  subst M
  exact lo.trans_le (lower_of_miss ha miss le_rfl (by exact_mod_cast hi))

theorem near (f : Reach B) (bp : 0 < B) (hu : exp 1*B ≤ 1) (hr : 1/(exp 1*B) < r) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, r*X ≤ Y → (Y:ℝ) ≤ 2*X →
      ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  have ep := exp_pos 1
  have rp := lt_trans (by positivity : 0 < 1/(exp 1*B)) hr
  have r1 : 1 < r := lt_of_le_of_lt ((le_div_iff₀ (by positivity)).mpr (by linarith)) hr
  obtain ⟨c,hc,cu⟩ := exists_between (show 1/(exp 1*r)<B by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity)).mp hr])
  have cp : 0 < c := lt_trans (by positivity) hc
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (f c cp cu)
  filter_upwards [eventually_ge_atTop Z] with X hx Y hxy hy ex
  have le : X ≤ Y := Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) X) r1.le).trans hxy)
  obtain ⟨z,lo,hi,miss⟩ := hZ Y (hx.trans le)
  rcases lt_or_ge z X with h | h
  · refine rule_out miss le (le_trans ?_ lo.le) (by exact_mod_cast h) ex.1
    have ce := (div_lt_iff₀ (mul_pos ep rp)).mp hc
    rw [div_le_iff₀ ep]
    calc
      (X:ℝ) ≤ (c*(exp 1*r))*X := le_mul_of_one_le_left (by positivity) ce.le
      _ = c*(r*X)*exp 1 := by ring
      _ ≤ _ := by gcongr
  · refine rule_out miss le_rfl ?_ hi ex.2
    rw [div_le_iff₀ ep]
    exact hy.trans (by rw [mul_comm (z:ℝ)]; gcongr; linarith [exp_one_gt_d9])

theorem full_family (f : Reach B) (bp : 0 < B) (hu : exp 1*B ≤ 1) (hr : 1/(exp 1*B) < r)
    (R : ℝ) : isolation r R := by
  obtain ⟨Z,h⟩ := eventually_atTop.mp ((near f bp hu hr).and (Scheme13Far.far R))
  refine ⟨Z,fun X hx Y lo hi => ?_⟩
  rcases le_total (Y:ℝ) (2*X) with hsmall|hlarge
  · exact (h X hx).1 Y lo hsmall
  · exact (h X hx).2 Y hlarge hi

end
end Erdos287.Scheme13FamilyLimits
