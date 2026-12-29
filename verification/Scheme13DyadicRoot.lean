import verification.Scheme13RootReindex
import Erdos287.Scheme13Window

/-! The estimate is needed only in dyadic blocks of the auxiliary
modulus. Any fixed power saving in the exponential beats every fixed
power of log, including the factorization cost. -/
namespace Erdos287.Scheme13DyadicRoot
open Finset Filter Topology Real Scheme13VectorWeight Scheme13LabelResidue
open Scheme11Grouped Scheme13RootSum Scheme13GroupLabels Scheme13Mertens Scheme13Decompose
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*} {A : ι → ℕ} {P X a t : ℕ} {i j : ι} {β α D : ℝ}
  {f : ℕ → ℝ} {V : Finset (ℕ × ℕ)} {g : (ℕ × ℕ) → ℝ}

open Scheme13RootReindex Scheme13Window Scheme13Slack

def loss (X : ℕ) := (X:ℝ) * exp (-((log X)^(1/100:ℝ))/4)

def Dyadic (A : ι → ℕ) (i j : ι) (P : ℕ) (β α : ℝ) (X : ℕ) :=
  ∀ (Q : ℕ), 1 ≤ Q → (Q:ℝ) ≤ level α X →
  ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
    GoodRoots A i j P X α V g →
    (∀ w ∈ V, Q ≤ w.1 ∧ w.1 < 2*Q) →
    MainWeight (level β X) f →
    |block A i j P X V g (level β X) f| ≤ loss X

def Estimate (A : ι → ℕ) (i j : ι) (P : ℕ) (β α : ℝ) :=
  ∀ᶠ X in atTop, Dyadic A i j P β α X

theorem dyadic_sum (h : Dyadic A i j P β α X)
    (hv : GoodRoots A i j P X α V g) (hf : MainWeight (level β X) f) :
    |block A i j P X V g (level β X) f| ≤ Scheme13Decompose.digits (level α X) * loss X := by
  let d := fun w : ℕ × ℕ => Nat.log 2 w.1
  let S := range (Scheme13Decompose.digits (level α X))
  have sub (w : ℕ × ℕ) (hw : w ∈ V) : d w ∈ S :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      ((Nat.le_floor (hv w hw).2.1).trans (Nat.le_succ _))))
  unfold block
  rw [← sum_fiberwise_of_maps_to sub]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have card : S.card = Scheme13Decompose.digits (level α X) := card_range _
  rw [← card,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun m _ => ?_
  let U := V.filter (fun w => d w = m)
  have good : GoodRoots A i j P X α U g := fun w hw => hv w (mem_filter.mp hw).1
  have band (w) (hw : w ∈ U) : 2^m ≤ w.1 ∧ w.1 < 2*2^m := by
    have z := (good w hw).1.1.ne_zero
    rw [← (mem_filter.mp hw).2]
    exact ⟨Nat.pow_log_le_self _ z,by
      simpa only [d,Nat.succ_eq_add_one,pow_succ'] using Nat.lt_pow_succ_log_self
        (by decide : (1:ℕ) < 2) w.1⟩
  by_cases ne : U.Nonempty
  · obtain ⟨v,hv'⟩ := ne
    exact h (2^m) (one_le_pow₀ (by decide))
      (le_trans (by exact_mod_cast (band v hv').1) (good v hv').2.1) U g f good band hf
  · have e : V.filter (fun w => d w = m) = ∅ := not_nonempty_iff_eq_empty.mp ne
    rw [e,sum_empty,abs_zero]
    unfold loss
    positivity

theorem exponential (a : ℕ) :
    ∀ᶠ y : ℝ in atTop, y^a * exp (-(y^(1/100:ℝ))/4) ≤ 1 := by
  have v := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/100)
  have h := v.def (by positivity : (0:ℝ) < (4*((a:ℝ)+1))⁻¹)
  filter_upwards [h,eventually_ge_atTop 1] with y hy hp
  have p : 0 < y := by linarith
  have hl := log_nonneg hp
  simp only [Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg (rpow_nonneg p.le _)] at hy
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)] at hy
  have b : log (y^a) + -(y^(1/100:ℝ))/4 ≤ 0 := by
    rw [log_pow]
    nlinarith
  rw [← Real.exp_log (pow_pos p a),← exp_add]
  exact Real.exp_le_one_iff.mpr b

theorem pay {x : ℝ} (h : 5 ≤ x) (m : ℕ) (v : ℝ) (e : x^(m+2)*v ≤ 1)
    (hv : 0 ≤ v) (n t : ℝ) (ht : 0 ≤ t) (hn : 2*n ≤ 10*x) :
    n*(t*v) ≤ t/x^m := by
  have hx : 0 < x := by linarith
  have le : n ≤ x^2 := by nlinarith
  rw [le_div_iff₀ (by positivity : 0 < x^m)]
  calc
    _ ≤ x^2*(t*v)*x^m := by gcongr
    _ = t*(x^(m+2)*v) := by rw [pow_add]; ring
    _ ≤ t := mul_le_of_le_one_right ht e

theorem to_bound (hα : α ≤ 1) (h : Estimate A i j P β α) (a : ℕ) :
    ∀ᶠ X in atTop, Bound A i j P β α a X := by
  filter_upwards [logTop.eventually (exponential (a+2)),logTop.eventually_ge_atTop 5,
    castTop.eventually_ge_atTop 2,h] with X e h5 hx hz
  have hu : level α X ≤ X := by
    simpa only [level,rpow_one] using rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ X by linarith) hα
  have b := digits_bound hx (by linarith) (by unfold level; positivity) hu
  intro V g f hv hf
  exact (dyadic_sum hz hv hf).trans (pay h5 a _ e (exp_pos _).le _ _ (by positivity) b)

theorem to_estimate [Fintype ι] [DecidableEq ι] (s : System A P)
    (hα : α ≤ 1) (h : Estimate A i j P β α) (a : ℕ) :
    RootEstimate A i j P β α a :=
  (to_bound hα h a).mono fun _ b => reindex s b


end
end Erdos287.Scheme13DyadicRoot
