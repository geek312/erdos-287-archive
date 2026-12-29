import verification.Scheme13EndpointAssumption

/-! A fixed logarithmic saving suffices after charging the dyadic decomposition.
All implied constants are fixed before quantifying over blocks and weights. -/
namespace Erdos287.Scheme14
open Finset Filter Topology Real Scheme13VectorWeight Scheme13LabelResidue
open Scheme11Grouped Scheme13RootSum Scheme13GroupLabels Scheme13Mertens Scheme13Decompose
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*} {A : ι → ℕ} {P X a t : ℕ} {i j : ι} {β α D : ℝ}
  {f : ℕ → ℝ} {V : Finset (ℕ × ℕ)} {g : (ℕ × ℕ) → ℝ}

open Scheme13RootReindex Scheme13Window Scheme13Slack
open Scheme12AuxModel (Sites)
open Scheme13EndpointAssumption Scheme13FactorApplication
open Scheme13System Scheme13ContractedBridge Scheme13RootLimit

/-- On one dyadic block the implied constant is independent of both weight arrays. -/
def DyadicLog (A : ι → ℕ) (i j : ι) (P : ℕ) (β α : ℝ) (a : ℕ) (C : ℝ) (X : ℕ) :=
  ∀ (Q : ℕ), 1 ≤ Q → (Q:ℝ) ≤ level α X →
  ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
    GoodRoots A i j P X α V g →
    (∀ w ∈ V, Q ≤ w.1 ∧ w.1 < 2*Q) →
    MainWeight (level β X) f →
    |block A i j P X V g (level β X) f| ≤ C * X / (log X)^a

def LogEstimate (A : ι → ℕ) (i j : ι) (P : ℕ) (β α : ℝ) (a : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X in atTop, DyadicLog A i j P β α a C X

def DistributionLogAt (K : ℕ) (β α : ℝ) (a : ℕ) : Prop :=
  ∀ (k : ℕ), K = k + 2 → ∀ (B : Sites (Fin k) → ℕ) (P : ℕ),
    System B P → 2 ≤ B none * P → (∀ x, B x ≤ B none * P) →
    LogEstimate B none (some none) P β α a

/-- Every fixed saving is available, with its own threshold and implicit constant. -/
def DistributionLog (K : ℕ) (β α : ℝ) : Prop := ∀ a, DistributionLogAt K β α a

theorem distribution_log_of_distribution {K : ℕ} (h : Distribution K β α) :
    DistributionLog K β α := by
  intro a k hk B P s hl hu
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [h k hk B P s hl hu,logTop.eventually (Scheme13DyadicRoot.exponential a),
    logTop.eventually_ge_atTop 1] with X hex hp hx Q hq l V g f hv m hf
  refine (hex Q hq l V g f hv m hf).trans ?_
  have hn := zero_lt_one.trans_le hx
  unfold Scheme13DyadicRoot.loss
  rw [one_mul,le_div_iff₀ (pow_pos hn a),mul_assoc,mul_comm _ ((log X)^a)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg X) hp

theorem dyadic_log_sum {C : ℝ} (hc : 0 < C) (hx : 0 < log X)
    (h : DyadicLog A i j P β α a C X)
    (hv : GoodRoots A i j P X α V g) (hf : MainWeight (level β X) f) :
    |block A i j P X V g (level β X) f| ≤ Scheme13Decompose.digits (level α X) * (C * X / (log X)^a) := by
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
    positivity

theorem log_to_bound (hα : α ≤ 1) (h : LogEstimate A i j P β α (a+2)) :
    ∀ᶠ X in atTop, Bound A i j P β α a X := by
  obtain ⟨C,hc,h⟩ := h
  filter_upwards [logTop.eventually_ge_atTop 5,logTop.eventually_ge_atTop (5*C),
    castTop.eventually_ge_atTop 2,h] with X h5 hC hx hz
  have l : 0 < log X := by linarith
  have hu : level α X ≤ X := by
    simpa only [level,rpow_one] using rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ X by linarith) hα
  have b := digits_bound hx (by linarith) (by unfold level; positivity) hu
  have n : (Scheme13Decompose.digits (level α X):ℝ) * C ≤ (log X)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right b hc.le,mul_le_mul_of_nonneg_left hC l.le]
  intro V g f hv hf
  refine (dyadic_log_sum hc l hz hv hf).trans ?_
  rw [← mul_div_assoc,← mul_assoc,pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n
    (Nat.cast_nonneg X)) (pow_nonneg l.le a)).trans_eq (by ring)

open Erdos287GapTheory.AffineSieve

theorem log_to_estimate [Fintype ι] [DecidableEq ι] (s : System A P)
    (hα : α ≤ 1) (h : LogEstimate A i j P β α (a+2)) :
    RootEstimate A i j P β α a :=
  (log_to_bound hα h).mono fun _ b => reindex s b

variable {G m : ℕ} {U : Fin G × Fin m → ℕ}

theorem layout_log_at (size : 2 ≤ G*m) (pos : ∀ x, 0 < U x) (inj : Function.Injective U)
    (ha : α ≤ 1) (J : ℕ) (h : DistributionLogAt (G*m) β α (Saving (G*m) J + 2)) :
    OnLayout U β α J := by
  intro k hk g i j ne D
  let u := indexing hk
  let e := markedOrder u g ne
  let B := (U ∘ u) ∘ e
  let P := preMod (modulusSeed U) (D+1)
  have sys : System B P := system_comp (system_comp (system pos inj (D+1)) u) e
  have z := system_range size pos (e.trans u) D
  apply log_to_estimate sys ha
  rw [← hk]
  exact h k hk B P sys z.1 z.2

theorem layout_log (size : 2 ≤ G*m) (pos : ∀ x, 0 < U x) (inj : Function.Injective U)
    (ha : α ≤ 1) (h : DistributionLog (G*m) β α) (J : ℕ) :
    OnLayout U β α J :=
  layout_log_at size pos inj ha J (h _)

end
end Erdos287.Scheme14
