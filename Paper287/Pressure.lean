import Paper287.Chains
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite pressure and Gibbs cumulants

The finite identities of Proposition 4.2 hold for any set of free sites S,
including S empty. In the application S = (L,M] ∖ F. The strict positivity
needed in Section 5 holds if S contains at least one positive site.
-/

noncomputable section

namespace Paper287.Pressure

open Finset Real Paper287.Chains

def mass (D : Finset ℕ) : ℝ := ∑ n ∈ D, 1 / (n : ℝ)

def weight (M : ℕ) (b : ℝ) (D : Finset ℕ) : ℝ := exp (-b * M * mass D)

/-- Unnormalized weighted sum of an observable on the deletion sets. -/
def moment (S : Finset ℕ) (M : ℕ) (f : Finset ℕ → ℝ) (b : ℝ) : ℝ :=
  ∑ D ∈ deletions S, weight M b D * f D

def partition (S : Finset ℕ) (M : ℕ) (b : ℝ) : ℝ := moment S M (fun _ => 1) b

def pressure (S : Finset ℕ) (M : ℕ) (b : ℝ) : ℝ := log (partition S M b) / M

def mean (S : Finset ℕ) (M : ℕ) (b : ℝ) : ℝ := moment S M mass b / partition S M b

def variance (S : Finset ℕ) (M : ℕ) (b : ℝ) : ℝ :=
  moment S M (fun D => (mass D - mean S M b) ^ 2) b / partition S M b

variable (S : Finset ℕ) (M : ℕ) (b : ℝ)

theorem partition_eq_sum :
    partition S M b = ∑ D ∈ deletions S, exp (-b * M * mass D) := by
  simp [partition, moment, weight]

/-- Specialization to the partition function evaluated by the transfer matrices. -/
theorem partition_eq_Z :
    partition S M b = Z (fun n => exp (-b * M / n)) S := by
  rw [partition_eq_sum]
  unfold Z
  refine sum_congr rfl fun D _ => ?_
  rw [← Real.exp_sum]
  simp [mass, mul_sum, div_eq_mul_inv]

theorem partition_pos : 0 < partition S M b := by
  rw [partition_eq_sum]
  exact sum_pos (fun _ _ => exp_pos _) ⟨∅, by simp [mem_deletions]⟩

private theorem moment_deriv (f : Finset ℕ → ℝ) :
    HasDerivAt (moment S M f) (-(M : ℝ) * moment S M (fun D => mass D * f D) b) b := by
  unfold moment
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro D _
  unfold weight
  convert ((((hasDerivAt_id' b).neg.mul_const (M : ℝ)).mul_const (mass D)).exp.mul_const (f D))
    using 1 <;> try rfl
  simp only [Pi.neg_apply]
  ring

private theorem partition_deriv :
    HasDerivAt (partition S M) (-(M : ℝ) * moment S M mass b) b := by
  unfold partition
  simpa only [mul_one] using moment_deriv S M b (fun _ => 1)

theorem pressure_deriv (hM : 0 < M) :
    HasDerivAt (pressure S M) (-mean S M b) b := by
  have hm : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hz := (partition_pos S M b).ne'
  unfold pressure mean
  convert ((partition_deriv S M b).log hz).div_const (M : ℝ) using 1 <;> try rfl
  field_simp

theorem variance_eq :
    variance S M b = moment S M (fun D => mass D ^ 2) b / partition S M b - mean S M b ^ 2 := by
  have expand (c : ℝ) :
      moment S M (fun D => (mass D - c) ^ 2) b =
        moment S M (fun D => mass D ^ 2) b - (2*c) * moment S M mass b +
          c ^ 2 * partition S M b := by
    unfold partition moment
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun D _ => by ring
  rw [variance, expand, mean]
  have hz := (partition_pos S M b).ne'
  field_simp
  ring

theorem mean_deriv : HasDerivAt (mean S M) (-(M : ℝ) * variance S M b) b := by
  have hz := (partition_pos S M b).ne'
  rw [variance_eq, mean]
  have h := (moment_deriv S M b mass).div (partition_deriv S M b) hz
  simp only [← sq] at h
  convert h using 1 <;> try rfl
  field_simp
  ring

/-- Proposition 4.2. Both finite identities for the actual derivatives. -/
theorem finite_cumulants (hM : 0 < M) :
    -deriv (pressure S M) b = mean S M b ∧
    deriv (deriv (pressure S M)) b = M * variance S M b := by
  have eq : deriv (pressure S M) = fun t => -mean S M t :=
    funext fun t => (pressure_deriv S M t hM).deriv
  rw [eq, neg_neg]
  exact ⟨rfl, by simpa using (mean_deriv S M b).neg.deriv⟩

theorem variance_pos (hs : ∃ n ∈ S, 0 < n) : 0 < variance S M b := by
  obtain ⟨n,hn,hp⟩ := hs
  refine div_pos (sum_pos' (fun D _ => mul_nonneg (exp_pos _).le (sq_nonneg _)) ?_)
    (partition_pos S M b)
  have witness : ∃ D ∈ deletions S, mass D ≠ mean S M b := by
    by_cases h : mean S M b = 0
    · refine ⟨{n},by simp [mem_deletions,hn],?_⟩
      simp [mass,h,hp.ne']
    exact ⟨∅, by simp [mem_deletions], by simpa [mass] using Ne.symm h⟩
  obtain ⟨D,hd,hm⟩ := witness
  exact ⟨D,hd,mul_pos (exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hm))⟩

theorem pressure_second_pos (hM : 0 < M) (hs : ∃ n ∈ S, 0 < n) :
    0 < deriv (deriv (pressure S M)) b := by
  rw [(finite_cumulants S M b hM).2]
  exact mul_pos (Nat.cast_pos.mpr hM) (variance_pos S M b hs)

/-- Each successive chain starts just after a frozen site, except possibly at L+1. -/
theorem chain_count (L : ℕ) (F : Finset ℕ) :
    (starts (Ioc L M \ F)).card ≤ F.card + 1 := by
  apply le_trans _ (card_insert_le L F)
  apply card_le_card_of_injOn (fun n => n - 1)
  · intro n hn
    obtain ⟨h,forbid⟩ := mem_filter.mp hn
    have bounds := mem_Ioc.mp (mem_sdiff.mp h).1
    apply mem_insert.mpr
    by_cases he : n - 1 = L
    · exact Or.inl he
    right
    by_contra hf
    exact forbid (n-1) (mem_sdiff.mpr ⟨mem_Ioc.mpr (by omega),hf⟩) (by omega)
  · intro n hn k hk
    have hn₀ := mem_Ioc.mp (mem_sdiff.mp (mem_filter.mp hn).1).1
    have hk₀ := mem_Ioc.mp (mem_sdiff.mp (mem_filter.mp hk).1).1
    dsimp
    omega

theorem mean_strictAnti (hM : 0 < M) (hs : ∃ n ∈ S, 0 < n) : StrictAnti (mean S M) := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [(mean_deriv S M t).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr hM))
    (variance_pos S M t hs)

/-- A two-sided estimate on the finite tilt, comparing against any configuration.
For b > 0 use E empty, and for b < 0 use any E above the target mass. -/
theorem tilt_estimate {E : Finset ℕ} (he : E ∈ deletions S) :
    b * M * (mean S M b - mass E) ≤ (deletions S).card := by
  have hz := partition_pos S M b
  have hez : weight M b E ≤ partition S M b := by
    rw [partition_eq_sum]
    exact single_le_sum (f := fun D => exp (-b * M * mass D))
      (fun D _ => (exp_pos _).le) he
  have bound (D : Finset ℕ) :
      b * M * (mass D - mass E) * weight M b D ≤ partition S M b := by
    refine le_trans ?_ hez
    have h : b * M * (mass D - mass E) ≤ exp (b * M * (mass D - mass E)) :=
      le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
    refine le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le) ?_
    unfold weight
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  apply (mul_le_mul_iff_left₀ hz).mp
  calc
    _ = b * M * (moment S M mass b - mass E * partition S M b) := by
      unfold mean
      field_simp
    _ = ∑ D ∈ deletions S, b * M * (mass D - mass E) * weight M b D := by
      unfold partition moment
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun D _ => by ring
    _ ≤ ∑ _D ∈ deletions S, partition S M b := sum_le_sum (fun D _ => bound D)
    _ = _ := by simp

/-- Existence and uniqueness for every target strictly between the empty
mass and the mass of a feasible deletion set, without an asymptotic input. -/
theorem finite_tilt (hM : 0 < M) (hs : ∃ n ∈ S, 0 < n) {t : ℝ} (ht : 0 < t)
    {E : Finset ℕ} (he : E ∈ deletions S) (hte : t < mass E) :
    ∃! b : ℝ, mean S M b = t := by
  let N : ℝ := (deletions S).card
  let u : ℝ := (N + 1) / (M * t)
  let v : ℝ := (N + 1) / (M * (mass E - t))
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hgap := sub_pos.mpr hte
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have low : mean S M u ≤ t := by
    have est := tilt_estimate S M u (E := ∅) (by simp [mem_deletions])
    rw [show mass ∅ = 0 by simp [mass], sub_zero] at est
    have eq : u * M * t = N + 1 := by unfold u; field_simp
    apply (mul_le_mul_iff_right₀ (mul_pos hu hm)).mp
    exact le_trans est (eq.symm ▸ (le_add_of_nonneg_right zero_le_one : N ≤ N + 1))
  have high : t ≤ mean S M (-v) := by
    have est := tilt_estimate S M (-v) he
    have eq : (-v) * M * (t - mass E) = N + 1 := by
      rw [neg_mul, neg_mul, ← mul_neg, neg_sub]
      unfold v
      field_simp
    apply (mul_le_mul_iff_right₀ (mul_pos hv hm)).mp
    change -v * M * (mean S M (-v) - mass E) ≤ N at est
    linarith only [est,eq]
  have cont : Continuous (mean S M) :=
    continuous_iff_continuousAt.mpr fun z => (mean_deriv S M z).continuousAt
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc' (show -v ≤ u by linarith)
    cont.continuousOn (show t ∈ Set.Icc (mean S M u) (mean S M (-v)) from ⟨low,high⟩)
  exact ⟨x,hx,fun y hy => (mean_strictAnti S M hM hs).injective (hy.trans hx.symm)⟩

end Paper287.Pressure

end
