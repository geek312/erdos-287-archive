import Erdos287GapTheory.Distribution.BombieriVinogradov
import Erdos287GapTheory.Certificates.SparseWitness

namespace Erdos287GapTheory.AffineSieve
open Finset Filter
open scoped Topology

def window (N : ℕ) := Icc N (8*N/5)
def form {ι : Type*} (A : ι → ℕ) (i : ι) (n : ℕ) := A i * n + 1
def hits {ι : Type*} [Fintype ι] (A : ι → ℕ) (n : ℕ) :=
  univ.filter (fun i => (form A i n).Prime)

noncomputable def support {ι : Type*} [Fintype ι] [DecidableEq ι] (T W : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ => Icc 1 T).filter fun r =>
    (∏ i, r i) ≤ T ∧ Nat.Coprime (∏ i, r i) W ∧ Squarefree (∏ i, r i)

/-- Finite Maynard transform of diagonal data y. The conditions on the
r-coordinates are imposed by support, and each d-coordinate divides r. -/
noncomputable def coefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T W : ℕ) (y : (ι → ℕ) → ℝ) (d : ι → ℕ) : ℝ := by
  classical
  exact (∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ)) *
    ∑ r ∈ (support T W).filter (fun r => ∀ i, d i ∣ r i), y r / ∏ i, (r i).totient

noncomputable def weight {ι : Type*} [Fintype ι] (A : ι → ℕ) (D : Finset (ι → ℕ))
    (l : (ι → ℕ) → ℝ) (n : ℕ) : ℝ := by
  classical
  exact (∑ d ∈ D, if ∀ i, d i ∣ form A i n then l d else 0)^2

noncomputable def S₁ (N : ℕ) (w : ℕ → ℝ) := ∑ n ∈ window N, w n
noncomputable def S₂ {ι : Type*} [Fintype ι] (N : ℕ) (A : ι → ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ window N, ((hits A n).card : ℝ) * w n

theorem extract_pair {ι : Type*} [Fintype ι] {A : ι → ℕ} {w : ℕ → ℝ} {N : ℕ}
    (hw : ∀ n ∈ window N, 0 ≤ w n) (hs : S₁ N w < S₂ N A w) :
    ∃ n ∈ window N, 2 ≤ (hits A n).card := by
  by_contra! hn
  apply (not_le_of_gt hs)
  apply sum_le_sum
  intro n hi
  have h : ((hits A n).card : ℝ) ≤ 1 := by exact_mod_cast (by have := hn n hi; omega : (hits A n).card ≤ 1)
  simpa using mul_le_mul_of_nonneg_right h (hw n hi)

theorem paired_indices {ι : Type*} [Fintype ι] {A : ι → ℕ} {n : ℕ}
    (h : 2 ≤ (hits A n).card) :
    ∃ i j : ι, i ≠ j ∧ (form A i n).Prime ∧ (form A j n).Prime := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (hits A n).card)
  exact ⟨i,j,hij,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩

theorem quadratic_expansion {ι : Type*} [Fintype ι] (A : ι → ℕ) (D : Finset (ι → ℕ))
    (l : (ι → ℕ) → ℝ) (n : ℕ) :
    weight A D l n = ∑ d ∈ D, ∑ e ∈ D,
      if (∀ i, d i ∣ form A i n) ∧ (∀ i, e i ∣ form A i n)
      then l d * l e else 0 := by
  classical
  unfold weight
  rw [pow_two, Finset.sum_mul]
  apply sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp_all

theorem exact_margin : (49/200 : ℚ) * Maynard.Short.normJ > Maynard.Short.normI ∧
    (489/2000 : ℚ) * Maynard.Short.normJ > Maynard.Short.normI := by
  obtain ⟨hj,hi⟩ := Maynard.Short.positive_direction
  constructor <;> linarith

theorem distribution_49 : HasPrimeDistributionLevel (49/100 : ℝ) := primeCountingBV _ (by norm_num)

/-- The slack from R=N^(489/2000) absorbs any fixed logarithmic factor. -/
theorem modulus_budget (A : ℝ) : ∀ᶠ x : ℝ in atTop,
    (Real.log x)^A * x^(489/1000 : ℝ) ≤ x^(49/100 : ℝ) := by
  have hl := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0:ℝ)<1/1000)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [hl,eventually_gt_atTop (1:ℝ)] with x h hx
  have hp : 0<x := by linarith
  have hlog := Real.log_pos hx
  have hh : (Real.log x)^A ≤ x^(1/1000 : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog.le _),
      abs_of_nonneg (Real.rpow_nonneg hp.le _)] using h
  calc
    _ ≤ x^(1/1000 : ℝ)*x^(489/1000 : ℝ) := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

/-- The actual ten-term polynomial in slack and the power sum of squares.
The product cutoff is enforced by the finite support in coefficients. -/
noncomputable def diagonal400 (R : ℝ) (r : Fin 400 → ℕ) : ℝ :=
  let t := fun i => Real.log (r i) / Real.log R
  let s := 1 - ∑ i, t i
  let z := ∑ i, (t i)^2
  (Maynard.Short.witness.map fun u => (u.2.2 : ℝ) * s^u.1 * z^u.2.1).sum

/-- The CRT root of a single affine form. -/
theorem affine_root {A m : ℕ} (h : A.Coprime m) :
    ∃! z : ZMod m, (A : ZMod m)*z+1=0 := by
  let u := ZMod.unitOfCoprime A h
  have hu : (u : ZMod m) = A := ZMod.coe_unitOfCoprime _ _
  rw [← hu]
  refine ⟨-((u⁻¹ : (ZMod m)ˣ) : ZMod m), by simp, ?_⟩
  intro z hz
  apply u.isUnit.mul_left_cancel
  simpa using (show (u:ZMod m)*z = -1 by linear_combination hz)

/-- Both divisors of the square expansion give a single lcm modulus. -/
theorem lcm_conditions {ι : Type*} (A d e : ι → ℕ) (n : ℕ) :
    ((∀ i, d i ∣ form A i n) ∧ ∀ i, e i ∣ form A i n) ↔
      ∀ i, Nat.lcm (d i) (e i) ∣ form A i n := by
  exact ⟨fun h i => Nat.lcm_dvd (h.1 i) (h.2 i), fun h =>
    ⟨fun i => (Nat.dvd_lcm_left _ _).trans (h i), fun i => (Nat.dvd_lcm_right _ _).trans (h i)⟩⟩

noncomputable def progressionMass {ι : Type*} [Fintype ι] (N P : ℕ) (A d e : ι → ℕ)
    (g : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ n ∈ window N, if P ∣ n ∧ ∀ i, Nat.lcm (d i) (e i) ∣ form A i n then g n else 0

/-- This finite identity simultaneously expands the two discrete sieve moments:
take g=1 or g equal to the number of primes. -/
theorem moment_expansion {ι : Type*} [Fintype ι] (N P : ℕ) (A : ι → ℕ)
    (D : Finset (ι → ℕ)) (l : (ι → ℕ) → ℝ) (g : ℕ → ℝ) :
    (∑ n ∈ window N, (if P∣n then g n else 0) * weight A D l n) =
    ∑ d ∈ D, ∑ e ∈ D, l d * l e * progressionMass N P A d e g := by
  classical
  simp_rw [quadratic_expansion,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  unfold progressionMass
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro n _
  simp only [lcm_conditions]
  split_ifs <;> simp_all [mul_comm]

theorem prime_coordinate_trivial {m d e : ℕ} (hp : m.Prime) (hd : d < m) (he : e < m)
    (h : Nat.lcm d e ∣ m) : d=1 ∧ e=1 := by
  exact ⟨(hp.eq_one_or_self_of_dvd _ ((Nat.dvd_lcm_left _ _).trans h)).resolve_right hd.ne,
    (hp.eq_one_or_self_of_dvd _ ((Nat.dvd_lcm_right _ _).trans h)).resolve_right he.ne⟩

end Erdos287GapTheory.AffineSieve
