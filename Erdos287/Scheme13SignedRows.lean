import Erdos287.Scheme13Thinning
import Erdos287.Scheme12Centered

/-! Expand an arbitrary Selberg square. For a pair, erase the two marks
while both hits are still prime indicators, then use the upper sieve. -/
namespace Erdos287.Scheme13SignedRows
open Finset Erdos287GapTheory.AffineSieve LocalModel Scheme10Far Scheme11Grouped
open Scheme12WellFactorableCollapse (retain)
open Scheme12AuxRows Scheme13Thinning Scheme13Packets
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ}
  {P T L U : ℕ} {d e : ι → ℕ} {i j : ι}

def rows (s : Finset (ι → ℕ)) (l : (ι → ℕ) → ℝ) (R : RosserCut) (K : ℕ)
    (f : (ι → ℕ) → (ι → ℕ) → ℕ → ℝ) : ℝ :=
  ∑ d ∈ s, ∑ e ∈ s, ∑ t ∈ Icc 1 ⌊R.D⌋₊, l d * l e * aggregate R K t * f d e t

def pairRows (l : (ι → ℕ) → ℝ) (i j : ι) (P T : ℕ) (R : RosserCut) (K : ℕ) :=
  rows (marked T P i j) l R K

def contractedPairRows (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T L U : ℕ) (R : RosserCut) (K : ℕ) :=
  pairRows l i j P T R K (fun d e t => row A d e i j P t L U prime)

set_option maxHeartbeats 1200000 in
omit [DecidableEq ι] in
theorem arithmetic (A : ι → ℕ) (s : Finset (ι → ℕ)) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P L U : ℕ) (R : RosserCut) (K : ℕ) :
    (∑ n ∈ Icc L U, presieve P n * weight A s l n * prime (form A i n) *
      Scheme12ContractedRosser.contracted R (retain K) (form A j n)) =
    rows s l R K (fun d e t => row A d e i j P t L U prime) := by
  have cut (n : ℕ) := finite_eval R (retain K) (show form A j n ≠ 0 from Nat.succ_ne_zero _)
  simp_rw [quadratic_expansion,Finset.mul_sum,Finset.sum_mul,cut,Finset.mul_sum]
  unfold rows
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [recover]
  dsimp only [row]
  rw [sum_filter,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [lcm_conditions,cell,lcms,presieve]
  split_ifs <;> simp_all
  ring

theorem marked_arithmetic (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T L U : ℕ) (R : RosserCut) (K : ℕ) :
    (∑ n ∈ Icc L U, presieve P n * weight A (marked T P i j) l n * prime (form A i n) *
      Scheme12ContractedRosser.contracted R (retain K) (form A j n)) =
    contractedPairRows A l i j P T L U R K :=
  arithmetic A _ l i j P L U R K

theorem majorize (s : System A P) (l : (ι → ℕ) → ℝ) (i j : ι)
    (R : RosserCut) (K : ℕ) (hT : T ≤ L) (hR : R.z ≤ L+1) (U : ℕ) :
    (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n *
      prime (form A i n) * prime (form A j n)) ≤ contractedPairRows A l i j P T L U R K := by
  rw [← marked_arithmetic]
  refine sum_le_sum fun n hn => ?_
  have hl := (mem_Icc.mp hn).1
  have hz : R.z ≤ form A j n := hR.trans
    (Nat.succ_le_succ (hl.trans (Nat.le_mul_of_pos_left n (s.slope j))))
  have hr : prime (form A j n) ≤
      Scheme12ContractedRosser.contracted R (retain K) (form A j n) := by
    simpa only [Scheme12ContractedRosser.contracted,Scheme12ContractedRosser.coeff_retain,
      prime] using Scheme12ContractedRosser.retained_majorizes_prime R K hz
  have eq : weight A (support T P) l n * prime (form A i n) * prime (form A j n) =
      weight A (marked T P i j) l n * prime (form A i n) * prime (form A j n) := by
    by_cases a : (form A i n).Prime
    · by_cases b : (form A j n).Prime
      · rw [erase_pair s l (hT.trans hl) a b]
      · simp [prime,b]
    · simp [prime,a]
  have nn : 0 ≤ presieve P n * weight A (marked T P i j) l n := by
    unfold presieve weight
    split <;> positivity
  have pr : 0 ≤ prime (form A i n) := by unfold prime; split <;> norm_num
  rw [mul_assoc,mul_assoc,← mul_assoc (weight _ _ _ _),eq, mul_assoc (weight _ _ _ _),
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (mul_nonneg nn pr)

def formSum (l : (ι → ℕ) → ℝ) (i j : ι) (P T : ℕ) (R : RosserCut) (K : ℕ) :=
  pairRows l i j P T R K (fun d e t => density d e P t)

theorem principal_factor (l : (ι → ℕ) → ℝ) (i j : ι) (P T : ℕ) (R : RosserCut)
    (K a L U : ℕ) :
    pairRows l i j P T R K (principal a P L U) = mainFactor a P L U * formSum l i j P T R K := by
  unfold formSum pairRows rows
  simp_rw [Finset.mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun t _ => ?_
  unfold principal density mainFactor
  split_ifs <;> simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv] <;> ring

end
end Erdos287.Scheme13SignedRows
