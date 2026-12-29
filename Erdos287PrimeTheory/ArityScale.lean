import Erdos287GapTheory.GrowingCap
import Erdos287GapTheory.ConstellationIntervals

namespace Erdos287PrimeTheory
open Erdos287GapTheory Erdos287GapTheory.Constellation Real

/-- The varying-tree prime-pair input. Height d has d+1 affine forms.
The endpoint in the uniform quantifier precedes the choice of tree. -/
def ConstellationSupply (d : ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ → ℕ, (∀ r, 100 ≤ q r) →
    (treeW d q : ℝ) ≤ (log N)^4 → pairAt (D q d) (treeW d q) N

abbrev ConstellationSupply400 := ConstellationSupply 399

private theorem B_exp (C : ℕ) : (B C : ℝ) ≤ exp (3*C) := by
  have hc : (B C : ℝ) ≤ C*(4:ℝ)^C := by exact_mod_cast obstruction_le_exponential C
  have h4 : (4:ℝ) ≤ exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9,exp_pos 1]
  calc
    _ ≤ _ := hc
    _ ≤ exp C * (exp 2)^C := by
      apply mul_le_mul ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans (add_one_le_exp _))
        (pow_le_pow_left₀ (by norm_num) h4 _) (by positivity) (exp_pos _).le
    _ = _ := by rw [←exp_nat_mul,←exp_add]; congr 1; ring

/-- Rounding the pair-supply scale leaves room on both sides of the rational
arity envelope, including the finite arithmetic exclusion threshold. -/
theorem arity_scale {W N₀ : ℕ} {v : ℝ} (wp : 0<W)
    (small : (W:ℝ) ≤ v/100) (big : 1000+2*(N₀:ℝ) ≤ v) :
    let N := ⌊exp v / ((11/10:ℝ)*W)⌋₊
    N₀≤N ∧ largeN W≤N ∧ (W:ℝ)≤(log N)^4 ∧
      (11/10:ℝ)*W*N ≤ exp v ∧ exp v ≤ (111/100:ℝ)*W*N := by
  let N := ⌊exp v / ((11/10:ℝ)*W)⌋₊
  have wp' : (0:ℝ)<W := by exact_mod_cast wp
  have v0 : 1000 ≤ v := by linarith [Nat.cast_nonneg (α:=ℝ) N₀]
  have q4 := add_one_le_exp (v/4)
  have q2 := add_one_le_exp (v/2)
  have hv : exp v = exp (v/2)*exp (v/2) := by rw [←exp_add]; congr 1; ring
  have denom : 0 < (11/10:ℝ)*W := by positivity
  have low : 2*exp (v/2) ≤ exp v / ((11/10:ℝ)*W) := by
    apply (le_div_iff₀ denom).mpr
    rw [hv]
    nlinarith only [mul_le_mul_of_nonneg_left (show 2*((11/10:ℝ)*W)≤exp (v/2) by linarith)
      (exp_pos (v/2)).le]
  have round := Nat.lt_floor_add_one (exp v / ((11/10:ℝ)*W))
  change exp v / ((11/10:ℝ)*W) < (N:ℝ)+1 at round
  have nlow : exp (v/2) ≤ (N:ℝ) := by linarith
  have n0 : 0<(N:ℝ) := (exp_pos _).trans_le nlow
  have lnN := (le_log_iff_exp_le n0).mpr nlow
  have high := (div_lt_iff₀ denom).mp round
  have floorN := (le_div_iff₀ denom).mp (Nat.floor_le (by positivity : 0≤exp v/((11/10:ℝ)*W)))
  change (N:ℝ)*_ ≤ _ at floorN
  have cap : (B (3*W):ℝ) ≤ exp (v/4) := (B_exp _).trans (exp_le_exp.mpr (by push_cast; linarith))
  have lN : (largeN W:ℝ) ≤ (N:ℝ) := by
    have exp2 : exp (v/2) = exp (v/4)*exp (v/4) := by rw [←exp_add]; congr 1; ring
    unfold largeN
    push_cast
    have hlarge : 2*exp (v/4) ≤ exp (v/2) := by
      rw [exp2]; nlinarith only [mul_le_mul_of_nonneg_right (show 2≤exp (v/4) by linarith) (exp_pos (v/4)).le]
    linarith
  refine ⟨by exact_mod_cast (show (N₀:ℝ)≤N by linarith), by exact_mod_cast lN, ?_, by linarith, ?_⟩
  · exact (show (W:ℝ)≤log N by linarith).trans (by
      simpa using pow_le_pow_right₀ (show 1≤log N by linarith) (by decide : 1≤4))
  · nlinarith only [high,mul_le_mul_of_nonneg_right (show (110:ℝ)≤N by linarith) wp'.le]

end Erdos287PrimeTheory
