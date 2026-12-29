import Erdos287.Scheme18HBTuples
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

abbrev Tuple := Fin 8 → ℕ

def muX (X : ℕ) := Scheme8.truncatedMu ((X:ℝ)^((1:ℝ)/4))

def profile (X ℓ : ℕ) (i : Fin 8) : ArithmeticFunction ℝ :=
  if i.val < 4 then (if i.val < ℓ then muX X else 1)
  else if i.val = 4 then ArithmeticFunction.log
  else if i.val < 4 + ℓ then ArithmeticFunction.zeta else 1

def term (X ℓ : ℕ) (v : Tuple) : ℝ := ∏ i, profile X ℓ i (v i)

def weight (X : ℕ) (v : Tuple) : ℝ :=
  4 * term X 1 v - 6 * term X 2 v + 4 * term X 3 v - term X 4 v

theorem hb_tuple_sum (X n : ℕ) :
    hb X n = ∑ v ∈ factorizations 8 n, weight X v := by
  let T (ℓ : ℕ) := ∏ i, profile X ℓ i
  let H := (T 1 + T 1 + T 1 + T 1) + -(T 2 + T 2 + T 2 + T 2 + T 2 + T 2) +
    (T 3 + T 3 + T 3 + T 3) + -(T 4)
  have h : hb X n = H n := by
    unfold H T hb
    dsimp only
    congr 1
    simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, prod_empty, mul_one]
    norm_num [profile,muX,Fin.val_succ]; ring
  rw [h]
  unfold H T
  simp only [ArithmeticFunction.add_apply,ArithmeticFunction.neg_apply,tuple_sum,
    weight,term,sum_sub_distrib,sum_add_distrib,←mul_sum]
  ring

theorem truncated_support {X : ℕ} {v : Tuple} (xp : 1 ≤ X) (on : weight X v ≠ 0)
    {i : Fin 8} (hi : i.val < 4) : (v i:ℝ) ≤ (X:ℝ)^((1:ℝ)/4) := by
  by_contra! h
  have big : 1 < (v i : ℝ) := by
    exact lt_of_le_of_lt (Real.one_le_rpow (by exact_mod_cast xp)
      (by norm_num)) h
  have ne : v i ≠ 1 := by exact_mod_cast big.ne'
  have bad (ℓ : ℕ) : term X ℓ v = 0 := by
    apply prod_eq_zero (mem_univ i)
    simp only [profile,if_pos hi,muX]
    split
    · exact if_neg h.not_ge
    · simp [ne]
  exact on (by simp [weight,bad])

end
end Erdos287.Scheme18Witness

