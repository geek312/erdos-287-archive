import Erdos287.EbadiDivFactor
import Erdos287.EbadiDivTriple
import Erdos287.EbadiDivPrime

/-! Small examples explaining the scope of the finite lemmas. -/
namespace Erdos287.EbadiDiv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1300000


open Scheme9 Scheme13Packing

theorem zero_level_example : Fits 0 2 ∧ ¬(2:ℝ)*maxDivisorRatio 2 ≤ 0 := by
  constructor
  · intro R S hr hs eq
    have := one_le_mul_of_one_le_of_one_le hr hs
    linarith
  intro h
  have v := (ratio_le (n:=2) (by decide) (c:=0)).mp (by linarith) _ (first_pair (by decide))
  norm_num at v

theorem four_not_squarefree : ¬Squarefree (4:ℕ) := by
  intro h
  exact (Nat.squarefree_iff_prime_squarefree.mp h 2 Nat.prime_two) (by decide)

theorem restricted_factor_example :
    ∃ g : ArithmeticFunction ℝ, WellFactorable 1 g ∧ g 4 ≠ 0 ∧
      (1:ℝ) < 4*↑(Nat.minFac 4) := by
  let g : ArithmeticFunction ℝ := ⟨fun n => if n = 4 then 1 else 0,by simp⟩
  refine ⟨g,?_,by change (if (4:ℕ) = 4 then (1:ℝ) else 0) ≠ 0; norm_num,by norm_num⟩
  intro R S _ _ _
  have supp (r : ℝ) : Supported r (0 : ArithmeticFunction ℝ) := by
    intro n h
    exact (h rfl).elim
  have bd : OneBounded (0 : ArithmeticFunction ℝ) := by intro n; simp
  refine ⟨0,0,supp R,supp S,bd,bd,?_⟩
  intro n sf
  have ne : n ≠ 4 := fun t => four_not_squarefree (t ▸ sf)
  rw [zero_mul]
  exact if_neg ne

theorem rosser_cutoff_example (upper : Bool) :
    (1:ℝ) < 9/(2*(2:ℝ)^2) ∧ delta upper 9 2 2 1 = 1 := by
  refine ⟨by norm_num,?_⟩
  have old : allowed upper 9 2 1 := by simp [allowed]
  have stop : ¬allowed upper 9 2 2 := by
    intro h
    have v := (h.2 2 (by rw [Nat.prime_two.primeFactors]; simp)).1
    norm_num at v
  rw [delta,Nat.prime_two.divisors,sum_insert (by simp),sum_singleton,mul_one,mul_one]
  simp [rosser,old,stop]

theorem nonrough_kernel_example : K 3 6 36 = 1 := by
  have mu6 : μ 6 = 1 := by
    rw [show (6:ℕ) = 2*3 by decide,
      isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 2 3 by decide),
      moebius_apply_prime Nat.prime_two,moebius_apply_prime Nat.prime_three]
    norm_num
  have mu9 : μ 9 = 0 := moebius_eq_zero_of_not_squarefree fun h =>
    Nat.squarefree_iff_prime_squarefree.mp h 3 Nat.prime_three (by decide)
  have b : beta 3 6 = 1 := by
    have eq : ((6:ℕ).divisors.filter fun d : ℕ => (d:ℝ) ≤ 3) = {1,2,3} := by
      rw [show (3:ℝ) = ↑(3:ℕ) by norm_num]
      simp only [Nat.cast_le]
      decide
    rw [beta,eq,sum_insert (by simp),sum_insert (by simp),sum_singleton,
      moebius_apply_prime Nat.prime_two,moebius_apply_prime Nat.prime_three]
    norm_num
  rw [K,Nat.sum_divisorsAntidiagonal' (term 3 6),sum_eq_single 6]
  · norm_num [term,b,mu6]
  · intro s h ne
    by_cases lo : 3 < (s:ℝ)
    · by_cases hi : (s:ℝ) ≤ 6
      · have l : 3 < s := by exact_mod_cast lo
        have u : s ≤ 6 := by exact_mod_cast hi
        have miss : s ≠ 5 := fun e => (show ¬5 ∣ (36:ℕ) by decide)
          (e ▸ Nat.dvd_of_mem_divisors h)
        have eq : s = 4 := by omega
        subst s
        norm_num [term,mu9]
      · simp [term,hi]
    · simp [term,lo]
  · exact fun miss => (miss (by decide)).elim

theorem nonrough_weight_example :
    (rad 4 ≤ 3 ∧ ¬Squarefree (4:ℕ)) ∧
      W 3 6 (fun d => if d = 1 then 1 else 0) (4*9) = 1 := by
  refine ⟨⟨?_,four_not_squarefree⟩,?_⟩
  · rw [rad,show (4:ℕ) = 2*2 by decide,Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors]
    simp
  rw [W,sum_eq_single 1]
  · rw [show (4:ℕ)*9 = 36 by decide,Nat.div_one,nonrough_kernel_example]
    simp
  · intro d _ ne
    simp [ne]
  · exact fun miss => (miss (by decide)).elim

end
end Erdos287.EbadiDiv
