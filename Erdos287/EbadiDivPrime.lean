import Erdos287.EbadiDivRosser

/-! Exact parity-sensitive Rosser boundary at one additional prime. -/
namespace Erdos287.EbadiDiv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1300000


open scoped Classical

variable {D z : ℝ} {f p : ℕ} {upper : Bool}

theorem tested_prime (hp : p.Prime) (sf : Squarefree f) (rough : Rough p f) :
    cubic upper D (p*f) p ↔
      (tested upper (f.primeFactors.card+1) → (f:ℝ)*p^3 < D) := by
  have np : p ∉ f.primeFactors := fun h =>
    (lt_irrefl (p:ℝ)) (rough p hp (Nat.mem_primeFactors.mp h).2.1)
  have all : primePrefix (p*f) p = insert p f.primeFactors := by
    rw [primePrefix,Nat.primeFactors_mul hp.ne_zero sf.ne_zero,hp.primeFactors,singleton_union]
    apply filter_true_of_mem
    intro q hq
    rcases mem_insert.mp hq with rfl|h
    · exact le_rfl
    exact (Nat.cast_lt.mp (rough q (Nat.prime_of_mem_primeFactors h)
      (Nat.mem_primeFactors.mp h).2.1)).le
  rw [cubic,all,card_insert_of_notMem np,prod_insert np,
    Nat.prod_primeFactors_of_squarefree sf,Nat.cast_mul]
  rw [show (p:ℝ)*f*p^2 = (f:ℝ)*p^3 by ring]

/-- The value in both boundary strips, including the different endpoints. -/
theorem rosser_prime_boundary (upper : Bool) (hp : p.Prime) (sf : Squarefree f)
    (rough : Rough p f) (pz : (p:ℝ) < z) :
    delta upper D z p f =
      if (if tested upper (f.primeFactors.card+1) then (f:ℝ) < D/p^3 else (f:ℝ) ≤ D/p)
      then 0 else rosser upper D z f := by
  have mp : largest p = p := by simp [largest,hp.primeFactors]
  have pp := hp.pos
  have pr : 0 < (p:ℝ) := by positivity
  have iff : allowed upper D z (p*f) ↔ allowed upper D z f ∧
      (if tested upper (f.primeFactors.card+1) then (f:ℝ) < D/p^3 else (f:ℝ) ≤ D/p) := by
    rw [append_criterion hp.ne_zero sf.ne_zero (by rwa [mp]) (by rwa [mp]),
      hp.primeFactors]
    simp only [mem_singleton,forall_eq]
    rw [tested_prime hp sf rough,Nat.cast_mul,mul_comm (p:ℝ)]
    by_cases t : tested upper (f.primeFactors.card+1)
    · rw [if_pos t,lt_div_iff₀ (by positivity)]
      have inc : (f:ℝ)*p ≤ (f:ℝ)*p^3 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast hp.one_lt.le)
          (by norm_num)) (Nat.cast_nonneg _)
      exact ⟨fun h => ⟨h.1,h.2.2 t⟩,fun h => ⟨h.1,inc.trans h.2.le,fun _ => h.2⟩⟩
    rw [if_neg t,le_div_iff₀ pr]
    simp [t]
  rw [delta,hp.divisors,sum_insert (by simp [hp.one_lt.ne]),sum_singleton,one_mul]
  simp only [rosser,iff,isMultiplicative_moebius.map_mul_of_coprime
    (large_coprime hp.ne_zero (show Rough (largest p) f by rwa [mp])),moebius_apply_prime hp]
  split_ifs <;> first | tauto | ring

end
end Erdos287.EbadiDiv
