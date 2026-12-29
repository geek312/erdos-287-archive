import Erdos287.Scheme15Neighbor
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! A uniform divisor estimate, with a fixed price for each small prime. -/
namespace Erdos287.Scheme15Pool
open Real Filter Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {ε : ℝ}

theorem divisor_bound (e : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ n : ℕ, n ≤ M → (n.divisors.card : ℝ) ≤ (M:ℝ)^ε := by
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ; positivity
  have lim := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨P,hP⟩ := eventually_atTop.mp (lim.eventually_ge_atTop 2)
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 1
      (one_lt_rpow (by norm_num : 1 < (2:ℝ)) hδ)).eventually_le_const zero_lt_one)
  let C := (K:ℝ)+2
  have cp : 1 ≤ C := by unfold C; linarith [(Nat.cast_nonneg (α:=ℝ) K)]
  have step (p k : ℕ) (pr : p.Prime) :
      (k:ℝ)+1 ≤ (if p<P then C else 1) * ((p:ℝ)^k)^δ := by
    have q : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
    rw [← rpow_natCast_mul (by positivity),mul_comm (k:ℝ),rpow_mul_natCast (by positivity)]
    have z : 1 ≤ ((p:ℝ)^δ)^k := one_le_pow₀ (one_le_rpow (by linarith) hδ.le)
    split
    · by_cases v : K ≤ k
      · have hh := hK k v
        simp only [pow_one,div_le_iff₀ (by positivity : 0 < ((2:ℝ)^δ)^k),one_mul] at hh
        have h := hh.trans (pow_le_pow_left₀ (by positivity) (rpow_le_rpow (by norm_num) q hδ.le) k)
        have c2 : 2 ≤ C := by unfold C; simp
        nlinarith
      · exact le_trans (show (k:ℝ)+1 ≤ C by
          unfold C; linarith [Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_ge v)])
          (le_mul_of_one_le_right (by linarith) z)
    · rename_i t
      rw [one_mul]
      have hp : (2:ℝ) ≤ (p:ℝ)^δ := hP p (le_of_not_gt t)
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hp k)
      exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
  filter_upwards [lim.eventually_ge_atTop (C^P),eventually_ge_atTop 1] with M big hM n hn
  change C^P ≤ (M:ℝ)^δ at big
  by_cases nz : n = 0
  · simp [nz,Real.rpow_nonneg]
  rw [Nat.card_divisors nz,Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then C else 1) * ((p:ℝ)^n.factorization p)^δ := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      push_cast
      exact step p _ (Nat.mem_primeFactors.mp hp).1
    _ ≤ (M:ℝ)^δ * (M:ℝ)^δ := by
      rw [prod_mul_distrib,← prod_filter (s:=n.primeFactors) (fun p => p<P) (fun _ => C),
        prod_const,Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · apply le_trans _ big
        exact pow_le_pow_right₀ cp ((card_le_card (show n.primeFactors.filter (·<P) ⊆ range P
          from fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range P))
      · apply Real.rpow_le_rpow (by positivity) _ hδ.le
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization nz).symm.trans_le hn
    _ = _ := by
      rw [← rpow_add (by exact_mod_cast hM : 0 < (M:ℝ))]
      congr 1; unfold δ; ring

end
end Erdos287.Scheme15Pool
