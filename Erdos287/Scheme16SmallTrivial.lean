import Erdos287.Scheme15Boxes

/-! A one-progression estimate for the Mangoldt endpoint with its full main term. -/
namespace Erdos287.Scheme16Small
open Finset Real Filter OAI.LargePrimeGaps
open ArithmeticFunction hiding log
open Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift Scheme13RootReindex
open Scheme13Mertens Scheme15Poly Scheme15Spectral
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {X q : ℕ}

theorem residue_card (c : ℕ) (h : 0 < q) (u : q ≤ X) :
    (((Ioc 0 X).filter fun n => n % q = c).card:ℝ) ≤ 2*X/q := by
  have t : ((Ioc 0 X).filter fun n => n%q=c).card ≤ (range (X/q+1)).card := by
    apply card_le_card_of_injOn (fun n => n/q)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.mp
        (mem_filter.mp hn).1).2))
    intro a ha b hb e
    exact Nat.ext_div_modEq e ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  rw [card_range] at t
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (show ((Ioc 0 X).filter fun n => n%q=c).card*q ≤ 2*X by
    refine (Nat.mul_le_mul_right q t).trans ?_
    rw [add_mul,one_mul]
    have : X/q*q ≤ X := Nat.div_mul_le_self _ _
    omega)

theorem residue_trivial (c : ℕ) (h : 0 < q) (u : q ≤ X) (l : 1 ≤ log X) :
    |residuePrefix vonMangoldt X q c - (X:ℝ)/q.totient| ≤
      3*(X:ℝ)*log X*((q.divisors.card:ℝ)/q) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast h
  have hn : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr h
  have lp := zero_lt_one.trans_le l
  have t : 1 ≤ (q.divisors.card:ℝ) := by
    exact_mod_cast (show 1 ≤ q.divisors.card from card_pos.mpr
      ⟨q,Nat.mem_divisors.mpr ⟨dvd_refl _,h.ne'⟩⟩)
  have num : |residuePrefix vonMangoldt X q c| ≤ 2*X/q*log X := by
    unfold residuePrefix residueSlice
    rw [abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
    refine (sum_le_sum (g:=fun _ => log X) ?_).trans ?_
    · intro n hn
      obtain ⟨np,nx⟩ := mem_Ioc.mp (mem_filter.mp hn).1
      exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr nx))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (residue_card _ h u) lp.le
  have den : (X:ℝ)/q.totient ≤ X*((q.divisors.card:ℝ)/q) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hn hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast nat_le_card_divisors_mul_totient q)
      (Nat.cast_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ (X:ℝ)/q.totient by positivity)]
  refine (add_le_add num den).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left t lp.le,mul_le_mul_of_nonneg_right l
    (Nat.cast_nonneg q.divisors.card)]

theorem endpoint_trivial (h : 0 < q) (u : q ≤ X) (l : 1 ≤ log X) :
    (endpointError X q:ℝ) ≤ 3*(X:ℝ)*log X*((q.divisors.card:ℝ)/q) := by
  have lp := zero_lt_one.trans_le l
  let R := 3*(X:ℝ)*log X*((q.divisors.card:ℝ)/q)
  change (endpointError X q:ℝ) ≤ ((⟨R,by unfold R;positivity⟩:NNReal):ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro c _
  split
  · apply NNReal.coe_le_coe.mp
    change |residuePrefix vonMangoldt ⌊(X:ℝ)⌋₊ q c - (X:ℝ)/q.totient| ≤ R
    rw [Nat.floor_natCast]
    exact residue_trivial c h u l
  exact bot_le

end
end Erdos287.Scheme16Small
