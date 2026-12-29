import Erdos287.Scheme18MassDual

namespace Erdos287.Scheme18Global
open Finset Scheme14Cycles Scheme15Pin Scheme4
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

open Scheme9Paths
open private no_prime_lcm from Erdos287.Scheme9PropagationPaths

def fullResidue (L M q : ℕ) : ZMod q := ∑ j ∈ Icc (L/q+1) (M/q), (j:ZMod q)⁻¹

def minCost (L M : ℕ) (a : ℕ → Finset (Finset ℕ)) (q : ℕ) :=
  if h : (a q).Nonempty then (a q).inf' h (cost L M q) else 0

/-- With nonzero full residue, a single missing cofactor must pay exactly that residue.
If it lies outside the row or is already pinned, at least two omissions are necessary. -/
def mandatoryCount (L M : ℕ) (pins : ℕ → Finset ℕ) (q : ℕ) : ℕ :=
  if ∃ j ∈ Icc (L/q+1) (M/q) \ pins q, (j:ZMod q)⁻¹ = fullResidue L M q then 1 else 2

variable {L M q : ℕ} {U : Finset ℕ} {pins : ℕ → Finset ℕ}
    {a : ℕ → Finset (Finset ℕ)}

theorem option_zero (hp : q.Prime) (high : Nat.sqrt M < q)
    (hu : U ∈ arithOptions L M q) : (∑ j ∈ U, (j:ZMod q)⁻¹) = 0 := by
  have : Fact q.Prime := ⟨hp⟩
  have cut : M/q < q := (Nat.div_lt_iff_lt_mul hp.pos).mpr (Nat.sqrt_lt.mp high)
  have d : (lcmUpTo (M/q) : ZMod q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (no_prime_lcm hp cut)
  obtain ⟨sub,dv⟩ := arith_mem.mp hu
  apply mul_left_cancel₀ d
  rw [mul_zero]
  refine Eq.trans ?_ ((ZMod.natCast_eq_zero_iff _ _).mpr dv)
  rw [cofactorNumerator,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hj)
  have pos := (Nat.succ_pos _).trans_le lo
  have nz : (j:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (Nat.not_dvd_of_pos_of_lt pos (hi.trans_lt cut))
  rw [←div_eq_mul_inv,div_eq_iff nz,←Nat.cast_mul,Nat.div_mul_cancel (dvd_lcmUpTo pos hi).1]

theorem cost_card_bound (hp : 0 < q) (U : Finset ℕ) :
    ((Icc (L/q+1) (M/q) \ U).card:ℝ) / M ≤ cost L M q U := by
  rw [cost,←mul_one_div,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro j hj
  obtain ⟨l,h⟩ := mem_Icc.mp (mem_sdiff.mp hj).1
  have pos := Nat.mul_pos ((Nat.succ_pos _).trans_le l) hp
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr pos)
    (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hp).mp h))

theorem mandatory_count_bounds (L M : ℕ) (pins : ℕ → Finset ℕ) (q : ℕ) :
    1 ≤ mandatoryCount L M pins q ∧ mandatoryCount L M pins q ≤ 2 := by
  unfold mandatoryCount
  split <;> decide

theorem mandatory_omissions (hp : q.Prime) (high : Nat.sqrt M < q)
    (nz : fullResidue L M q ≠ 0) (allowed : U ∈ prune (arithOptions L M) pins q) :
    mandatoryCount L M pins q ≤ (Icc (L/q+1) (M/q) \ U).card := by
  obtain ⟨h,pin⟩ := mem_filter.mp allowed
  let V := Icc (L/q+1) (M/q) \ U
  have r : (∑ j ∈ V, (j:ZMod q)⁻¹) = fullResidue L M q := by
    unfold V
    rw [sum_sdiff_eq_sub (arith_mem.mp h).1,option_zero hp high h,sub_zero]
    rfl
  have v : 0 < V.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (fun x =>
    nz (by rw [←r,x,sum_empty])))
  by_cases c : V.card = 1
  · obtain ⟨j,eq⟩ := card_eq_one.mp c
    have jv := mem_sdiff.mp (show j ∈ Icc (L/q+1) (M/q) \ U from
      show j ∈ V by rw [eq];simp)
    rw [eq,sum_singleton] at r
    have good : ∃ j ∈ Icc (L/q+1) (M/q) \ pins q, (j:ZMod q)⁻¹ = fullResidue L M q :=
      ⟨j,mem_sdiff.mpr ⟨jv.1,fun x => jv.2 (pin x)⟩,r⟩
    rw [mandatoryCount,if_pos good]
    exact v
  exact (mandatory_count_bounds L M pins q).2.trans (show 2 ≤ V.card by omega)

theorem pinned_row_mass_tax (hp : q.Prime) (high : Nat.sqrt M < q)
    (nz : fullResidue L M q ≠ 0) (active : (pins q).Nonempty)
    (feasible : (prune (arithOptions L M) pins q).Nonempty) :
    (∀ U ∈ prune (arithOptions L M) pins q, U.Nonempty ∧ U ≠ Icc (L/q+1) (M/q)) ∧
    0 < 1 / (M:ℝ) ∧ 1 / (M:ℝ) ≤ (mandatoryCount L M pins q:ℝ) / M ∧
    (mandatoryCount L M pins q:ℝ) / M ≤ minCost L M (prune (arithOptions L M) pins) q := by
  have pos : 0 < M := by
    obtain ⟨j,hj⟩ := active
    obtain ⟨V,hV⟩ := feasible
    obtain ⟨u,v⟩ := mem_filter.mp hV
    obtain ⟨l,r⟩ := mem_Icc.mp ((arith_mem.mp u).1 (v hj))
    exact (Nat.mul_pos ((Nat.succ_pos _).trans_le l) hp.pos).trans_le
      ((Nat.le_div_iff_mul_le hp.pos).mp r)
  refine ⟨?_,by positivity,div_le_div_of_nonneg_right ?_ (by positivity),?_⟩
  · intro U hu
    obtain ⟨u,v⟩ := mem_filter.mp hu
    refine ⟨active.mono v,fun eq => nz ?_⟩
    subst U
    exact option_zero hp high u
  · exact_mod_cast (mandatory_count_bounds L M pins q).1
  rw [minCost,dif_pos feasible]
  exact le_inf' feasible _ fun U u =>
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (mandatory_omissions hp high nz u))
      (by positivity)).trans (cost_card_bound hp.pos _)

theorem minCost_le (L M : ℕ) (h : U ∈ a q) : minCost L M a q ≤ cost L M q U := by
  rw [minCost,dif_pos (show (a q).Nonempty from ⟨_,h⟩)]
  exact inf'_le _ h

end
end Erdos287.Scheme18Global

