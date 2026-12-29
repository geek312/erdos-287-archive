import Erdos287.Scheme19CoDual
import Erdos287.Scheme19CoScale
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


variable {A : ℝ} {M q L : ℕ}

theorem co_radius_unbounded (a : 1 ≤ A) : Tendsto (coRadius A) atTop atTop := by
  have ap : 0 < A := by linarith
  have t : Tendsto (fun M : ℕ => log M) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have v := tendsto_log_atTop.comp t
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [t.eventually (eventually_gt_atTop 0),v.eventually (eventually_gt_atTop 0),
    t.eventually (isLittleO_log_id_atTop.bound (by positivity : (0:ℝ) < 1/(6*A*(n+1))))]
    with M m l s
  change 0 < log M at m
  change 0 < log (log M) at l
  simp only [id_eq,Real.norm_eq_abs,abs_of_pos m,abs_of_pos l] at s
  rw [div_mul_eq_mul_div,one_mul] at s
  apply Nat.le_floor
  apply (le_div_iff₀ (by positivity)).mpr
  linarith [(le_div_iff₀ (by positivity : (0:ℝ) < 6*A*(n+1))).mp s,mul_pos ap l]

theorem co_limit_bound (m : 1 < M) (hp : q.Prime)
    (u : (M:ℝ)/(log M)^A ≤ q) : M/q ≤ coLimit A M := by
  have l := log_pos (show 1 < (M:ℝ) by exact_mod_cast m)
  apply Nat.le_floor
  apply Nat.cast_div_le.trans
  exact (div_le_iff₀' (Nat.cast_pos.mpr hp.pos)).mpr
    ((div_le_iff₀ (by positivity)).mp u)

def CoGood (A : ℝ) (M q : ℕ) :=
  q.Prime ∧ M.sqrt < q ∧ M/q ≤ coLimit A M ∧ q ∉ outsideRows A M

theorem co_good_pattern (h : CoGood A M q) {S : Finset ℕ} (ne : S.Nonempty)
    (row : S ∈ arithOptions L M q) :
    coRadius A M < S.card ∧ coRadius A M < (Icc (L/q+1) (M/q) \ S).card :=
  co_outside_sizes h.1 h.2.1 (Nat.succ_pos _) h.2.2.1 (arith_mem.mp row).1 ne
    (arith_mem.mp row).2 h.2.2.2

/-- The exceptional set is chosen before the row, lower threshold and
pattern. Both conclusions hold simultaneously for every eligible row. -/
theorem co_subset_sparsity (a : 1 ≤ A) :
    ∀ᶠ M : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ) ≤ (M:ℝ)^((1:ℝ)/4) ∧
      ∀ q : ℕ, q.Prime → M.sqrt < q → (M:ℝ)/(log M)^A ≤ q → q ∉ E →
        ∀ (L : ℕ) (S : Finset ℕ), S ⊆ Icc (L/q+1) (M/q) → S.Nonempty →
          (∑ j ∈ S, (j:ZMod q)⁻¹) = 0 →
          coRadius A M < S.card ∧ coRadius A M < (Icc (L/q+1) (M/q) \ S).card := by
  filter_upwards [co_exception_quarter a,eventually_gt_atTop 1] with M e m
  refine ⟨outsideRows A M,e,?_⟩
  intro q hp high u out L S sub ne z
  have bq := (Nat.div_lt_iff_lt_mul hp.pos).mpr (Nat.sqrt_lt.mp high)
  have dv := (row_numerator_zero_iff hp bq
    (sub.trans (Icc_subset_Icc (Nat.succ_pos _) le_rfl))).mp z
  exact co_good_pattern ⟨hp,high,co_limit_bound m hp u,out⟩ ne (arith_mem.mpr ⟨sub,dv⟩)

theorem co_pinned_tax {pins : ℕ → Finset ℕ} (h : CoGood A M q) (p : (pins q).Nonempty)
    (feasible : (prune (arithOptions L M) pins q).Nonempty) :
    ((coRadius A M:ℝ)+1)/M ≤ minCost L M (prune (arithOptions L M) pins) q := by
  rw [minCost,dif_pos feasible]
  refine le_inf' feasible _ fun S hS => ?_
  obtain ⟨s,w⟩ := mem_filter.mp hS
  have c := (co_good_pattern h (p.mono w) s).2
  apply le_trans _ (cost_card_bound h.1.pos S)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt c) (by positivity)

/-- Summing the tax loses at most the common exceptional cardinality,
rather than one exception allowance for each distinct lower endpoint. -/
theorem co_aggregate_tax {Q D : Finset ℕ} (m : 1 < M)
    (high : HighPrimes Q M) (size : ∀ q ∈ Q, (M:ℝ)/(log M)^A ≤ q)
    (ok : IsExceptionalSet D) (hm : D.max' ok.nonempty = M) (hl : L < D.min' ok.nonempty)
    (active : ∀ q ∈ Q, (cofactorSet D q).Nonempty) :
    ((Q \ outsideRows A M).card:ℝ) * (((coRadius A M:ℝ)+1)/M) ≤
      reciprocalMass (Ioc L M) - 1 - reciprocalMass (lowSites L M D Q) := by
  rw [←mass_split_exceptional high ok hm hl,←nsmul_eq_mul,←sum_const]
  refine le_trans (b:=∑ q ∈ Q \ outsideRows A M, cost L M q (cofactorSet D q)) ?_
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => cost_nonneg _ _ _ _))
  refine sum_le_sum fun q hq => ?_
  obtain ⟨t,out⟩ := mem_sdiff.mp hq
  obtain ⟨hp,hu⟩ := high q t
  have c := (co_good_pattern ⟨hp,hu,co_limit_bound m hp (size _ t),out⟩
    (active _ t) (arith_selected ok hm hl hp)).2
  apply le_trans _ (cost_card_bound hp.pos _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt c) (by positivity)

end
end Erdos287.Scheme19Row
