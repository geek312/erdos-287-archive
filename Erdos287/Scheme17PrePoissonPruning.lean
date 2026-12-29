import Erdos287.Scheme17PruneWeight
import Erdos287.Scheme17PruneBudget

namespace Erdos287.Scheme17Prune
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}

def loss (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (j : ℕ) :=
  ∑ i ∈ cutSites X (roughCut X) (meshCut X j), entry B P X V g β f α t i

def trimmed (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (j : ℕ) :=
  splitBlock B none (some none) P X V g β f false α t - loss B P X V g β f α t j

theorem pre_poisson_pruning (sys : System B P) (fix : 2 ≤ B none * P)
    (mx : ∀ x, B x ≤ B none * P) (a : ℕ) (β α t : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ),
      GoodRoots B none (some none) P X α V g → MainWeight (level β X) f →
      |loss B P X V g β f α t j| ≤ X/(log X)^a := by
  filter_upwards [budget a (2^exponent k) (cost B) (cost_nonneg _)] with j h
  filter_upwards [h,eventually_ge_atTop (B none*P)] with X u hx
  intro V g f good main
  have l := log_pos (by exact_mod_cast (show 1 < X by omega) : (1:ℝ)<X)
  let A := cutSites X (roughCut X) (meshCut X j)
  have m := entry_moment sys fix (fun r => (mx r).trans hx) good main A (filter_subset _ _) t
  have z : (A.card:ℝ) ≤ (↑(roughCut X * X.log2 + 256*(X / meshCut X j)+257 : ℕ):ℝ) :=
    Nat.cast_le.mpr (cut_card X _ _ u.1)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [mul_pow]
  apply le_trans _ u.2
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply m.trans
  have := cost_nonneg B
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z (sq_nonneg _)) (by positivity)

theorem entry_expansion (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (i : ℕ) :
    entry B P X V g β f α t i =
      ∑ w ∈ V, ∑ r ∈ Icc 1 ⌊level β X⌋₊,
        if active B P α t X i w r then g w * f r * hb X (i+1) else 0 := by
  rw [entry,terms,sum_filter,sum_product]


end
end Erdos287.Scheme17Prune

