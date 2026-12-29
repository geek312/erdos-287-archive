import Paper287.Counting
import Paper287.Geometry
import Paper287.LargeTail
import Paper287.Exceptional

/-! The actual omitted set and smooth sites of §5.3.
The top-strip candidates here exclude the smooth reservoir itself. -/

namespace Paper287.Manuscript

open Finset Filter Topology Real Paper287.Rounded Paper287.Geometry
open scoped Classical
noncomputable section

def exceptional (L M : ℕ) (C : ℝ) :=
  (Ioc L M).filter fun n : ℕ => LargeTail.Tail C M n ∨ Exceptional.Power M n

def allSmooth (L M Y : ℕ) :=
  (Ioo (L+1) M).filter fun n : ℕ => Odd n ∧ n ∣ oddLcm Y

def width (ρ : ℝ) (M : ℕ) : ℝ :=
  Layers.mass (allSmooth (lower ρ M) M (paperY M)) / (100 * log ρ)

def sliver (ρ : ℝ) (M : ℕ) :=
  (Ioc (lower ρ M) M).filter fun n : ℕ =>
    Exceptional.Power M n ∧ (1-width ρ M)*M - 1 ≤ (n : ℝ)

def omitted (ρ C : ℝ) (M : ℕ) (V : Finset ℕ) :=
  forbidden (lower ρ M) M (exceptional (lower ρ M) M C) (sliver ρ M) V

def smooth (ρ C : ℝ) (M : ℕ) (V : Finset ℕ) :=
  let D := exceptional (lower ρ M) M C
  (allSmooth (lower ρ M) M (paperY M)).filter fun n : ℕ =>
    n ∉ D ∧ n+1 ∉ D ∧ n-1 ∉ D ∧ n+1 ∉ V ∧ n-1 ∉ V

def strip (ρ C : ℝ) (M : ℕ) (V : Finset ℕ) :=
  (Ioo (lower ρ M + 1) M).filter fun n : ℕ =>
    (1-width ρ M)*M ≤ (n : ℝ) ∧ Safe (lower ρ M) M (omitted ρ C M V) V n ∧
    ExactSite M (paperX M) n ∧ n ∉ smooth ρ C M V

variable {ρ C : ℝ} {M n : ℕ} {V : Finset ℕ}

theorem omitted_sub (ρ C : ℝ) (M : ℕ) (V : Finset ℕ) :
    omitted ρ C M V ⊆ exceptional (lower ρ M) M C :=
  fun _ hn => (mem_filter.mp hn).2.1

theorem smooth_safe (hn : n ∈ smooth ρ C M V) :
    Safe (lower ρ M) M (omitted ρ C M V) V n := by
  obtain ⟨hs,h0,h1,h2,h3,h4⟩ := mem_filter.mp hn
  obtain ⟨hi,ho,_⟩ := mem_filter.mp hs
  have h := omitted_sub ρ C M V
  exact ⟨hi,ho,fun a => h0 (h a),fun a => h1 (h a),fun a => h2 (h a),h3,h4⟩

theorem smooth_grid (hn : n ∈ smooth ρ C M V) : n ∣ oddLcm (paperY M) :=
  (mem_filter.mp (mem_filter.mp hn).1).2.2

theorem smooth_inside (ρ C : ℝ) (M : ℕ) (V : Finset ℕ) :
    smooth ρ C M V ⊆ Ioc (lower ρ M) M := by
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Ioo.mp (smooth_safe hn).1
  exact mem_Ioc.mpr (by omega)

theorem geometry (ρ C : ℝ) (M : ℕ) (V : Finset ℕ)
    (hv : ∀ n ∈ V, n ∈ Ioo (lower ρ M + 1) M ∧ Even n) :
    let B := omitted ρ C M V
    let U := strip ρ C M V ∪ V
    let R := smooth ρ C M V
    B ∪ U ∪ R ∈ Chains.deletions (Ioo (lower ρ M+1) M) ∧ Disjoint U B ∧ Disjoint (B ∪ U) R := by
  apply positions (D := exceptional (lower ρ M) M C) (A := sliver ρ M)
    (J := strip ρ C M V) (R := smooth ρ C M V) hv
  · intro n hn
    exact (mem_union.mp hn).elim (fun h => (mem_filter.mp h).2.2.1) smooth_safe
  · exact disjoint_left.mpr fun n hn => (mem_filter.mp hn).2.2.2.2

/-- Density zero for the exact prescribed B, uniformly in the even reserves.
The sharper equivalent with leading coefficient one is not used. -/
theorem omitted_sparse (ρ : ℝ) (hC : 0 < C) (V : ℕ → Finset ℕ) :
    Tendsto (fun M => ((omitted ρ C M (V M)).card : ℝ) / M) atTop (𝓝 0) := by
  let A := fun M => (Ioc 0 M).filter (LargeTail.Tail C M)
  let E := fun M => (Ioc 0 M).filter (Exceptional.Power M)
  have hA := LargeTail.sparse hC A (Eventually.of_forall fun _ _ h => mem_filter.mp h)
  have hE := Exceptional.sparse E (Eventually.of_forall fun _ _ h => mem_filter.mp h)
  have lim := hA.add hE
  rw [zero_add] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun M => ?_)
  have sub : omitted ρ C M (V M) ⊆ A M ∪ E M := by
    intro n hn
    obtain ⟨hi,he⟩ := mem_filter.mp (omitted_sub _ _ _ _ hn)
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have h : n ∈ Ioc 0 M := mem_Ioc.mpr (by omega)
    exact mem_union.mpr (he.imp (fun a => mem_filter.mpr ⟨h,a⟩) (fun a => mem_filter.mpr ⟨h,a⟩))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card sub).trans (card_union_le (A M) (E M))) (Nat.cast_nonneg M)

end
end Paper287.Manuscript
