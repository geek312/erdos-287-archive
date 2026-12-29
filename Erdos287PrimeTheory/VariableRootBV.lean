import Erdos287PrimeTheory.Distribution

/-!
# Prime weights with a family of auxiliary roots

The uniform quantifier on reduced residue classes allows a separate
extremal class for each modulus, after the endpoint is fixed. This deals
with signed mixtures whose total variation at each modulus is bounded.
The level applies to the full product of the two moduli.
-/

namespace Erdos287PrimeTheory.VariableRootBV
open Filter Finset Erdos287MajorArcs
open scoped Classical
noncomputable section

def error (x : ℝ) (m a : ℕ) : ℝ := primeWeight x m a - x / m.totient

/-- The maximum is taken over the reduced classes, including 0 modulo 1. -/
theorem choose_worst (x : ℝ) :
    ∃ a : ℕ → ℕ, ∀ m : ℕ, 1 ≤ m →
      a m < m ∧ (a m).Coprime m ∧
      ∀ r < m, Nat.Coprime r m → |error x m r| ≤ |error x m (a m)| := by
  have h (m : ℕ) : ∃ a : ℕ, 1 ≤ m →
      a < m ∧ a.Coprime m ∧
      ∀ r < m, Nat.Coprime r m → |error x m r| ≤ |error x m a| := by
    by_cases hm : 1 ≤ m
    · let R := (range m).filter fun i => i.Coprime m
      have pos : R.Nonempty := by
        by_cases h1 : m = 1
        · exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by simp [h1]⟩⟩
        exact ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega), by simp⟩⟩
      obtain ⟨a, ha, best⟩ := exists_max_image R (fun r => |error x m r|) pos
      obtain ⟨lo,unit⟩ := mem_filter.mp ha
      exact ⟨a, fun _ => ⟨mem_range.mp lo,unit,fun r hr hc =>
        best r (mem_filter.mpr ⟨mem_range.mpr hr,hc⟩)⟩⟩
    exact ⟨0, fun hs => (hm hs).elim⟩
  exact Classical.axiomOfChoice h

variable {ι : Type*}

/-- A label may encode a different choice of rational root at every
prime dividing q. Repeated labels and cancellation are allowed. -/
theorem mixture_bound {x H : ℝ} {Q F : ℕ} (hF : 0 < F)
    (bound : ∀ a : ℕ → ℕ, (∀ m : ℕ, 1 ≤ m → a m < m ∧ (a m).Coprime m) →
      (∑ m ∈ Icc 1 Q, |error x m (a m)|) ≤ H)
    (S : Finset ℕ) (labels : ℕ → Finset ι)
    (r : ℕ → ι → ℕ) (w : ℕ → ι → ℝ)
    (cut : ∀ q ∈ S, F*q ∈ Icc 1 Q)
    (unit : ∀ q ∈ S, ∀ i ∈ labels q, r q i < F*q ∧ (r q i).Coprime (F*q))
    (mass : ∀ q ∈ S, ∑ i ∈ labels q, |w q i| ≤ 1) :
    |∑ q ∈ S, ∑ i ∈ labels q, w q i * error x (F*q) (r q i)| ≤ H := by
  obtain ⟨a,ha⟩ := choose_worst x
  have hi : Function.Injective (fun q => F*q) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hF e
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ S, |error x (F*q) (a (F*q))| := by
      refine sum_le_sum fun q hq => ?_
      have best := (ha (F*q) (mem_Icc.mp (cut q hq)).1).2.2
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ labels q, |w q i| * |error x (F*q) (a (F*q))| := by
          refine sum_le_sum fun i hi => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (best _ (unit q hq i hi).1 (unit q hq i hi).2) (abs_nonneg _)
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (mass q hq)
    _ = ∑ m ∈ S.image (fun q => F*q), |error x m (a m)| :=
      by rw [sum_image hi.injOn]
    _ ≤ ∑ m ∈ Icc 1 Q, |error x m (a m)| :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr cut) (fun _ _ _ => abs_nonneg _)
    _ ≤ H := bound a fun m hm => ⟨(ha m hm).1, (ha m hm).2.1⟩

def MixtureLevel (ι : Type*) (θ : ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β < θ → ∀ A : ℕ, 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ F : ℕ, 0 < F → ∀ (S : Finset ℕ) (labels : ℕ → Finset ι)
        (r : ℕ → ι → ℕ) (w : ℕ → ι → ℝ),
      (∀ q ∈ S, F*q ∈ Icc 1 ⌊x^β⌋₊) →
      (∀ q ∈ S, ∀ i ∈ labels q, r q i < F*q ∧ (r q i).Coprime (F*q)) →
      (∀ q ∈ S, ∑ i ∈ labels q, |w q i| ≤ 1) →
      |∑ q ∈ S, ∑ i ∈ labels q, w q i * error x (F*q) (r q i)| ≤ C*x/(Real.log x)^A

theorem mixture_of_level {θ : ℝ} (input : HasPrimeDistributionLevel θ) :
    MixtureLevel ι θ := by
  intro β pos lt A hA
  obtain ⟨C,hC,h⟩ := input β pos lt A hA
  refine ⟨C,hC,h.mono ?_⟩
  intro x hx F hF S labels r w cut unit mass
  exact mixture_bound (x := x) (Q := ⌊x^β⌋₊) hF hx S labels r w cut unit mass

theorem mixture_half : MixtureLevel ι (1/2) :=
  mixture_of_level prime_distribution_half

end
end Erdos287PrimeTheory.VariableRootBV
