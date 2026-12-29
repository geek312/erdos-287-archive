import Erdos287GapTheory.Distribution.BombieriVinogradov

/-! The estimate before applying the prime-counting mean theorem. -/
namespace Erdos287.Scheme15Spectral
open Real Filter Finset
noncomputable section

def Small (α : ℝ) (a d X : ℕ) (z : ℝ) : Prop :=
  ∃ y : ℕ, 2<y ∧ y≤X ∧ log X ≤ 2*log y ∧
    (|z| / X)^2 ≤ 1/(log X)^(2*a) + (log X)^d *
      ((∑ q ∈ Icc 1 ⌊(y:ℝ)^((1:ℝ)/2-α/2)⌋₊, ElliottHalberstamConjecture.E y q) / (y:ℝ))

end
end Erdos287.Scheme15Spectral
