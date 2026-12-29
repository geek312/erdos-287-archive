import Erdos287.Scheme15SmallBV

/-! A pre-Cauchy input. The second inequality only needs a trivial
majorant in each progression, with a fixed divisor moment. -/
namespace Erdos287.Scheme15Spectral
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1400000

open ElliottHalberstamConjecture

def WeightedSmall (α : ℝ) (a d X : ℕ) (z : ℝ) : Prop :=
  ∃ y : ℕ, 2<y ∧ y≤X ∧ log X ≤ 2*log y ∧ ∃ w : ℕ → ℝ,
    let I := Icc 1 ⌊(y:ℝ)^((1:ℝ)/2-α/2)⌋₊
    (∀ q ∈ I, 0 ≤ E y q) ∧
    2*∑ q ∈ I, (w q)^2*(E y q / y) ≤ (log X)^d ∧
    |z|/X ≤ 1/(2*(log X)^a) + ∑ q ∈ I, w q*(E y q/y)

theorem pre_cauchy {α : ℝ} {a d X : ℕ} {z : ℝ}
    (s : WeightedSmall α a d X z) : Small α a d X z := by
  obtain ⟨y,hy,hx,l,w,ok,b,u⟩ := s
  refine ⟨y,hy,hx,l,?_⟩
  let I := Icc 1 ⌊(y:ℝ)^((1:ℝ)/2-α/2)⌋₊
  let v := fun q => E y q / y
  have nn (q : ℕ) (hq : q ∈ I) : 0 ≤ v q := div_nonneg (ok q hq) (by positivity)
  have g := sum_mul_sq_le_sq_mul_sq I (fun q => w q * √(v q)) (fun q => √(v q))
  have r : ∑ q ∈ I, √(v q)^2 = ∑ q ∈ I, v q :=
    sum_congr rfl (fun q hq => Real.sq_sqrt (nn q hq))
  have r₁ : ∑ q ∈ I, w q * √(v q) * √(v q) = ∑ q ∈ I, w q*v q := by
    apply sum_congr rfl
    intro q hq
    rw [mul_assoc,Real.mul_self_sqrt (nn q hq)]
  have r₂ : ∑ q ∈ I, (w q * √(v q))^2 = ∑ q ∈ I, (w q)^2*v q := by
    apply sum_congr rfl
    intro q hq
    rw [mul_pow,Real.sq_sqrt (nn q hq)]
  rw [r,r₁,r₂] at g
  have g' : 2*(∑ q ∈ I, w q*v q)^2 ≤ (log X)^d * ∑ q ∈ I, v q := by
    refine (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤2)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right b (sum_nonneg nn)
  rw [Nat.mul_comm 2 a,pow_mul,Finset.sum_div]
  refine (pow_le_pow_left₀ (by positivity) u 2).trans ?_
  change (1/(2*(log X)^a)+∑ q ∈ I,w q*v q)^2 ≤ 1/((log X)^a)^2+(log X)^d*∑ q ∈ I,v q
  rw [show 1/(2*(log X)^a) = 1/(log X)^a/2 by ring,← one_div_pow ((log X)^a) 2]
  nlinarith only [g',sq_nonneg (1/(log X)^a/2-∑ q ∈ I,w q*v q),sq_nonneg (1/(log X)^a)]

end
end Erdos287.Scheme15Spectral
