import Erdos287.Scheme15RowProduct

/-! A full or conditioned four-factor box for high-frequency separation. -/
namespace Erdos287.Scheme15Pool
open Finset
noncomputable section

def SupplyBox (M q : ℕ) (c : ℝ) (A B : Finset ℕ) : Prop :=
  c*(M:ℝ) / q ≤ ((A ×ˢ (B ×ˢ (B ×ˢ B))).card:ℝ) ∧
  c*(M:ℝ)^((1:ℝ)/4) / q ≤ A.card ∧
  (A.card:ℝ) ≤ 2*(M:ℝ)^((1:ℝ)/4) / q ∧
  (∀ a ∈ A, 9/10*(M:ℝ)^((1:ℝ)/4) < (q:ℝ)*a ∧
    (a:ℝ) < (M:ℝ)^((1:ℝ)/4) / q ∧ Even (q*a)) ∧
  (∀ b ∈ B, 9/10*(M:ℝ)^((1:ℝ)/4) < b ∧ (b:ℝ) < (M:ℝ)^((1:ℝ)/4)) ∧
  ∀ z ∈ A ×ˢ (B ×ˢ (B ×ˢ B)),
    let n := q*z.1*z.2.1*z.2.2.1*z.2.2.2
    M < 2*n ∧ n < M ∧ n ∣ Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/10)⌋₊

end
end Erdos287.Scheme15Pool
