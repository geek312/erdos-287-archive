import Erdos287.Scheme14Count
import Erdos287.Scheme13GroupFiniteness

/-! Common counting statements for fixed arrays and disjoint pairs. -/
namespace Erdos287.Scheme14
open Finset Filter Real Scheme5 Scheme13Window
noncomputable section

variable {G m K X Y n : ℕ} {c : ℝ}

def Frequent (d : ℕ) (A : Fin G × Fin m → ℕ) (s : Span) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∃ g h : Fin G, g.val < h.val ∧ ValidDiff G d g h ∧
    ∃ i j : Fin m, ∃ U : Finset ℕ, U ⊆ win s N ∧ Size (G*m) c N U.card ∧
      ∀ n ∈ U, Nat.Prime (A (g,i)*n+1) ∧ Nat.Prime (A (h,j)*n+1)

def Separated (Z : Finset ℕ) : Prop :=
  ∀ z ∈ Z, z+1 ∉ Z

def Pack (K : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∃ Z : Finset ℕ, Size K c M Z.card ∧ Separated Z ∧
    ∀ z ∈ Z, (M:ℝ)/exp 1 < z ∧ z < M ∧
      ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ n ≤ M) → mass S = 1 → z ∉ S ∧ z+1 ∉ S

theorem Size.move (h : Size K c Y n) (hc : 0 < c) (hy : 0 < Y) (_hx : 0 < X)
    {D : ℕ} (hd : 0 < D) (h₁ : X ≤ D*Y) (h₂ : Y ≤ X^2) :
    Size K (c/(D*2^(17*K))) X n := by
  have hL : loss Y ≤ 2 * loss X := by
    have u : (Y:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast h₂
    have v := Real.log_le_log (by positivity) u
    rw [Real.log_pow] at v
    unfold loss
    push_cast at v
    linarith
  have p := loss_pos Y
  have b := pow_le_pow_left₀ p.le hL (17*K)
  rw [mul_pow] at b
  have r : (X:ℝ) ≤ D*(Y:ℝ) := by exact_mod_cast h₁
  unfold Size
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ c * (D * (Y:ℝ)) := by gcongr
    _ = D * (c * Y) := by ring
    _ ≤ D * ((n:ℝ) * (2^(17*K) * loss X^(17*K))) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left b (by positivity))) (by positivity)
    _ = _ := by ring

end
end Erdos287.Scheme14
