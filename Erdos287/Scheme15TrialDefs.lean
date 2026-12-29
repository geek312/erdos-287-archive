import Erdos287.Scheme14Language
import Erdos287.Scheme12FarAssembly

/-! A fixed quantitative prime supply at the discrete trial scale. -/
namespace Erdos287.Scheme15Trial
open Scheme5
noncomputable section

def c : ℝ := Real.exp (-(2^100000 : ℝ))

theorem c_pos : 0 < c := Real.exp_pos _

def Good {G m : ℕ} (d : ℕ) (A : Fin G × Fin m → ℕ) (N : ℕ) : Prop :=
  ∃ g h : Fin G, g.val < h.val ∧ ValidDiff G d g h ∧ ∃ i j : Fin m,
    ∃ U : Finset ℕ, U ⊆ sampleWindow N ∧ Scheme14.Size (G*m) c N U.card ∧
      ∀ n ∈ U, Nat.Prime (A (g,i)*n+1) ∧ Nat.Prime (A (h,j)*n+1)

end
end Erdos287.Scheme15Trial
