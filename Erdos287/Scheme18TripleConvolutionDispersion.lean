import Erdos287.Scheme18TriplePacking
import Erdos287.Scheme18TripleSplit
import Erdos287.Scheme18TripleCentered

namespace Erdos287.Scheme18Triple
open Finset Real Scheme17HB
noncomputable section

/-- At both limiting levels and both strict test levels, the hybrid lcm
above the square root admits the split. The smaller exponent on the
complement is paid for with a subproduct of the smooth primes. -/
theorem hybrid_triple_split {x θ η ε : ℝ} {z m n : ℕ} (hx : 1 < x)
    (level : θ = 7/13 ∨ θ = 78/145 ∨ θ = 27/50 ∨ θ = 673/1250)
    (ep : 0 ≤ ε) (ηp : 0 ≤ η) (hz : (z:ℝ) ≤ x^η)
    (a : Hybrid x θ (10/27) ε z m) (b : Hybrid x θ (10/27) ε z n)
    (sq : Squarefree (m.lcm n)) (lg : x^((1:ℝ)/2) < (m.lcm n:ℝ))
    (D : Box) (nn : ∀ i, 0 ≤ D i) (one : Scheme17HB.mass D univ = 1)
    (trunc : ∀ i : Index, 4 ≤ i.val → D i ≤ 13/50) (fail : ¬ passes D θ (10/27)) :
    Triple D ((1-3*θ/2)/6) ∧
    ∃ u ⊆ smooth z (m.lcm n), ∃ v : ℕ, m.lcm n = (∏ p ∈ u, p)*v ∧
      x^(θ-1/2) ≤ ((∏ p ∈ u, p : ℕ):ℝ) ∧
      ((∏ p ∈ u, p : ℕ):ℝ) ≤ x^(θ-1/2+η) ∧ (v:ℝ) ≤ x^((1:ℝ)/2) := by
  have t : 13/25 ≤ θ ∧ θ ≤ 3/5 := by rcases level with rfl|rfl|rfl|rfl <;> norm_num
  exact ⟨failed_box_partition D nn one trunc t.1 t.2 fail,
    hybrid_smooth_band hx (by linarith [t.1]) t.2 ep ηp hz a b sq lg⟩

def WeilInput (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ a b : ZMod p, a ≠ 0 ∨ b ≠ 0 → ‖kl a b‖ ≤ 2*Real.sqrt p

theorem shifted_of_Weil {p : ℕ} [Fact p.Prime] (w : WeilInput p) (a c z : ZMod p)
    (d : (ZMod p)ˣ) (nd : a ≠ c*(↑d:ZMod p) ∨ z ≠ 0) :
    ‖∑ b, kl a b * starRingEnd ℂ (kl c ((↑d:ZMod p)*b+z))‖ ≤
      (p:ℝ) * (2*Real.sqrt p) := by
  rw [kl_correlation,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply w
  exact nd.imp sub_ne_zero.mpr (fun h => mul_ne_zero (neg_ne_zero.mpr h) (d⁻¹).ne_zero)

end
end Erdos287.Scheme18Triple
