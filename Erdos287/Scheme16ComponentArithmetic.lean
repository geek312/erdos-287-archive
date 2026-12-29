import Erdos287.Scheme16ComponentSites
import Erdos287.Scheme15PinEntropy

namespace Erdos287.Scheme16Component
open Finset Scheme14Cycles Scheme15Pin

theorem arithmetic_propagated_obstruction {E P : Type*} [DecidableEq E] [DecidableEq P]
    {t M L : ℕ} {prime : P → ℕ} {rows : E → Finset P} {site : E → P → ℕ}
    {pins : P → Finset ℕ}
    (ht : 0 < t) (small : t^2 < M)
    (hp : ∀ p, (prime p).Prime) (forced : ∀ p, ∀ j ∈ pins p, EntropyPin M t (prime p) j)
    (edges : ArithmeticEdges M prime rows site)
    (lo : ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → L < A.min' h.nonempty)
    (n : ℕ) (D F : Finset E) (bs : P → Finset (Finset E)) (cost : P → Finset E → ℚ)
    (w : E → ℚ) (nonneg : ∀ e ∈ F, 0 ≤ w e)
    (covers : ∀ p ∈ F.biUnion rows,
      Fractional rows site (propagate rows site D
        (prune (fun p => arithOptions L M (prime p)) pins) n) F p w (bs p) (cost p))
    (deficit : (∑ p ∈ F.biUnion rows, ∑ B ∈ bs p, cost p B) < ∑ e ∈ F, w e) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,h,hm⟩
  exact propagated_obstruction n F bs cost w nonneg covers deficit
    (arithmetic_realization h hm (lo A h hm) ht small hp forced edges)

end Erdos287.Scheme16Component
