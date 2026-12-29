import Erdos287.Scheme18PoissonAP
import Erdos287.Scheme17PruneSupport

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory Scheme17Prune
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000

def root (a : ℤ) (Q d : ℕ) : ℤ := (d:ℤ)*Nat.gcdA d Q*a
def divs (P : Finset ℕ) (m : ℤ) := P.filter fun p => p ∣ m.natAbs
def retained (P : Finset ℕ) (u : ℕ) := P.powerset.filter fun t => t.card ≤ u
def fac (t : Finset ℕ) := ∏ p ∈ t, p

theorem progression_finite (Φ : ℝ → ℂ) (M : ℝ) (a : ℤ) (Q : ℕ)
    (I : Finset ℤ) (support : ∀ m : ℤ, m ∉ I → Φ ((m:ℝ)/M) = 0) :
    progression Φ M a Q =
    ∑ m ∈ I, if m ≡ a [ZMOD (Q:ℤ)] then Φ ((m:ℝ)/M) else 0 := by
  let g (m : ℤ) := if m ≡ a [ZMOD (Q:ℤ)] then Φ ((m:ℝ)/M) else 0
  have e : (∑' m, g m) = ∑ m ∈ I, g m :=
    tsum_eq_sum fun m hm => by simp [g,support m hm]
  apply Eq.trans _ e
  let q : {m : ℤ // m ≡ a [ZMOD (Q:ℤ)]} → ℤ := Subtype.val
  have sub : Function.support g ⊆ Set.range q := by
    intro m h
    by_cases b : m ≡ a [ZMOD (Q:ℤ)]
    · exact ⟨⟨m,b⟩,rfl⟩
    exact False.elim (h (if_neg b))
  refine Eq.trans ?_ ((show Function.Injective q from Subtype.val_injective).tsum_eq sub)
  exact tsum_congr fun m => (if_pos m.property).symm

variable {P t : Finset ℕ} {Q : ℕ}

theorem fac_dvd (pr : ∀ p ∈ P, Nat.Prime p) (sub : t ⊆ P) (m : ℤ) :
    (fac t : ℤ) ∣ m ↔ t ⊆ divs P m := by
  rw [Int.natCast_dvd]
  constructor
  · intro h p hp
    exact mem_filter.mpr ⟨sub hp,(dvd_prod_of_mem (fun p : ℕ => p) hp).trans h⟩
  · intro h
    by_cases z : m.natAbs = 0
    · rw [z]; exact dvd_zero _
    have w : t ⊆ m.natAbs.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨pr p (sub hp),(mem_filter.mp (h hp)).2,z⟩
    exact (prod_dvd_prod_of_subset _ _ _ w).trans (Nat.prod_primeFactors_dvd _)

theorem root_iff (pr : ∀ p ∈ P, Nat.Prime p) (co : ∀ p ∈ P, p.Coprime Q)
    (sub : t ⊆ P) (m a : ℤ) :
    m ≡ root a Q (fac t) [ZMOD ((Q*fac t:ℕ):ℤ)] ↔
      m ≡ a [ZMOD (Q:ℤ)] ∧ t ⊆ divs P m := by
  have c : (fac t).Coprime Q := Nat.Coprime.prod_left fun p hp => co p (sub hp)
  have ca : root a Q (fac t) ≡ a [ZMOD (Q:ℤ)] := by
    have e := (Int.gcd_a_modEq (fac t) Q).mul_right a
    rwa [c.gcd_eq_one,Nat.cast_one,one_mul] at e
  have cb : root a Q (fac t) ≡ 0 [ZMOD (fac t:ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul (by simpa using c.symm),
    ←fac_dvd pr sub,← Int.modEq_zero_iff_dvd]
  exact ⟨fun ⟨x,y⟩ => ⟨x.trans ca,y.trans cb⟩,fun ⟨x,y⟩ => ⟨x.trans ca.symm,y.trans cb.symm⟩⟩

end
end Erdos287.Scheme18Poisson

