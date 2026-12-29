import Erdos287.Scheme18PoissonSieve

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory Scheme17Prune
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000

variable {Φ : ℝ → ℂ} {P : Finset ℕ} {Q H k : ℕ} {M : ℝ}


def cutWeight (R : Finset ℕ) (u : ℕ) : ℝ := ∑ t ∈ retained R u, (-1:ℝ)^t.card
def roughWeight (R : Finset ℕ) : ℝ := if R = ∅ then 1 else 0
def sieve (Φ : ℝ → ℂ) (M : ℝ) (a : ℤ) (Q : ℕ) (P : Finset ℕ) (I : Finset ℤ) :=
  ∑ m ∈ I, if m ≡ a [ZMOD (Q:ℤ)] then
    (roughWeight (divs P m):ℂ)*Φ ((m:ℝ)/M) else 0

def ieCost (Φ : ℝ → ℂ) (M : ℝ) (a : ℤ) (Q : ℕ) (P : Finset ℕ) (I : Finset ℤ) (u : ℕ) :=
  ∑ m ∈ I, if m ≡ a [ZMOD (Q:ℤ)] then
    (3:ℝ)^(divs P m).card/2^u * ‖Φ ((m:ℝ)/M)‖ else 0

def sift (P : Finset ℕ) (u : ℕ) (F : Finset ℕ → ℂ) :=
  ∑ t ∈ retained P u, (-1:ℂ)^t.card * F t

theorem cut_eval (P : Finset ℕ) (u : ℕ) (m : ℤ) (z : ℂ) :
    sift P u (fun t => if t ⊆ divs P m then z else 0) = (cutWeight (divs P m) u : ℂ)*z := by
  have sub : divs P m ⊆ P := filter_subset _ _
  have eq : (retained P u).filter (fun t => t ⊆ divs P m) = retained (divs P m) u := by
    ext t
    simp only [retained,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩
  unfold cutWeight sift
  rw [←eq]
  push_cast
  rw [sum_mul,sum_filter]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem sieve_ie (pr : ∀ p ∈ P, Nat.Prime p) (co : ∀ p ∈ P, p.Coprime Q)
    (a : ℤ) (I : Finset ℤ) (support : ∀ m : ℤ, m ∉ I → Φ ((m:ℝ)/M) = 0) (u : ℕ) :
    ‖sieve Φ M a Q P I -
      sift P u (fun t => progression Φ M (root a Q (fac t)) (Q*fac t))‖ ≤
      ieCost Φ M a Q P I u := by
  unfold sift
  simp_rw [progression_finite Φ M _ _ I support,mul_sum]
  rw [sum_comm,sieve,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro m _
  have e : (∑ t ∈ retained P u, (-1:ℂ)^t.card *
      (if m ≡ root a Q (fac t) [ZMOD ((Q*fac t:ℕ):ℤ)] then Φ ((m:ℝ)/M) else 0)) =
      if m ≡ a [ZMOD (Q:ℤ)] then (cutWeight (divs P m) u:ℂ)*Φ ((m:ℝ)/M) else 0 := by
    by_cases h : m ≡ a [ZMOD (Q:ℤ)]
    · rw [if_pos h,←cut_eval]
      apply sum_congr rfl
      intro t ht
      simp only [root_iff pr co (mem_powerset.mp (mem_filter.mp ht).1) m a];simp [h]
    · rw [if_neg h]
      exact sum_eq_zero fun t ht => by
        simp only [root_iff pr co (mem_powerset.mp (mem_filter.mp ht).1) m a];simp [h]
  rw [e]
  split
  · rw [←sub_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (roughness_truncation (divs P m) u) (norm_nonneg _)
  · simp

end
end Erdos287.Scheme18Poisson

