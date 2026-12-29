import verification.Scheme13DyadicRoot
import verification.Scheme13FactorApplication

/-! All slopes, fixed moduli and shifts are explicit in the remaining
input. The asymptotic threshold may depend on the fixed data. -/
namespace Erdos287.Scheme13EndpointAssumption
open Finset Filter Erdos287GapTheory.AffineSieve Scheme11Grouped
open Scheme13System Scheme13ContractedBridge Scheme13FactorApplication Scheme13DyadicRoot
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {G m K k r : ℕ} {A : Fin G × Fin m → ℕ} {β α : ℝ}

/-- A dyadic split-root estimate for fixed systems of K slopes.
The presieve P only enters the discrepancy through F = A none * P. -/
def Distribution (K : ℕ) (β α : ℝ) : Prop :=
  ∀ (k : ℕ), K = k + 2 → ∀ (B : Sites (Fin k) → ℕ) (P : ℕ),
    System B P → 2 ≤ B none * P → (∀ x, B x ≤ B none * P) →
    Estimate B none (some none) P β α

theorem seed_large (A : Fin G × Fin m → ℕ) (D : ℕ) :
    (∑ i, A i) ≤ preMod (modulusSeed A) (D+1) := by
  let P := preMod (modulusSeed A) (D+1)
  have hp : 0 < P := Scheme13Limits.sieve_pos _ (D,0)
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (show P+1 ≠ 1 by omega)
  have hl := Nat.le_of_dvd (by omega : 0 < P+1) dv
  by_contra! lt
  have b : p ≤ ∑ i, A i := by change P < _ at lt; omega
  have hd : p ∣ P := prime_dvd_preMod pr (Nat.factorial_pos _).ne'
    (Or.inl (Nat.dvd_factorial pr.pos b))
  exact pr.not_dvd_one (by simpa using Nat.dvd_sub dv hd)

theorem system_range (size : 2 ≤ G*m) (pos : ∀ x, 0 < A x)
    (e : Sites (Fin k) ≃ Fin G × Fin m) (D : ℕ) :
    let F := (A ∘ e) none * preMod (modulusSeed A) (D+1)
    2 ≤ F ∧ ∀ x, (A ∘ e) x ≤ F := by
  intro F
  have b : (∑ i, A i) ≤ F :=
    (seed_large A D).trans (Nat.le_mul_of_pos_left _ (pos _))
  constructor
  · refine le_trans ?_ b
    have h : ∑ _x : Fin G × Fin m, (1:ℕ) ≤ ∑ i, A i :=
      sum_le_sum fun i _ => pos i
    simpa using size.trans (show G*m ≤ ∑ i, A i by simpa using h)
  · intro x
    exact (single_le_sum (f:=A) (fun _ _ => Nat.zero_le _) (mem_univ (e x))).trans b

theorem layout (size : 2 ≤ G*m) (pos : ∀ x, 0 < A x) (inj : Function.Injective A)
    (ha : α ≤ 1) (h : Distribution (G*m) β α) (r : ℕ) :
    OnLayout A β α r := by
  intro k hk g i j ne D
  let u := indexing hk
  let e := markedOrder u g ne
  let B := (A ∘ u) ∘ e
  let P := preMod (modulusSeed A) (D+1)
  have sys : System B P := system_comp (system_comp (system pos inj (D+1)) u) e
  have z := system_range size pos (e.trans u) D
  exact to_estimate sys ha (h k hk B P sys z.1 z.2) _

theorem finite_twenty_six_of_dyadic_distribution
    (h : Distribution (26*2^16000000) (27/50) (1/1600)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply finite_aligned
  exact layout (Scheme13GroupFiniteness.size (r:=16000000) rfl (by decide))
    (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _) (by norm_num) h _

end
end Erdos287.Scheme13EndpointAssumption
