import Erdos287.Scheme18SparseDegree
import Erdos287.Scheme7Construction

namespace Erdos287.Scheme18Sparse
open Finset Scheme5 Scheme11GroupLimits Scheme14Retention
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
variable {G m d : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    {A : Fin G × Fin m → ℕ} {μ β a C : ℝ}

variable {E : Finset (Edge G m)} {Δ : ℕ}

open private translate from Erdos287.Scheme7Construction

def gap (x : Fin G × Fin m → ℕ) (e : Edge G m) := x e.2 - x e.1
def Compatible (E : Finset (Edge G m)) (x : Fin G × Fin m → ℕ) :=
  ∀ i ∈ E, ∀ j ∈ E, x i.1 ≡ x j.1 [MOD Nat.gcd (gap x i) (gap x j)]

def geometric (E : Finset (Edge G m)) (v : Fin G × Fin m → ℕ) :=
  (∀ i, 0 < v i) ∧ ∀ e ∈ E, v e.1 < v e.2 ∧ gap v e ∣ v e.1

/-- A product only over the selected edges suffices for the translation.
Pairs outside E impose no congruences. -/
theorem translate_edges {x : Fin G × Fin m → ℕ} {H : ℕ}
    (order : ∀ e ∈ E, x e.1 < x e.2)
    (bound : ∀ i, x i ≤ H) (comp : Compatible E x) :
    ∃ c : ℕ, 0 < c ∧ c ≤ H^E.card ∧ geometric E (fun i => x i + c) ∧
      ∀ i, x i + c ≤ H + H^E.card := by
  obtain ⟨c,cp,cb,div⟩ := translate E (fun e => x e.1) (gap x)
    (fun i hi => Nat.sub_pos_of_lt (order i hi)) comp
  have ub : c ≤ H^E.card := cb.trans (prod_le_pow_card E (gap x) H
    (fun i _ => (Nat.sub_le _ _).trans (bound i.2)))
  refine ⟨c,cp,ub,⟨fun i => Nat.add_pos_right _ cp,fun i hi =>
    ⟨Nat.add_lt_add_right (order i hi) c,?_⟩⟩,fun i => Nat.add_le_add (bound i) ub⟩
  simpa only [gap,Nat.add_sub_add_right] using div i hi

def slopes (v : Fin G × Fin m → ℕ) (D : ℕ) (i : Fin G × Fin m) := D / v i

/-- The common denominator may be taken as a product over the sites. -/
theorem common_multiplier {v : Fin G × Fin m → ℕ} {H : ℕ}
    (pos : ∀ i, 0 < v i) (ub : ∀ i, v i ≤ H) :
    ∃ D : ℕ, 0 < D ∧ D ≤ H^(G*m) ∧ ∀ i, v i ∣ D := by
  refine ⟨∏ i, v i,prod_pos (fun i _ => pos i),?_,fun i => dvd_prod_of_mem v (mem_univ i)⟩
  simpa [Fintype.card_prod] using prod_le_pow_card univ v H (fun i _ => ub i)

theorem adjacent_multiples {v : Fin G × Fin m → ℕ} {D : ℕ}
    (geom : geometric E v) (multiple : ∀ i, v i ∣ D)
    {e : Edge G m} (he : e ∈ E) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ,
      k * (slopes v D e.1 * n + 1) + 1 = (k+1) * (slopes v D e.2 * n + 1) := by
  obtain ⟨lt,k,hk⟩ := geom.2 e he
  have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ geom.1 e.1)
  have hk' : v e.2 = gap v e * (k+1) := by
    rw [Nat.mul_succ,←hk]
    unfold gap
    omega
  have eq : k * slopes v D e.1 = (k+1)*slopes v D e.2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < gap v e from Nat.sub_pos_of_lt lt)
    rw [←Nat.mul_assoc,←hk,←Nat.mul_assoc,←hk']
    unfold slopes
    rw [Nat.mul_div_cancel' (multiple _),Nat.mul_div_cancel' (multiple _)]
  refine ⟨k,kp,fun n => ?_⟩
  rw [Nat.mul_add,Nat.mul_add (k+1),←Nat.mul_assoc,eq]
  ring

end
end Erdos287.Scheme18Sparse

