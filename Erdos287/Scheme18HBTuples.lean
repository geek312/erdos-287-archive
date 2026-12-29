import Erdos287.Scheme17PruneSupport
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

def prepend {k : ℕ} (u : ℕ) (v : Fin k → ℕ) : Fin (k+1) → ℕ :=
  Fin.cons u v

theorem prepend_inj {k u} : Function.Injective (@prepend k u) := by
  intro v w h
  funext i
  simpa only [prepend,Fin.cons_succ] using congrFun h i.succ

def factorizations : (k n : ℕ) → Finset (Fin k → ℕ)
  | 0,n => if n = 1 then {fun _ => 1} else ∅
  | k+1,n => n.divisorsAntidiagonal.biUnion
      (fun p => (factorizations k p.2).image (prepend p.1))

theorem fact_product {k n : ℕ} {v : Fin k → ℕ} (h : v ∈ factorizations k n) :
    ∏ i, v i = n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n=1
    · simp [hn]
    · simp [factorizations,hn] at h
  | succ k ih =>
    rw [factorizations] at h
    obtain ⟨p,hp,hs⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
    rw [Fin.prod_univ_succ]
    simp only [prepend,Fin.cons_zero,Fin.cons_succ,ih hw]
    exact (Nat.mem_divisorsAntidiagonal.mp hp).1

theorem fact_unique {k n : ℕ} (p q : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal)
    (hq : q ∈ n.divisorsAntidiagonal) (ne : p ≠ q) :
    Disjoint ((factorizations k p.2).image (prepend p.1))
      ((factorizations k q.2).image (prepend q.1)) := by
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  obtain ⟨y,_,hy⟩ := mem_image.mp hw
  have e : p.1 = q.1 := by
    simpa only [prepend,Fin.cons_zero] using congrFun hy.symm 0
  obtain ⟨m,u⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have p0 : 0 < p.1 := Nat.pos_of_mul_pos_right (m.symm ▸ Nat.pos_of_ne_zero u)
  apply ne
  apply Prod.ext e
  apply Nat.eq_of_mul_eq_mul_left p0
  exact m.trans (by rw [e]; exact (Nat.mem_divisorsAntidiagonal.mp hq).1.symm)

theorem tuple_sum {k : ℕ} (f : Fin k → ArithmeticFunction ℝ) (n : ℕ) :
    (∏ i, f i) n = ∑ v ∈ factorizations k n, ∏ i, f i (v i) := by
  induction k generalizing n with
  | zero => by_cases h : n = 1 <;> simp [factorizations,h]
  | succ k ih =>
    rw [Fin.prod_univ_succ,ArithmeticFunction.mul_apply,factorizations,sum_biUnion]
    · apply sum_congr rfl
      intro p _
      rw [ih, mul_sum, sum_image prepend_inj.injOn]
      apply sum_congr rfl
      intro v _
      rw [Fin.prod_univ_succ]
      simp only [prepend,Fin.cons_succ,Fin.cons_zero]
    · intro p hp q hq ne
      exact fact_unique _ _ hp hq ne

end
end Erdos287.Scheme18Witness

