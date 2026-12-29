import Erdos287GapTheory.DoubleMarginal
import Erdos287GapTheory.FoldedDiagonal

namespace Erdos287GapTheory.AffineSieve.Transfer
open Finset Maynard.Cube
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def boxSum (P : ℕ) (R L : ℝ) (f : Point ι→ℝ) :=
  ∑ r∈atomBox ι P R, f (logPoint R r) * ∏ i, ((r i).totient:ℝ)⁻¹/L

theorem box_as_atomic (n P : ℕ) (R L : ℝ) (f : V n→ℝ) :
    boxSum P R L f = atomicProduct n (fun a : sieveAtoms P R => (a.val.totient:ℝ)⁻¹/L)
       (fun a => Real.log a.val/Real.log R) f := by
  symm
  unfold atomicProduct boxSum
  apply sum_bij (fun a _ i => (a i).val)
  · intro a _; exact Fintype.mem_piFinset.mpr fun i => (a i).property
  · intro a _ b _ he; exact funext fun i => Subtype.ext (congrFun he i)
  · intro r hr; exact ⟨fun i => ⟨r i,Fintype.mem_piFinset.mp hr i⟩,mem_univ _,rfl⟩
  · intro a _; exact mul_comm _ _

theorem box_scale (P : ℕ) (R G L : ℝ) (hG : G≠0) (f : Point ι→ℝ) :
    boxSum P R L f=(G/L)^Fintype.card ι * boxSum P R G f := by
  unfold boxSum; rw [mul_sum]
  apply sum_congr rfl; intro r _
  rw [prod_div_distrib,prod_div_distrib,prod_const,prod_const,card_univ,div_pow]
  field_simp [hG]

set_option maxRecDepth 16000 in
theorem option_box (m : Fin 400) (P : ℕ) (R L : ℝ) :
    boxSum P R L (marginalProduct m)=boxSum P R L (doubleTest m) := by
  unfold boxSum
  let g : (Option (Fin 400)→ℕ)→(Fin 401→ℕ) := fun b => Fin.cons (α:=fun _ => ℕ) (b none) (b ∘ some)
  apply sum_bij (fun b _ => g b)
  · intro b hb; apply Fintype.mem_piFinset.mpr; intro i
    exact Fin.cases (Fintype.mem_piFinset.mp hb none) (fun j => Fintype.mem_piFinset.mp hb (some j)) i
  · intro a _ b _ he; funext j
    cases j with
    | none => exact congrFun he 0
    | some i => exact congrFun he i.succ
  · intro r hr
    let b := fun o : Option (Fin 400) => o.elim (r 0) (Fin.tail r)
    have hb : b∈atomBox (Option (Fin 400)) P R := by
      apply Fintype.mem_piFinset.mpr; intro j
      cases j with
      | none => exact Fintype.mem_piFinset.mp hr 0
      | some i => exact Fintype.mem_piFinset.mp hr i.succ
    refine ⟨b,hb,?_⟩; funext i; exact Fin.cases rfl (fun _ => rfl) i
  · intro b _
    apply congrArg₂ (·*·)
    · unfold marginalProduct phiJ doubleTest
      apply congrArg₂ (·*·)
      · rfl
      · apply congrArg testF
        funext i
        by_cases h : i=m <;> simp [logPoint,pulled,g,secondSlot,h,Function.update_of_ne,Fin.tail]
    · rw [Fintype.prod_option,Fin.prod_univ_succ]; rfl

theorem ordinary_abel :
    ∃ C : ℝ, 0≤C ∧ ∀ {P : ℕ}, 0<P → ∀ {R : ℝ}, 1<R →
      let L := residueDensity P*Real.log R
      let v := fun a : sieveAtoms P R => (a.val.totient:ℝ)⁻¹/L
      |boxSum P R L (phiI (ι:=Fin 400))-realI| ≤
        (∑ j∈range 400,(∑ a,v a)^j)*(((2+Real.log P)*Real.exp 4)*(1+Real.log P)^2/Real.log R*C) := by
  obtain ⟨C,hC,H⟩ := full_sieve_transfer 400 _ (contDiff_phiI (ι:=Fin 400))
  refine ⟨C,hC,?_⟩
  intro P hP R hR L v
  rw [box_as_atomic 400]
  exact H hP hR

theorem marginal_abel (m : Fin 400) :
    ∃ C : ℝ, 0≤C ∧ ∀ {P : ℕ}, 0<P → ∀ {R : ℝ}, 1<R →
      let L := residueDensity P*Real.log R
      let v := fun a : sieveAtoms P R => (a.val.totient:ℝ)⁻¹/L
      |boxSum P R L (marginalProduct m)-realJ m| ≤
        (∑ j∈range 401,(∑ a,v a)^j)*(((2+Real.log P)*Real.exp 4)*(1+Real.log P)^2/Real.log R*C) := by
  simpa only [option_box,box_as_atomic,double_cube_J] using full_sieve_transfer 401 _ (contDiff_doubleTest m)
end
end Erdos287GapTheory.AffineSieve.Transfer
