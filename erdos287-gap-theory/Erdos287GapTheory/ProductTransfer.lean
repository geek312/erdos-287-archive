import Erdos287GapTheory.CubeMoments

namespace Erdos287GapTheory.AffineSieve.Transfer
open Finset MeasureTheory
noncomputable section
open Maynard.Cube
variable {α : Type*} [Fintype α]

def coordinates : (n : ℕ) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (coordinates n).map Fin.succ

private theorem coordinate_list (n : ℕ) : (coordinates n).Nodup ∧ (coordinates n).length=n := by
  induction n with
  | zero => simp [coordinates]
  | succ n ih =>
    refine ⟨List.nodup_cons.mpr ⟨?_,ih.1.map (Fin.succ_injective n)⟩,by simp [coordinates,ih.2]⟩
    simp

private theorem lift_integrate {n : ℕ} (js : List (Fin n)) (f : V (n+1)→ℝ) (t : ℝ) (x : V n) :
    (js.map Fin.succ).foldr integrate f (Fin.cons t x) =
      js.foldr integrate (fun y => f (Fin.cons t y)) x := by
  induction js generalizing x with
  | nil => rfl
  | cons i js ih =>
    simp only [List.map_cons,List.foldr_cons,integrate,← Fin.cons_update]
    simp_rw [ih]

private theorem lift_disk {n : ℕ} (w z : α→ℝ) (js : List (Fin n)) (f : V (n+1)→ℝ) (t : ℝ) (x : V n) :
    (js.map Fin.succ).foldr (disk w z) f (Fin.cons t x) =
      js.foldr (disk w z) (fun y => f (Fin.cons t y)) x := by
  induction js generalizing x with
  | nil => rfl
  | cons i js ih =>
    simp only [List.map_cons,List.foldr_cons,disk,← Fin.cons_update]
    simp_rw [ih]

theorem full_volume (n : ℕ) (f : V n→ℝ) (hf : Continuous f) (x : V n) :
    (coordinates n).foldr integrate f x=mean f := by
  induction n with
  | zero =>
    have h : f=fun _ => f x := funext fun a => congrArg f (Subsingleton.elim a x)
    conv_rhs => rw [h]
    simp [mean,coordinates,Real.volume_Icc_pi,Measure.real]
  | succ n ih =>
    rw [split_coordinate (0:Fin (n+1)) hf]
    simp only [coordinates,List.foldr_cons,integrate,Fin.insertNth_zero,cast_eq]
    have h (t : ℝ) : Function.update x 0 t=Fin.cons t (Fin.tail x) := by
      rw [← Fin.update_cons_zero,Fin.cons_self_tail]
    simp_rw [h,lift_integrate]
    apply intervalIntegral.integral_congr; intro t _
    exact ih _ (hf.comp (continuous_const.finCons continuous_id)) _

def atomicProduct (n : ℕ) (w z : α→ℝ) (f : V n→ℝ) :=
  ∑ a : Fin n→α, (∏ i,w (a i))*f (fun i => z (a i))

theorem full_atomic (n : ℕ) (w z : α→ℝ) (f : V n→ℝ) (x : V n) :
    (coordinates n).foldr (disk w z) f x=atomicProduct n w z f := by
  induction n with
  | zero => simp [coordinates,atomicProduct]; exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [coordinates,List.foldr_cons,disk]
    have h (t : ℝ) : Function.update x 0 t=Fin.cons t (Fin.tail x) := by
      rw [← Fin.update_cons_zero,Fin.cons_self_tail]
    simp_rw [h,lift_disk,ih]
    unfold atomicProduct
    let E := Fin.consEquiv (fun _ : Fin (n+1) => α)
    rw [← E.sum_comp (fun a => (∏ i,w (a i))*f (fun i => z (a i))),Fintype.sum_prod_type]
    apply sum_congr rfl; intro a _
    rw [mul_sum]; apply sum_congr rfl; intro b _
    rw [Fin.prod_univ_succ]
    simp only [E,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
    rw [mul_assoc]; congr 2
    apply congrArg f; funext i; exact Fin.cases rfl (fun _ => rfl) i

/-- The product of the actual normalized sieve measures compared directly
with Lebesgue volume on the full cube, in arbitrary finite dimension. -/
theorem full_sieve_transfer (n : ℕ) (f : V n→ℝ) (hf : ContDiff ℝ 1 f) :
    ∃ C : ℝ, 0≤C ∧ ∀ {P : ℕ}, 0<P → ∀ {R : ℝ}, 1<R →
      let z := fun a : sieveAtoms P R => Real.log a.val/Real.log R
      let w := fun a : sieveAtoms P R => (a.val.totient:ℝ)⁻¹/(residueDensity P*Real.log R)
      |atomicProduct n w z f - mean f| ≤ (∑ j∈range n,(∑ a,w a)^j)*
        (((2+Real.log P)*Real.exp 4)*(1+Real.log P)^2/Real.log R*C) := by
  obtain ⟨C,hC,h⟩ := sieve_tensor hf
  refine ⟨C,hC,?_⟩
  intro P hP R hR z w
  have H := h hP hR (coordinates n) (coordinate_list n).1 (fun _ => 0)
    (fun _ => ⟨le_rfl,zero_le_one⟩)
  rw [full_atomic,full_volume _ _ hf.continuous,(coordinate_list n).2] at H
  exact H
end
end Erdos287GapTheory.AffineSieve.Transfer
