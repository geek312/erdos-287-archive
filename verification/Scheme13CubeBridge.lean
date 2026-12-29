import verification.Scheme13BoxInner

/-! The box integrals coincide with the unit-cube integrals used
for the common divisor weight, also without permutation symmetry. -/
namespace Erdos287.Scheme13CubeBridge
open MeasureTheory Erdos287GapTheory.Maynard.Cube
open Erdos287GapTheory.AffineSieve.Transfer Scheme13BoxInner
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {n : ℕ} {δ : ℝ} {f g : V n → ℝ} {x : V n} {i j : Fin n}

def Thin (δ : ℝ) (f : V n → ℝ) :=
  ∀ x ∈ box n 1, ∀ i : Fin n, δ < x i → f x = 0

theorem test_thin (hf : Scheme13Models.Test f δ) : Thin δ f := by
  intro x hx i hi
  exact hf.vanishes _ (hi.le.trans (Finset.single_le_sum (f:=x)
    (fun j _ => hx.1 j) (Finset.mem_univ i)))

theorem within (hu : δ ≤ 1) : box n δ ⊆ box n 1 := fun _ hx =>
  ⟨hx.1,fun i => (hx.2 i).trans hu⟩

theorem update (hx : x ∈ box n 1) (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Function.update x i t ∈ box n 1 := by
  constructor
  · intro j
    by_cases e : j = i
    · simp [e,ht.1]
    · simpa only [Function.update_of_ne e] using hx.1 j
  · intro j
    by_cases e : j = i
    · simp [e,ht.2]
    · simpa only [Function.update_of_ne e] using hx.2 j

theorem inner (hu : δ ≤ 1) (h : Thin δ f) (g : V n → ℝ) :
    mean (fun x => f x*g x) = dot δ f g := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (within hu) ?_
  intro x hx
  by_cases e : ∃ i, δ < x i
  · obtain ⟨i,hi⟩ := e
    rw [h _ hx.1 i hi,zero_mul]
  · exact False.elim (hx.2 ⟨hx.1.1,fun i => le_of_not_gt (fun hi => e ⟨i,hi⟩)⟩)

theorem narrow (hu : δ ≤ 1) (hx : x ∈ box n 1)
    (h : ∀ y ∈ box n 1, δ < y i → f y = 0) : integrate i f x = op δ i f x := by
  rw [integrate,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Set.Icc_subset_Icc le_rfl hu)
  intro t ht
  have gt : δ < t := lt_of_not_ge fun ne => ht.2 ⟨ht.1.1,ne⟩
  exact h _ (update hx i ht.1) (by simpa using gt)

theorem once (hu : δ ≤ 1) (hx : x ∈ box n 1) (h : Thin δ f) :
    integrate i f x = op δ i f x := narrow hu hx fun y hy => h y hy i

theorem two (hu : δ ≤ 1) (hx : x ∈ box n 1) (h : Thin δ f) (ne : i ≠ j) :
    integrate i (integrate j f) x = op δ i (op δ j f) x := by
  have v : ∀ y ∈ box n 1, δ < y i → integrate j f y = 0 := by
    intro y hy yt
    unfold integrate
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    exact h _ (update hy j ht) i (by simpa [Function.update_of_ne ne] using yt)
  rw [narrow hu hx v]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    once hu (update hx i ⟨ht.1,ht.2.trans hu⟩) h

theorem single (hu : δ ≤ 1) (h : Thin δ f) (i : Fin n) :
    mean (fun x => f x*integrate i f x) = dot δ f (op δ i f) := by
  rw [inner hu h]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [once hu (within hu hx) h]

theorem pair (hu : δ ≤ 1) (h : Thin δ f) (hf : Continuous f) (ne : i ≠ j) :
    mean (fun x => f x*integrate i (integrate j f) x) = dot δ (op δ i f) (op δ j f) := by
  rw [adjoint i hf (op_cont _ hf),inner hu h]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [two hu (within hu hx) h ne]

open Scheme12DoubleBox Scheme13ScaledTest Scheme11Box
open private mean_first head_cont from Erdos287.Scheme13ScaledTest

theorem mass (hu : δ ≤ 1) (h : Thin δ f) :
    mean (squareTest f) = dot δ f f := by
  change mean (fun x => f x ^ 2) = _
  simpa only [pow_two] using inner hu h f

theorem write_two (x : V (n+2)) (t s : ℝ) :
    Function.update (Function.update x (Fin.succ 0) t) 0 s =
      front s (front t (Fin.tail (Fin.tail x))) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [front]
  | succ j =>
    cases j using Fin.cases with
    | zero => simp [front]
    | succ k =>
      rw [Function.update_of_ne (Fin.succ_ne_zero _),
        Function.update_of_ne (show k.succ.succ ≠ Fin.succ (0:Fin (n+1)) from fun e =>
          Fin.succ_ne_zero k (Fin.succ_injective _ e))]
      simp [front,Fin.tail]

theorem double_mean {f : V (n+2) → ℝ} (hf : ContDiff ℝ 1 f) :
    mean (paired f) = mean (fun x => f x * integrate (Fin.succ 0) (integrate 0 f) x) := by
  have t := (paired_smooth hf).continuous
  rw [mean_first t,mean_first (head_cont t)]
  congr 1
  funext x
  simp only [first,paired,front,Fin.cons_zero,Fin.tail_cons,integrate,write_two,
    intervalIntegral.integral_const_mul,mul_comm]

theorem original_pair {f : V (n+2) → ℝ} (hu : δ ≤ 1) (h : Thin δ f) (hf : ContDiff ℝ 1 f) :
    mean (paired f) = dot δ (op δ (Fin.succ 0) f) (op δ 0 f) := by
  rw [double_mean hf]
  exact pair hu h hf.continuous (Fin.succ_ne_zero _)


end
end Erdos287.Scheme13CubeBridge
