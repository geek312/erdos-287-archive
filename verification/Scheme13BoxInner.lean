import verification.Scheme13CriticalDual

/-! Coordinate integral operators on a box of side δ. The change
of variables below adapts Cube.split_coordinate to this box, with
the distinguished variable integrated first. -/
namespace Erdos287.Scheme13BoxInner
open MeasureTheory Set Erdos287GapTheory.Maynard.Cube
open Erdos287GapTheory.AffineSieve.Transfer
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {δ : ℝ} {f g : V n → ℝ}

def box (n : ℕ) (δ : ℝ) := Set.Icc (0:V n) (fun _ => δ)

def dot (δ : ℝ) (f g : V n → ℝ) :=
  ∫ x in box n δ, f x * g x

def op (δ : ℝ) (i : Fin n) (f : V n → ℝ) (x : V n) :=
  ∫ t in Set.Icc (0:ℝ) δ, f (Function.update x i t)

theorem op_cont (i : Fin n) (hf : Continuous f) : Continuous (op δ i f) := by
  apply continuous_parametric_integral_of_continuous (f:=fun x t => f (Function.update x i t)) _ isCompact_Icc
  refine hf.comp (continuous_pi fun j => ?_)
  by_cases e : j = i
  · simp [e,continuous_snd]
  · simp [Function.update_of_ne e]; fun_prop

set_option backward.isDefEq.respectTransparency.types false in
theorem inner_slices (i : Fin (n+1)) {f : V (n+1) → ℝ} (hf : Continuous f) :
    (∫ x in box (n+1) δ, f x) =
      ∫ x in box n δ, ∫ t in Set.Icc (0:ℝ) δ, f (i.insertNth t x) := by
  let e : ℝ × V n ≃ᵐ V (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have he : e ⁻¹' box (n+1) δ = Set.Icc (0:ℝ) δ ×ˢ box n δ :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have H := hf.integrableOn_Icc (μ:=volume) (a:=(0:V (n+1))) (b:=fun _ => δ)
  change IntegrableOn f (box (n+1) δ) volume at H
  rw [← hem.integrableOn_comp_preimage e.measurableEmbedding,he,Measure.volume_eq_prod,
    IntegrableOn,← Measure.prod_restrict] at H
  rw [← hem.map_eq,setIntegral_map_equiv,he,Measure.volume_eq_prod,← Measure.prod_restrict,
    integral_prod_symm (fun z => f (e z)) H]
  rfl

theorem op_insert (i : Fin (n+1)) (f : V (n+1) → ℝ) (x : V n) (t : ℝ) :
    op δ i f (i.insertNth t x) = ∫ u in Set.Icc (0:ℝ) δ, f (i.insertNth u x) := by
  simp only [op,Fin.update_insertNth]

theorem adjoint (i : Fin n) (hf : Continuous f) (hg : Continuous g) :
    dot δ (op δ i f) g = dot δ f (op δ i g) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    unfold dot
    rw [inner_slices i (f:=fun x => op δ i f x * g x) ((op_cont i hf).mul hg),
      inner_slices i (f:=fun x => f x * op δ i g x) (hf.mul (op_cont i hg))]
    simp only [op_insert,integral_const_mul,integral_mul_const]

theorem twice (h : 0 ≤ δ) (i : Fin n) (f : V n → ℝ) :
    op δ i (op δ i f) = fun x => δ * op δ i f x := by
  ext x
  simp only [op,Function.update_idem]
  rw [setIntegral_const,Real.volume_real_Icc_of_le h,sub_zero,smul_eq_mul]

theorem pos (δ : ℝ) (f : V n → ℝ) : 0 ≤ dot δ f f :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem symm (δ : ℝ) (f g : V n → ℝ) : dot δ f g = dot δ g f := by
  simp only [dot,mul_comm]

theorem scale (c : ℝ) : dot δ f (fun x => c*g x) = c*dot δ f g := by
  unfold dot
  simp_rw [mul_left_comm _ c]
  rw [integral_const_mul]

theorem diagonal (hd : 0 ≤ δ) (i : Fin n) (hf : Continuous f) :
    dot δ (op δ i f) (op δ i f) = δ * dot δ f (op δ i f) := by
  rw [adjoint i hf (op_cont _ hf),twice hd,scale]

theorem integrable_pair (hf : Continuous f) (hg : Continuous g) :
    IntegrableOn (fun x => f x*g x) (box n δ) := (hf.mul hg).integrableOn_Icc

theorem add_dot {u : V n → ℝ} (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) :
    dot δ f (fun x => g x+u x) = dot δ f g + dot δ f u := by
  unfold dot
  simp only [mul_add]
  exact integral_add (integrable_pair hf hg) (integrable_pair hf hu)

theorem cauchy (hf : Continuous f) (hg : Continuous g) (hp : 0 < dot δ f f) :
    (dot δ f g)^2 ≤ dot δ f f * dot δ g g := by
  let c := -(dot δ f g / dot δ f f)
  have k : Continuous (fun x => c*f x) := continuous_const.mul hf
  have s := pos δ (fun x => g x+c*f x)
  rw [add_dot (f:=fun x => g x+c*f x) (hg.add k) hg k,scale,symm δ _ g,symm δ _ f,add_dot hg hg k,
    add_dot hf hg k,scale,scale,symm δ g f] at s
  dsimp [c] at s
  field_simp at s
  nlinarith

theorem dot_sum {ι : Type} [Fintype ι] {F : ι → V n → ℝ}
    (hf : Continuous f) (h : ∀ i, Continuous (F i)) :
    dot δ f (fun x => ∑ i, F i x) = ∑ i, dot δ f (F i) := by
  unfold dot
  simp only [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => integrable_pair hf (h i)


end
end Erdos287.Scheme13BoxInner
