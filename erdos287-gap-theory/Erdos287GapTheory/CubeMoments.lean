import Erdos287GapTheory.SparseIntegral
import Erdos287GapTheory.SimplexTransfer

namespace Erdos287GapTheory.Maynard.Cube
open Finset MeasureTheory Set
open scoped Topology
noncomputable section

abbrev V (n : ℕ) := Fin n→ℝ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def mean {n : ℕ} (f : V n→E) := ∫ x in Set.Icc (0:V n) 1,f x

set_option backward.isDefEq.respectTransparency.types false in
theorem split_coordinate {n : ℕ} (i : Fin (n+1)) {f : V (n+1)→E} (hf : Continuous f) :
    mean f = ∫ t in (0:ℝ)..1,mean (fun x : V n => f (i.insertNth t x)) := by
  let e : ℝ × V n ≃ᵐ V (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  have he : e ⁻¹' Set.Icc (0:V (n+1)) 1 = Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:V n) 1 :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  rw [mean,← hem.map_eq,setIntegral_map_equiv,he,Measure.volume_eq_prod,setIntegral_prod,
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  · rfl
  · have H := hf.integrableOn_Icc (μ:=volume) (a:=(0:V (n+1))) (b:=1)
    rwa [← hem.integrableOn_comp_preimage e.measurableEmbedding,he] at H

def basis {n : ℕ} (a b : ℕ) (u : ℝ) (x : V n) : ℂ :=
  ((max (u-∑ i,x i) 0:ℝ):ℂ)^a * ((∑ i,(x i)^2:ℝ):ℂ)^b

theorem continuous_basis {n : ℕ} (a b : ℕ) :
    Continuous (fun z : ℝ×V n => basis a b z.1 z.2) := by unfold basis; fun_prop

theorem mean_continuous {n : ℕ} (a b : ℕ) : Continuous (fun u : ℝ => mean (basis (n:=n) a b u)) :=
  continuous_parametric_integral_of_continuous (f:=fun u x => basis a b u x) (continuous_basis a b) isCompact_Icc

theorem mean_nonpos {n a : ℕ} (ha : a≠0) (b : ℕ) {u : ℝ} (hu : u≤0) :
    mean (basis (n:=n) a b u)=0 := by
  unfold mean
  calc
    _ = ∫ _x in Set.Icc (0:V n) 1,(0:ℂ) := ?_
    _ = 0 := by simp
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have H : u - ∑ i,x i ≤ 0 := sub_nonpos.mpr (hu.trans (sum_nonneg (fun i _ => hx.1 i)))
  simp [basis,max_eq_right H,ha]

private theorem slice {n : ℕ} (a b : ℕ) (u t : ℝ) :
    mean (fun x : V n => basis a b u (Fin.cons t x)) =
      ∑ j∈range (b+1), ((b.choose j:ℂ)*(t:ℂ)^(2*j))*mean (basis (n:=n) a (b-j) (u-t)) := by
  let c := fun j => (b.choose j:ℂ)*(t:ℂ)^(2*j)
  have split (x : V n) : basis a b u (Fin.cons t x) =
      ∑ j∈range (b+1),c j*basis a (b-j) (u-t) x := by
    unfold basis
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← sub_sub,Complex.ofReal_add,Complex.ofReal_pow]
    rw [add_pow,mul_sum]
    apply sum_congr rfl; intro j _
    dsimp [c]; rw [← pow_mul]; ring
  unfold mean; simp_rw [split]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,c]
  · intro j _
    exact ((continuous_basis a (b-j)).comp (continuous_const.prodMk continuous_id) |>.const_mul (c j)).integrableOn_Icc

/-- A clipped basis function on the full Lebesgue cube has exactly the
iterated simplex moment used by the rational certificate. -/
theorem basis_integral (n a b : ℕ) (ha : a≠0) {u : ℝ} (h0 : 0≤u) (h1 : u≤1) :
    mean (basis (n:=n) a b u)=powerMoment n a b u := by
  induction n generalizing b u with
  | zero =>
    by_cases hb : b=0 <;> simp [mean,basis,powerMoment,hb,max_eq_left h0,Real.volume_Icc_pi,Measure.real]
  | succ n ih =>
    have hc : Continuous (basis (n:=n+1) a b u) := (continuous_basis a b).comp (continuous_const.prodMk continuous_id)
    rw [split_coordinate (0:Fin (n+1)) hc]
    simp only [Fin.insertNth_zero,cast_eq,slice]
    let g := fun (j : ℕ) (x : ℝ) => ((b.choose j:ℂ)*(x:ℂ)^(2*j))*mean (basis (n:=n) a (b-j) (u-x))
    change (∫ x in (0:ℝ)..1, ∑ j∈range (b+1),g j x)=_
    have cg (j : ℕ) : Continuous (g j) := by
      dsimp only [g]
      apply Continuous.mul
      · fun_prop
      · exact (mean_continuous a (b-j)).comp (continuous_const.sub continuous_id)
    rw [intervalIntegral.integral_finsetSum (f:=g) (fun j _ => (cg j).intervalIntegrable _ _),powerMoment]
    apply sum_congr rfl; intro j _
    have tail : (∫ x in u..1,g j x)=0 := by
      rw [← intervalIntegral.integral_zero (a:=u) (b:=1) (E:=ℂ)]
      apply intervalIntegral.integral_congr
      intro x hx; rw [uIcc_of_le h1] at hx
      simp [g,mean_nonpos ha _ (sub_nonpos.mpr hx.1)]
    rw [← intervalIntegral.integral_add_adjacent_intervals ((cg j).intervalIntegrable (μ:=volume) 0 u)
      ((cg j).intervalIntegrable (μ:=volume) u 1),tail,add_zero,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x hx
    rw [uIcc_of_le h0] at hx
    dsimp only [g]; rw [ih (b-j) (sub_nonneg.mpr hx.2) (by linarith [hx.1] : u-x≤1)]
    ring

/-- A polynomial in the clipped slack and the sum of squares. -/
def poly (n : ℕ) (L : List Term) (x : V n) : ℂ :=
  (L.map fun t => (t.2.2:ℂ)*basis t.1 t.2.1 1 x).sum

theorem sparse_eval (n : ℕ) (x : V n) :
    (AffineSieve.Transfer.testF x:ℂ) = poly n Short.witness x := by
  let s := AffineSieve.Transfer.slack x
  by_cases hs : 0 ≤ s
  · rw [AffineSieve.Transfer.testF_inside x hs]
    unfold poly basis
    push_cast
    simp only [AffineSieve.Transfer.slack,AffineSieve.Transfer.squareSum, max_eq_left (show 0≤1-∑ i,x i from hs)]
    have cast_sum (l : List ℝ) : (l.sum:ℂ) = (l.map (fun t : ℝ => (t:ℂ))).sum := map_list_sum Complex.ofRealHom l
    rw [cast_sum]; simp [List.map_map,Function.comp_def,mul_assoc]
  · have h := le_of_not_ge hs
    rw [AffineSieve.Transfer.testF_outside x h,Complex.ofReal_zero]
    symm; unfold poly
    apply List.sum_eq_zero
    intro z hz; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    have hdeg := AffineSieve.Transfer.witness_degrees u hu
    simp [basis,max_eq_right (show 1-∑ i,x i≤0 from h),show u.1≠0 by omega]

theorem mean_list {τ : Type} (n : ℕ) (L : List τ) (f : τ→V n→ℂ) (hc : ∀ t,Continuous (f t)) :
    mean (fun x => (L.map fun t => f t x).sum) = (L.map fun t => mean (f t)).sum := by
  induction L with
  | nil => simp [mean]
  | cons t L ih =>
    have cont (l : List τ) : Continuous (fun x => (l.map fun t => f t x).sum) := by
      induction l with
      | nil => simpa using (continuous_const : Continuous (fun _ : V n => (0:ℂ)))
      | cons v l ht => exact (hc v).add ht
    simp only [List.map_cons,List.sum_cons]
    unfold mean at ih ⊢
    rw [integral_add (hc t).integrableOn_Icc (cont L).integrableOn_Icc,ih]

private theorem basis_mul {n : ℕ} (a b c d : ℕ) (x : V n) :
    basis a b 1 x*basis c d 1 x = basis (a+c) (b+d) 1 x := by simp [basis,pow_add]; ring

private theorem list_mul_sum {α : Type} (c : ℂ) (f : α→ℂ) (l : List α) :
    c*(l.map f).sum = (l.map fun t => c*f t).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simpa only [List.map_cons,List.sum_cons,mul_add,ih]
private theorem list_sum_mul {α : Type} (c : ℂ) (f : α→ℂ) (l : List α) :
    (l.map f).sum*c = (l.map fun t => f t*c).sum := by
  rw [mul_comm, list_mul_sum]; simp_rw [mul_comm c]

theorem poly_square (n : ℕ) (L : List Term) (h : ∀ t∈L,t.2.2≠0 → 0<t.1) :
    (n.factorial:ℂ)*mean (fun x => (poly n L x)^2) = analyticMass n L := by
  let g := fun (t u : Term) (x : V n) => ((t.2.2:ℂ)*(u.2.2:ℂ))*basis (t.1+u.1) (t.2.1+u.2.1) 1 x
  have cg (t u : Term) : Continuous (g t u) := ((continuous_basis _ _).comp (continuous_const.prodMk continuous_id)).const_mul _
  have cgL (t : Term) (l : List Term) : Continuous (fun x : V n => (l.map fun u => g t u x).sum) := by
    induction l with
    | nil => simpa using (continuous_const : Continuous (fun _ : V n => (0:ℂ)))
    | cons u l ih => exact (cg t u).add ih
  have ex (x : V n) : (poly n L x)^2 = (L.map fun t => (L.map fun u => g t u x).sum).sum := by
    unfold poly; rw [pow_two,list_sum_mul]
    simp only [List.map_map,Function.comp_def,list_mul_sum]
    congr 1; apply List.map_congr_left; intro t _
    congr 1; apply List.map_congr_left; intro u _
    dsimp [g]; rw [← basis_mul]; ring
  simp_rw [ex]
  rw [mean_list n L _ (fun t => cgL t L)]
  simp_rw [mean_list n L _ (cg _)]
  rw [list_mul_sum]; unfold analyticMass
  simp only [List.map_map,Function.comp_def,list_mul_sum]
  congr 1; apply List.map_congr_left; intro t ht
  congr 1; apply List.map_congr_left; intro u hu
  by_cases hz : t.2.2=0
  · simp [g,mean,hz]
  have deg : t.1+u.1≠0 := by have H := h t ht hz; omega
  dsimp only [g,mean]; rw [integral_const_mul]
  change (n.factorial:ℂ)*((t.2.2:ℂ)*u.2.2*mean (basis (n:=n) (t.1+u.1) (t.2.1+u.2.1) 1))=_
  rw [basis_integral _ _ _ deg zero_le_one le_rfl,Int.cast_mul]; ring

/-- The ordinary full-cube integral of the actual sparse witness, with
the factorial normalization of the checked rational certificate. -/
theorem sparse_cube_I :
    ((400:ℕ).factorial:ℂ)*mean (fun x : V 400 => (AffineSieve.Transfer.testF x:ℂ)^2) =
      (Short.normI:ℂ) := by
  simp_rw [sparse_eval]
  rw [poly_square,Short.sparse_integral_I]
  intro t ht _; have H := AffineSieve.Transfer.witness_degrees t ht; omega
end
end Erdos287GapTheory.Maynard.Cube
