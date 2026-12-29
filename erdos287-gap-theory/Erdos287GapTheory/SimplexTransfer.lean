import Erdos287GapTheory.SieveAbel
import Erdos287GapTheory.Certificates.SparseWitness
import Erdos287GapTheory.MaynardBridge

namespace Erdos287GapTheory.AffineSieve.Transfer
open Finset MeasureTheory
open scoped Topology
noncomputable section

variable {ι α : Type*} [DecidableEq ι] [Fintype α]
abbrev Point (ι : Type*) := ι → ℝ
def inCube (x : Point ι) := ∀ i, x i∈Set.Icc 0 1
def disk (w z : α→ℝ) (i : ι) (f : Point ι → ℝ) (x : Point ι) :=
  ∑ a, w a * f (Function.update x i (z a))
def integrate (i : ι) (f : Point ι → ℝ) (x : Point ι) :=
  ∫ t in (0:ℝ)..1, f (Function.update x i t)

private theorem continuous_update (i : ι) :
    Continuous (fun p : Point ι × ℝ => Function.update p.1 i p.2) := by
  apply continuous_pi; intro j
  by_cases h : j=i
  · subst j; simpa using (continuous_snd : Continuous (fun p : Point ι × ℝ => p.2))
  · simpa [Function.update_of_ne h,Function.comp_def] using
      ((continuous_apply j).comp (continuous_fst : Continuous (fun p : Point ι × ℝ => p.1)))

private theorem inCube_update {x : Point ι} (hx : inCube x) (i : ι) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    inCube (Function.update x i t) := by
  intro j; by_cases h : j=i
  · simpa [h] using ht
  · simpa [Function.update_of_ne h] using hx j

theorem continuous_disk (w z : α→ℝ) (i : ι) {f : Point ι → ℝ} (hf : Continuous f) :
    Continuous (disk w z i f) :=
  continuous_finsetSum _ (fun a _ => (hf.comp ((continuous_update i).comp
    (continuous_id.prodMk continuous_const))).const_mul (w a))

theorem continuous_integrate (i : ι) {f : Point ι → ℝ} (hf : Continuous f) :
    Continuous (integrate i f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun x t => f (Function.update x i t)) (hf.comp (continuous_update i)) 0 1

private theorem disk_comm (w z : α→ℝ) {i j : ι} (hne : i≠j) (f : Point ι→ℝ) :
    disk w z i (disk w z j f) = disk w z j (disk w z i f) := by
  funext x; simp only [disk,mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  rw [Function.update_comm hne]; ring

private theorem integrate_disk_comm (w z : α→ℝ) {i j : ι} (hne : i≠j)
    {f : Point ι→ℝ} (hf : Continuous f) :
    integrate i (disk w z j f) = disk w z j (integrate i f) := by
  funext x
  have ht (a : α) : Continuous (fun t : ℝ => f (Function.update (Function.update x j (z a)) i t)) :=
    hf.comp ((continuous_update i).comp (continuous_const.prodMk continuous_id))
  simp only [integrate,disk,Function.update_comm hne]
  rw [intervalIntegral.integral_finsetSum (fun a _ => ((ht a).const_mul (w a)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]

private theorem disk_error (w z : α→ℝ) (hw : ∀ a,0≤w a) (hz : ∀ a,z a∈Set.Icc 0 1)
    (i : ι) {f g : Point ι→ℝ} {E : ℝ} (h : ∀ x, inCube x → |f x-g x|≤E)
    (x : Point ι) (hx : inCube x) :
    |disk w z i f x - disk w z i g x| ≤ (∑ a,w a)*E := by
  simp only [disk,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [sum_mul]; apply sum_le_sum; intro a _
  rw [abs_mul,abs_of_nonneg (hw a)]
  exact mul_le_mul_of_nonneg_left (h _ (inCube_update hx i (hz a))) (hw a)

private theorem integrate_error {f g : Point ι→ℝ} (hf : Continuous f) (hg : Continuous g)
    (i : ι) {E : ℝ} (h : ∀ x, inCube x → |f x-g x|≤E) (x : Point ι) (hx : inCube x) :
    |integrate i f x-integrate i g x|≤E := by
  have hu : Continuous (fun t : ℝ => Function.update x i t) :=
    (continuous_update i).comp (continuous_const.prodMk continuous_id)
  unfold integrate
  have hfi : IntervalIntegrable (fun t => f (Function.update x i t)) volume 0 1 := (hf.comp hu).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun t => g (Function.update x i t)) volume 0 1 := (hg.comp hu).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hfi hgi]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun t => f (Function.update x i t)-g (Function.update x i t)) (C:=E) (by
      intro t ht; rw [Set.uIoc_of_le zero_le_one] at ht
      exact h _ (inCube_update hx i ⟨ht.1.le,ht.2⟩))
  simpa using H

private theorem disk_cont_list (w z : α→ℝ) (js : List ι) (f : Point ι→ℝ) (hf : Continuous f) :
    Continuous (js.foldr (disk w z) f) := by
  induction js with
  | nil => exact hf
  | cons i js ih => exact continuous_disk _ _ _ ih

private theorem integrate_cont_list (js : List ι) (f : Point ι→ℝ) (hf : Continuous f) :
    Continuous (js.foldr integrate f) := by
  induction js with
  | nil => exact hf
  | cons i js ih => exact continuous_integrate _ ih

private theorem one_swap (w z : α→ℝ) (hw : ∀ a,0≤w a) (hz : ∀ a,z a∈Set.Icc 0 1)
    (f : Point ι→ℝ) (hf : Continuous f) {E : ℝ}
    (h : ∀ i x, inCube x → |disk w z i f x-integrate i f x|≤E)
    (i : ι) (js : List ι) (hi : i∉js) (x : Point ι) (hx : inCube x) :
    |disk w z i (js.foldr (disk w z) f) x-integrate i (js.foldr (disk w z) f) x| ≤
      (∑ a,w a)^js.length*E := by
  induction js generalizing x with
  | nil => simpa using h i x hx
  | cons j js ih =>
    have hn : i≠j := fun e => hi (by simp [e])
    have ht : i∉js := fun he => hi (List.mem_cons_of_mem _ he)
    simp only [List.foldr_cons,List.length_cons,pow_succ']
    rw [disk_comm _ _ hn,integrate_disk_comm _ _ hn (disk_cont_list _ _ _ _ hf),mul_assoc]
    exact disk_error _ _ hw hz _ (fun y hy => ih ht y hy) x hx

/-- Replace the atomic measure by volume in each coordinate. The factor
in front of the one-dimensional discrepancy retains the actual atom mass. -/
theorem tensor_transfer (w z : α→ℝ) (hw : ∀ a,0≤w a) (hz : ∀ a,z a∈Set.Icc 0 1)
    (f : Point ι→ℝ) (hf : Continuous f) {E : ℝ}
    (h : ∀ i x, inCube x → |disk w z i f x-integrate i f x|≤E)
    (js : List ι) (hj : js.Nodup) (x : Point ι) (hx : inCube x) :
    |js.foldr (disk w z) f x-js.foldr integrate f x| ≤
      (∑ l∈range js.length, (∑ a,w a)^l)*E := by
  induction js generalizing x with
  | nil => simp
  | cons i js ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hj
    let g := js.foldr (disk w z) f
    let q := js.foldr integrate f
    have h1 := one_swap w z hw hz f hf h i js hi x hx
    have h2 := integrate_error (disk_cont_list w z js f hf) (integrate_cont_list js f hf) i
      (fun y hy => ih ht y hy) x hx
    simp only [List.foldr_cons,List.length_cons,sum_range_succ,add_mul]
    exact (abs_sub_le _ (integrate i g x) _).trans (by linarith)

def cubeClip (x : ℝ) := (max x 0)^3

theorem hasDerivAt_cubeClip (x : ℝ) : HasDerivAt cubeClip (3*(max x 0)^2) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · simp only [max_eq_right hx.le,zero_pow (by decide : 2≠0),mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [cubeClip,max_eq_right hy.le]
  · simp only [max_self,zero_pow (by decide : 2≠0),mul_zero]
    have hL : HasDerivWithinAt cubeClip 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem
        (fun y hy => by simp [cubeClip,max_eq_right (show y≤0 from hy)]) (by simp)
    have hp : HasDerivAt (fun x : ℝ => x^3) 0 0 := by convert! (hasDerivAt_pow 3 (0:ℝ)) using 1 <;> norm_num
    have hR : HasDerivWithinAt cubeClip 0 (Set.Ici 0) 0 :=
      hp.hasDerivWithinAt.congr_of_mem (fun y hy => by simp [cubeClip,max_eq_left (show 0≤y from hy)]) (by simp)
    simpa using hL.union hR
  · rw [max_eq_left hx.le]
    apply (show HasDerivAt (fun y : ℝ => y^3) (3*x^2) x by exact (by convert! (hasDerivAt_pow 3 x) using 1 <;> norm_num)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [cubeClip,max_eq_left hy.le]

theorem contDiff_cubeClip : ContDiff ℝ 1 cubeClip := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (hasDerivAt_cubeClip x).differentiableAt,?_⟩
  rw [show deriv cubeClip = (fun x : ℝ => 3*(max x 0)^2) from funext fun x => (hasDerivAt_cubeClip x).deriv]
  fun_prop

variable [Fintype ι]
def slack (x : Point ι) : ℝ := 1-∑ i,x i
def squareSum (x : Point ι) : ℝ := ∑ i,(x i)^2
def tailPoly (L : List Maynard.Term) (s z : ℝ) :=
  (L.map fun u => (u.2.2:ℝ)*s^(u.1-3)*z^u.2.1).sum
def testF (x : Point ι) := cubeClip (slack x)*tailPoly Maynard.Short.witness (slack x) (squareSum x)

theorem witness_degrees : ∀ u∈Maynard.Short.witness, 3≤u.1 := by decide
theorem testF_inside (x : Point ι) (hs : 0≤ slack x) : testF x =
    (Maynard.Short.witness.map fun u => (u.2.2:ℝ)*(slack x)^u.1*(squareSum x)^u.2.1).sum := by
  have aux (l : List Maynard.Term) (hl : ∀ u∈l, 3≤u.1) :
      (slack x)^3*tailPoly l (slack x) (squareSum x) =
      (l.map fun u => (u.2.2:ℝ)*(slack x)^u.1*(squareSum x)^u.2.1).sum := by
    induction l with
    | nil => simp [tailPoly]
    | cons u l ih =>
      have hh := hl u (by simp)
      have hu : (slack x)^u.1=(slack x)^3*(slack x)^(u.1-3) := by rw [← pow_add]; congr 1; omega
      simp only [tailPoly,List.map_cons,List.sum_cons,mul_add] at ih ⊢
      rw [ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)),hu]; ring
  simpa only [testF,cubeClip,max_eq_left hs] using aux _ witness_degrees

theorem testF_outside (x : Point ι) (hs : slack x≤0) : testF x=0 := by
  simp [testF,cubeClip,max_eq_right hs]

theorem testF_face (x : Point ι) (hx : inCube x) (i : ι) :
    testF (Function.update x i 1)=0 := by
  apply testF_outside
  unfold slack
  have h := inCube_update hx i (show (1:ℝ)∈Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have hh := single_le_sum (s:=univ) (f:=Function.update x i (1:ℝ)) (fun j _ => (h j).1) (mem_univ i)
  simpa using (sub_nonpos.mpr (show 1≤∑ j, Function.update x i 1 j by simpa using hh))

theorem contDiff_testF : ContDiff ℝ 1 (testF (ι:=ι)) := by
  have hs : ContDiff ℝ 1 (slack (ι:=ι)) := by unfold slack; fun_prop
  have hz : ContDiff ℝ 1 (squareSum (ι:=ι)) := by unfold squareSum; fun_prop
  have tail (l : List Maynard.Term) : ContDiff ℝ 1 (fun x : Point ι => tailPoly l (slack x) (squareSum x)) := by
    induction l with
    | nil => simpa [tailPoly] using (contDiff_const : ContDiff ℝ 1 (fun _ : Point ι => (0:ℝ)))
    | cons u l ih =>
      change ContDiff ℝ 1 (fun x : Point ι => (u.2.2:ℝ)* (slack x)^(u.1-3)*(squareSum x)^u.2.1+_)
      exact (((contDiff_const.mul (hs.pow _)).mul (hz.pow _)).add ih)
  exact (contDiff_cubeClip.comp hs).mul (tail _)

def phiI (x : Point ι) := (testF x)^2
def pulled {κ : Type*} (e : ι→κ) (x : Point κ) : Point ι := fun i => x (e i)
def phiJ {κ : Type*} (e₁ e₂ : ι→κ) (x : Point κ) := testF (pulled e₁ x)*testF (pulled e₂ x)

theorem contDiff_phiI : ContDiff ℝ 1 (phiI (ι:=ι)) := contDiff_testF.pow 2
theorem contDiff_phiJ {κ : Type*} [Fintype κ] (e₁ e₂ : ι→κ) :
    ContDiff ℝ 1 (phiJ e₁ e₂) := by
  have hc (e : ι→κ) : ContDiff ℝ 1 (pulled e) := contDiff_pi.mpr fun i => contDiff_apply _ _ _
  exact (contDiff_testF.comp (hc e₁)).mul (contDiff_testF.comp (hc e₂))

/-- The normalized comparison for an actual arithmetic measure. The same
constant works for all P,R; only the test function determines C. -/
theorem sieve_tensor {f : Point ι→ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ C : ℝ, 0≤C ∧ ∀ {P : ℕ}, 0<P → ∀ {R : ℝ}, 1<R →
      let z := fun a : sieveAtoms P R => Real.log a.val/Real.log R
      let w := fun a : sieveAtoms P R => (a.val.totient:ℝ)⁻¹/(residueDensity P*Real.log R)
      ∀ (js : List ι), js.Nodup → ∀ x, inCube x →
        |js.foldr (disk w z) f x-js.foldr integrate f x| ≤
        (∑ j∈range js.length, (∑ a,w a)^j)*
          (((2+Real.log P)*Real.exp 4)*(1+Real.log P)^2/Real.log R*C) := by
  let K := Set.pi Set.univ (fun _ : ι => Set.Icc (0:ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn (hf.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max B 0 + max L 0,add_nonneg (le_max_right _ _) (le_max_right _ _),?_⟩
  intro P hp R hR z w js hj x hx
  have hρ : 0<residueDensity P := div_pos (by exact_mod_cast Nat.totient_pos.mpr hp) (by exact_mod_cast hp)
  have hlog := Real.log_pos hR
  have E0 : 0≤((2+Real.log P)*Real.exp 4)*(1+Real.log P)^2/Real.log R := by
    have := Real.log_nonneg (show (1:ℝ)≤P by exact_mod_cast hp); positivity
  apply tensor_transfer w z (fun a => div_nonneg (by positivity) (mul_pos hρ hlog).le) _ f hf.continuous _ js hj x hx
  · intro a
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp a.property).1
    have hn : 1≤(a.val:ℝ) := by exact_mod_cast h₁
    exact ⟨div_nonneg (Real.log_nonneg hn) hlog.le, (div_le_one hlog).mpr
      (Real.log_le_log (by linarith) ((Nat.le_floor_iff (by linarith : 0≤R)).mp h₂))⟩
  · intro i v hv
    let F := fun t : ℝ => f (Function.update v i t)
    have hs : ContDiff ℝ 1 F := hf.comp (contDiff_update 1 v i)
    have bound (t : ℝ) (ht : t∈Set.Icc 0 1) : Function.update v i t ∈ K := fun j _ => inCube_update hv i ht j
    have derivative (t : ℝ) : deriv F t = fderiv ℝ f (Function.update v i t) (Pi.single i (1:ℝ)) :=
      ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update v i t)).deriv
    have hd (t : ℝ) (ht : t∈Set.Icc 0 1) : |deriv F t| ≤ max L 0 := by
      rw [derivative,← Real.norm_eq_abs]
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      simpa only [Pi.norm_single,norm_one,mul_one] using (hL _ (bound t ht)).trans (le_max_left L 0)
    have ha := sieve_abel hp hR F (deriv F) (fun t => (hs.differentiable (by norm_num) t).hasDerivAt)
      hs.continuous_deriv_one hd
    apply le_trans _ (mul_le_mul_of_nonneg_left (show |F 1|+max L 0≤ max B 0+max L 0 from
      add_le_add ((hB _ (bound 1 ⟨zero_le_one,le_rfl⟩)).trans (le_max_left B 0)) le_rfl) E0)
    unfold disk integrate
    dsimp only [w,z]
    rw [Finset.sum_coe_sort (sieveAtoms P R) (fun n : ℕ => (n.totient:ℝ)⁻¹/(residueDensity P*Real.log R) * f (Function.update v i (Real.log n/Real.log R)))]
    exact ha


/-- The two occurrences of the marginal variable are indexed by
`some m` and `none`. All other coordinates are shared. -/
def secondSlot (m i : ι) : Option ι := if i=m then none else some i
def marginalProduct (m : ι) : Point (Option ι) → ℝ :=
  phiJ some (secondSlot m)

theorem marginal_dimension : Fintype.card (Option (Fin 400)) = 401 := by simp
theorem contDiff_marginalProduct (m : ι) : ContDiff ℝ 1 (marginalProduct m) :=
  contDiff_phiJ _ _

theorem phiI_face (x : Point ι) (hx : inCube x) (i : ι) :
    phiI (Function.update x i 1)=0 := by simp [phiI,testF_face x hx i]

private theorem testF_at_one (x : Point ι) (hx : inCube x) (i : ι) (hi : x i=1) :
    testF x=0 := by simpa only [← hi,Function.update_eq_self] using testF_face x hx i

theorem marginalProduct_face (m : ι) (x : Point (Option ι)) (hx : inCube x) (j : Option ι) :
    marginalProduct m (Function.update x j 1)=0 := by
  let v := Function.update x j (1:ℝ)
  have hv : inCube v := inCube_update hx j ⟨zero_le_one,le_rfl⟩
  cases j with
  | none =>
    apply mul_eq_zero_of_right
    apply testF_at_one _ (fun i => hv (secondSlot m i)) m
    simp [secondSlot,pulled,v]
  | some i =>
    apply mul_eq_zero_of_left
    apply testF_at_one _ (fun t => hv (some t)) i
    simp [pulled,v]

/-- The two free integrals in the 401-dimensional integrand are the
square of exactly the same one-dimensional marginal. -/
theorem marginal_fubini (m : ι) (x : Point (Option ι)) :
    integrate (some m) (integrate none (marginalProduct m)) x =
      (integrate m testF (pulled some x))^2 := by
  let f := fun t : ℝ => testF (Function.update (pulled some x) m t)
  have eval (a b : ℝ) :
      marginalProduct m (Function.update (Function.update x (some m) a) none b) = f a*f b := by
    unfold marginalProduct phiJ f
    congr 1 <;> apply congrArg testF <;> funext i <;> by_cases hi : i=m <;>
      simp [pulled,secondSlot,hi,Function.update_of_ne]
  change (∫ a in (0:ℝ)..1, ∫ b in (0:ℝ)..1,
    marginalProduct m (Function.update (Function.update x (some m) a) none b)) =
    (∫ t in (0:ℝ)..1, f t)^2
  simp_rw [eval,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const,pow_two]

end
end Erdos287GapTheory.AffineSieve.Transfer
