import Erdos287.Scheme11DoubleProjection
import Erdos287.Scheme11BoxComparison

/-! Two marked coordinates and two independent copies of the marked
variables. Nonnegativity permits enlarging the two constrained fibres
to full boxes for an upper bound. -/
namespace Erdos287.Scheme12DoubleBox
open Finset Filter Topology Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Ordinary Maynard.Cube Transfer
open Scheme11Projection Scheme11Pair
open scoped Classical
noncomputable section

variable {k P : ℕ} {R : ℝ}

def front {α : Type*} (a : α) (u : Fin k → α) : Fin (k+1) → α :=
  Fin.cons (α:=fun _ => α) a u

def unpack (r : Option (Option (Fin k)) → ℕ) : Fin (k+2) → ℕ :=
  front (r none) (front (r (some none)) (fun i => r (some (some i))))

def paired (f : V (k+2) → ℝ) (x : V (k+4)) :=
  f (front (x 0) (front ((Fin.tail x) 0) (Fin.tail (Fin.tail (Fin.tail (Fin.tail x)))))) *
    f (Fin.tail (Fin.tail x))

theorem paired_smooth {f : V (k+2) → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (paired f) := by
  apply ContDiff.mul
  · apply hf.comp
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact contDiff_apply _ _ _
    | succ i =>
      cases i using Fin.cases with
      | zero => exact contDiff_apply _ _ _
      | succ i => exact contDiff_apply _ _ _
  · apply hf.comp
    exact contDiff_pi.mpr fun _ => contDiff_apply _ _ _

private def extend {ι : Type*} (a : ℕ) (u : ι → ℕ) (o : Option ι) := o.elim a u
private def foldAll {ι : Type*} (P : ℕ) (R : ℝ) (y : (Option ι → ℕ) → ℝ) (u : ι → ℕ) :=
  ∑ a ∈ sieveAtoms P R, y (extend a u) / (a.totient:ℝ)

private theorem drop_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y z : (Option ι → ℕ) → ℝ} (hy : ∀ r, 0 ≤ y r) (hz : ∀ r, y r ≤ z r)
    (u : ι → ℕ) :
    0 ≤ dropY ⌊R⌋₊ P y u ∧ dropY ⌊R⌋₊ P y u ≤ foldAll P R z u := by
  refine ⟨sum_nonneg (fun r _ => div_nonneg (hy _) (Nat.cast_nonneg _)),?_⟩
  let S := fiber none (fun o : Option ι => o.elim 1 u) ⌊R⌋₊ P
  have rep (r : Option ι → ℕ) (hr : r ∈ S) : extend (r none) u = r := by
    funext x
    cases x with
    | none => rfl
    | some a => simpa [extend,eraseSlot] using (congrFun (mem_filter.mp hr).2 (some a)).symm
  have inj : Set.InjOn (fun r : Option ι → ℕ => r none) S := by
    intro a ha b hb h
    exact (rep a ha).symm.trans ((congrArg (fun n => extend n u) h).trans (rep b hb))
  have sub : S.image (fun r => r none) ⊆ sieveAtoms P R := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    exact Fintype.mem_piFinset.mp (support_box.mp (mem_filter.mp hr).1).1 none
  unfold foldAll
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => div_nonneg ((hy _).trans (hz _)) (Nat.cast_nonneg _)))
  rw [sum_image inj]
  refine sum_le_sum fun r hr => ?_
  rw [rep r hr]
  exact div_le_div_of_nonneg_right (hz r) (Nat.cast_nonneg _)

private def total (P : ℕ) (R : ℝ) (y : (Fin k → ℕ) → ℝ) :=
  ∑ r ∈ atomBox (Fin k) P R, y r * ∏ i, ((r i).totient:ℝ)⁻¹

private theorem total_split (P : ℕ) (R : ℝ) (y : (Fin (k+1) → ℕ) → ℝ) :
    total P R y =
      total P R (fun u : Fin k → ℕ => ∑ a ∈ sieveAtoms P R, y (front a u) / (a.totient:ℝ)) := by
  unfold total
  simp_rw [Finset.sum_mul]
  rw [← sum_product']
  refine sum_bij (fun r _ => (Fin.tail r,r 0)) ?_ ?_ ?_ ?_
  · intro r hr
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hr i.succ,
      Fintype.mem_piFinset.mp hr 0⟩
  · intro a _ b _ h
    funext i
    exact Fin.cases (congrArg Prod.snd h) (fun j => congrFun (congrArg Prod.fst h) j) i
  · rintro ⟨r,a⟩ h
    obtain ⟨hr,ha⟩ := mem_product.mp h
    refine ⟨front a r,Fintype.mem_piFinset.mpr (fun i => ?_),?_⟩
    · exact Fin.cases ha (fun j => Fintype.mem_piFinset.mp hr j) i
    · simp [front]
  · intro r _
    rw [Fin.prod_univ_succ]
    simp [front,Fin.tail,div_eq_mul_inv,mul_assoc]


private theorem diagonal_upper
    {y : (Option (Option (Fin k)) → ℕ) → ℝ} (hy : ∀ r, 0 ≤ y r) :
    diagonal (eraseTwo ⌊R⌋₊ P y) ⌊R⌋₊ P ≤
      total P R (fun u : Fin k → ℕ => (foldAll P R (foldAll P R y) u)^2) := by
  have h (v) := drop_bound (P:=P) (R:=R) hy (fun _ => le_rfl) v
  have r (u) := drop_bound (P:=P) (R:=R) (y:=dropY ⌊R⌋₊ P y) (z:=foldAll P R y)
    (fun v => (h v).1) (fun v => (h v).2) u
  unfold diagonal total
  apply le_trans (b := ∑ u ∈ support ⌊R⌋₊ P, (foldAll P R (foldAll P R y) u)^2 *
    ∏ i, ((u i).totient : ℝ)⁻¹)
  · refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => by positivity)
    exact pow_le_pow_left₀ (r u).1 (r u).2 _
  · refine sum_le_sum_of_subset_of_nonneg (fun u hu => (support_box.mp hu).1) ?_
    exact fun u _ _ => mul_nonneg (sq_nonneg _) (prod_nonneg fun i _ => by positivity)

private theorem log_front {n : ℕ} (a : ℕ) (u : Fin n → ℕ) :
    logPoint R (front a u) = front (Real.log a/Real.log R) (logPoint R u) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem total_paired (f : V (k+2) → ℝ) :
    total P R (fun u : Fin k → ℕ => (foldAll P R
      (foldAll P R (fun r => f (logPoint R (unpack r)))) u)^2) =
    total P R (fun v => paired f (logPoint R v)) := by
  conv_rhs => rw [total_split,total_split,total_split,total_split]
  unfold total
  refine sum_congr rfl fun u _ => ?_
  apply congrArg (· * _)
  simp only [foldAll, extend, Option.elim, unpack, paired, log_front]
  simp only [front, Fin.cons_zero, Fin.tail_cons]
  rw [pow_two]
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  ring

private theorem total_box (g : V k → ℝ) (L : ℝ) :
    total P R (fun v => g (logPoint R v)) / L^k = boxSum P R L g := by
  unfold total boxSum
  rw [Finset.sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,mul_div_assoc]


theorem diagonal_to_C {f : V (k+2) → ℝ} (hf : ContDiff ℝ 1 f) (hn : ∀ x, 0 ≤ f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : ℕ}, 0<P → ∀{R : ℝ}, 1<R →
      let L := residueDensity P * Real.log R
      let y := fun r : Option (Option (Fin k)) → ℕ => f (logPoint R (unpack r))
      diagonal (eraseTwo ⌊R⌋₊ P y) ⌊R⌋₊ P / L^(k+4) ≤
        mean (paired f) + abelError (k+4) P R C := by
  obtain ⟨C,hC,H⟩ := full_sieve_transfer (k+4) (paired f) (paired_smooth hf)
  refine ⟨C,hC,?_⟩
  intro P hP R hR L y
  have hL : 0 ≤ L := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.log_pos hR).le
  apply (div_le_div_of_nonneg_right (diagonal_upper (y:=y) (fun _ => hn _)) (pow_nonneg hL _)).trans
  unfold y
  rw [total_paired, total_box]
  have hb : |boxSum P R L (paired f) - mean (paired f)| ≤ abelError (k+4) P R C := by
    rw [box_as_atomic]
    exact H hP hR
  linarith only [(abs_le.mp hb).2]

theorem sieveMass_limit {P : ℕ → ℕ} {b : ℝ} (hb : 0 ≤ b) (hp : ∀ᶠ n in atTop, 0 < P n)
    (he : Tendsto (fun n => ((2+Real.log (P n))*Real.exp 4)*(1+Real.log (P n))^2/Real.log n)
      atTop (𝓝 0)) :
    Tendsto (fun n => sieveMass (P n) ((n:ℝ)^(b/2))/(residueDensity (P n)*Real.log n))
      atTop (𝓝 (b/2)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun n => dist_nonneg)
  filter_upwards [hp,eventually_gt_atTop 1] with n h hn
  rw [Real.dist_eq]
  exact sieve_cdf h (by exact_mod_cast hn : 1<(n:ℝ)) (show 0 ≤ b/2 by positivity)

private theorem point_in_cube {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℕ} {R : ℝ}
    (hR : 1<R) {r : ι→ℕ} (hr : r∈atomBox ι P R) : inCube (logPoint R r) := by
  intro i
  obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hr i)).1
  have ha : (1:ℝ)≤r i := by exact_mod_cast a
  exact ⟨div_nonneg (Real.log_nonneg ha) (Real.log_pos hR).le,
    (div_le_one (Real.log_pos hR)).mpr (Real.log_le_log (by linarith) ((Nat.le_floor_iff (by linarith : 0≤R)).mp b))⟩


private theorem pre_pos (W D : ℕ) : 0<preMod W D :=
  Nat.mul_pos (prod_pos (fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos)) (primorial_pos _)

theorem double_model_to_C {f : V (k+2) → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 1 f) (hn : ∀ x, 0 ≤ f x) (hB : 0 ≤ B)
    (bound : ∀ x, inCube x → |f x| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W d : ℕ}, W ≠ 0 → 0 < d → 5*((k:ℝ)+1)^2 ≤ d →
    ∀ {R : ℝ}, 1 < R →
    ∀ r : Roots (Option (Option (Fin k))) ⌊R⌋₊ (preMod W (d+1)),
    ∀ inj : ∀ p, Function.Injective (r p),
    let P := preMod W (d+1)
    let L := residueDensity P * Real.log R
    let y := fun t : Option (Option (Fin k)) → ℕ => f (logPoint R (unpack t))
    modelMean (doubleSifted (marks r inj)) (fun x => Z r y x ^ 2) / L^(k+4) ≤
      mean (paired f) + abelError (k+4) P R C +
      (sieveMass P R/L)^(k+4) * (B^2 * (2*(5*((k:ℝ)+1)^2)/d)) := by
  obtain ⟨C,hC,H⟩ := diagonal_to_C hf hn
  refine ⟨C,hC,?_⟩
  intro W d hW hd cap R hR r inj P L y
  have hL : 0 ≤ L := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.log_pos hR).le
  have hy : ∀ u ∈ support ⌊R⌋₊ P, |y u| ≤ B := by
    intro u hu
    apply bound
    have hu' := Fintype.mem_piFinset.mp (support_box.mp hu).1
    apply point_in_cube (P:=P) hR
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Fin.cases (hu' none)
      (fun j => Fin.cases (hu' (some none)) (fun s => hu' (some (some s))) j) i
  have err := full_double_tail hW hd r inj hB hy (by simpa only [Fintype.card_fin] using cap)
  simp only [Fintype.card_fin] at err
  have hm : sieveMass P (⌊R⌋₊ : ℝ) = sieveMass P R := by simp [sieveMass]
  unfold P at hm
  rw [hm] at err
  have upper := div_le_div_of_nonneg_right (abs_le.mp err).2 (pow_nonneg hL (k+4))
  rw [sub_div] at upper
  have hdg := H (pre_pos W (d+1)) hR
  refine le_trans (sub_le_iff_le_add'.mp upper) ?_
  apply add_le_add hdg
  unfold P
  rw [div_pow]
  exact le_of_eq (by ring)

end
end Erdos287.Scheme12DoubleBox
