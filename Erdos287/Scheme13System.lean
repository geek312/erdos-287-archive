import Erdos287.Scheme13ScaledTest
import Erdos287.Scheme11SingleCells
import Erdos287GapTheory.IntervalMoment

/-! Radicals, reduced roots, and the exact support of the common smooth test. -/
namespace Erdos287.Scheme13System
open Finset Real Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel
open Scheme11Grouped Scheme11Box Transfer Maynard.Cube
open scoped Classical
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : ι → ℕ} {P T N : ℕ}

omit [DecidableEq ι] in
theorem presieve_data (ha : ∀ x, 0 < A x) (hi : Function.Injective A) :
    ∃ W : ℕ, 0 < W ∧ ∀ D, System A (preMod W D) := by
  let W := (∑ i, A i).factorial
  have hw : 0 < W := Nat.factorial_pos _
  have h (x : ι) : A x ≤ ∑ i, A i := single_le_sum (f:=A) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact ⟨W,hw,fun _ => from_preMod hw ha hi (fun x => Nat.dvd_factorial (ha x) (h x))
    (fun x _ e => Nat.dvd_factorial (Nat.sub_pos_of_lt e) ((Nat.sub_le _ _).trans (h x)))⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem system_comp (s : System A P) (e : κ ≃ ι) : System (A ∘ e) P :=
  ⟨s.pos,fun i => s.slope (e i),s.distinct.comp e.injective,fun i => s.fixed (e i),
    fun i j => s.diff (e i) (e j)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem roots_exist (s : System A P) (T : ℕ) :
    ∃ r : Roots ι T P, RootLaw A r ∧ ∀ p,Function.Injective (r p) := by
  have cop (p : PrimeIndex T P) (i : ι) : (A i).Coprime p.val := by
    obtain ⟨pr,h⟩ := (mem_filter.mp p.property).2
    exact (pr.coprime_iff_not_dvd.mpr (fun dv =>
      (pr.dvd_iff_not_coprime.mp (s.fixed i _ pr dv)) h.symm)).symm
  choose r hr hu using fun p i => show ∃ z, _ ∧ ∀ u, _ → u=z from affine_root (cop p i)
  have law : RootLaw A r := fun p i u => ⟨fun e => e ▸ hr p i,hu p i u⟩
  refine ⟨r,law,fun p i j eq => ?_⟩
  obtain ⟨pr,h⟩ := (mem_filter.mp p.property).2
  let n := (r p i).val
  have hit (t : ι) (ht : r p i = r p t) : p.val ∣ form A t n := by
    rw [← ZMod.natCast_eq_zero_iff]; simpa [form,n] using (law p t _).mp ht
  have nd : ¬ p.val ∣ n := fun dv => pr.not_dvd_one
    (by simpa [form] using Nat.dvd_sub (hit i rfl) (dv.trans (dvd_mul_left n (A i))))
  have lt (u v : ι) (hu : r p i = r p u) (hv : r p i = r p v) (hlt : A v < A u) : False := by
    have dd : p.val ∣ (A u-A v)*n := by
      simpa only [form,Nat.add_sub_add_right,Nat.sub_mul] using Nat.dvd_sub (hit u hu) (hit v hv)
    exact (pr.dvd_iff_not_coprime.mp (s.diff u v hlt _ pr ((pr.dvd_mul.mp dd).resolve_right nd))) h.symm
  exact s.distinct (le_antisymm (le_of_not_gt (lt i j rfl eq)) (le_of_not_gt (lt j i eq rfl)))

theorem support_sub (h : T ≤ N) : support (ι:=ι) T P ⊆ support N P := by
  intro u hu
  obtain ⟨b,q,a,c⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),q.trans h,a,c⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp b i)
  exact mem_Icc.mpr ⟨lo,hi.trans h⟩

theorem log_support {δ : ℝ} {f : Point ι → ℝ} (hf : ∀ x, δ ≤ ∑ i, x i → f x = 0)
    (hn : 1 < (N:ℝ)) {r : ι → ℕ} (hr : r ∈ support N P) (ht : r ∉ support ⌊(N:ℝ)^δ⌋₊ P) :
    f (logPoint N r) = 0 := by
  obtain ⟨b,_,co,sq⟩ := mem_filter.mp hr
  have pos (i : ι) : 1 ≤ r i := (mem_Icc.mp (Fintype.mem_piFinset.mp b i)).1
  have pp : 0 < (∏ i, r i : ℕ) := prod_pos fun i _ => pos i
  have big : ⌊(N:ℝ)^δ⌋₊ < ∏ i, r i := by
    by_contra! h
    exact ht (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr
      ⟨pos i,(Nat.le_of_dvd pp (dvd_prod_of_mem r (mem_univ i))).trans h⟩),h,co,sq⟩)
  have ng : 0 < (N:ℝ) := zero_lt_one.trans hn
  have lt := Real.log_lt_log (Real.rpow_pos_of_pos ng δ)
    ((Nat.floor_lt (Real.rpow_pos_of_pos ng δ).le).mp big)
  rw [Real.log_rpow ng,Nat.cast_prod,Real.log_prod (fun i _ =>
    (by exact_mod_cast (show r i ≠ 0 from Nat.ne_of_gt (pos i)) : (r i:ℝ) ≠ 0))] at lt
  apply hf
  unfold logPoint
  rw [← sum_div,le_div_iff₀ (Real.log_pos hn)]
  exact lt.le

theorem enlarge {y : (ι → ℕ) → ℝ} (ht : T ≤ N)
    (hy : ∀ r ∈ support N P, r ∉ support T P → y r = 0)
    (ker : (ι → ℕ) → (ι → ℕ) → ℝ) :
    algebraic (coefficients T P y) ker T P =
      algebraic (coefficients N P y) ker N P := by
  have sub : support (ι:=ι) T P ⊆ support N P := support_sub ht
  have same (d : ι → ℕ) : coefficients T P y d = coefficients N P y d := by
    unfold coefficients
    congr 1
    refine sum_subset (filter_subset_filter _ sub) fun r hr h => ?_
    rw [hy r (mem_filter.mp hr).1 (fun u => h (mem_filter.mpr ⟨u,(mem_filter.mp hr).2⟩)),zero_div]
  have z (d : ι → ℕ) (h : d ∉ support T P) : coefficients T P y d = 0 :=
    by_contra fun hn => h (coefficients_supported hn)
  unfold algebraic
  simp_rw [← same]
  refine (sum_congr rfl fun d _ => sum_subset sub (fun e _ h => by rw [z _ h,mul_zero,zero_mul])).trans ?_
  exact sum_subset sub fun d _ h => by simp [z _ h]

omit [DecidableEq κ] [DecidableEq ι] in
theorem prod_swap (e : κ ≃ ι) (r : ι → ℕ) : (∏ j, (r ∘ e) j) = ∏ i, r i :=
  Equiv.prod_comp e r

theorem support_comp (e : κ ≃ ι) (r : ι → ℕ) :
    r ∘ e ∈ support T P ↔ r ∈ support T P := by
  simp only [support,mem_filter,Fintype.mem_piFinset,prod_swap e]
  simp [e.surjective.forall]

theorem weight_comp (e : κ ≃ ι) (n : ℕ) (u : (κ → ℕ) → ℝ) (v : (ι → ℕ) → ℝ)
    (eq : ∀ r, u (r ∘ e) = v r) :
    weight A (support T P) (coefficients T P v) n =
      weight (A ∘ e) (support T P) (coefficients T P u) n := by
  rw [weight_transform,weight_transform]
  congr 1
  refine sum_bij (fun r _ => r ∘ e) (fun r hr => (support_comp e r).2 hr)
    (fun _ _ _ _ h => e.surjective.injective_comp_right h) ?_ ?_
  · exact fun r hr => ⟨r ∘ e.symm,(support_comp e.symm r).2 hr,by ext; simp⟩
  · intro r _
    rw [eq]
    have t := Equiv.prod_comp e (fun i => ((r i).totient:ℝ))
    have s := Equiv.prod_comp e (fun i => ∏ p ∈ ((r i).gcd (form A i n)).primeFactors, (1-(p:ℝ)))
    rw [← t,← s]
    rfl

def common (A : ι → ℕ) (T P : ℕ) (y : (ι → ℕ) → ℝ) (n : ℕ) :=
  presieve P n * weight A (support T P) (coefficients T P y) n

theorem common_nonneg (A : ι → ℕ) (T P : ℕ) (y : (ι → ℕ) → ℝ) (n : ℕ) :
    0 ≤ common A T P y n := by
  unfold common presieve weight
  split <;> positivity

theorem mass_model {y : (ι → ℕ) → ℝ} (ht : T ≤ N)
    (hy : ∀ r ∈ support N P, r ∉ support T P → y r = 0)
    (r : Roots ι N P) (law : RootLaw A r) (inj : ∀ p, Function.Injective (r p)) :
    algebraic (coefficients T P y) ordinaryKernel T P =
      modelMean full (fun x => Z r y x ^ 2) := by
  rw [enlarge ht hy,← full_model r inj]
  simp_rw [pointwise_Z A r law]

theorem single_model {y : (ι → ℕ) → ℝ} (ht : T ≤ N)
    (hy : ∀ r ∈ support N P, r ∉ support T P → y r = 0)
    (r : Roots ι N P) (law : RootLaw A r) (inj : ∀ p, Function.Injective (r p)) (i : ι) :
    algebraic (coefficients T P y) (primeKernel i) T P =
      modelMean (sifted r i) (fun x => Z r y x ^ 2) := by
  rw [enlarge ht hy,← prime_model r inj]
  simp_rw [pointwise_Z A r law]

end
end Erdos287.Scheme13System
