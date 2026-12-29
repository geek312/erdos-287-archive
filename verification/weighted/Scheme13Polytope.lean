import Mathlib

/-! Maximize a linear functional on the packing polytope of a finite
cover. At an extreme maximizer the active constraints have full rank
on the positive support. The direction argument also treats zero rows. -/
namespace Erdos287.Scheme13Polytope
open Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {ι : Type} [Fintype ι] {F : Finset (Finset ι)} {x y r : ι → ℝ}

def Covers (F : Finset (Finset ι)) := ∀ i : ι, ∃ A ∈ F, i ∈ A

def poly (F : Finset (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ A ∈ F, ∑ i ∈ A, x i ≤ 1}

def score (r x : ι → ℝ) := ∑ i, r i * x i

def Rigid (F : Finset (Finset ι)) (x : ι → ℝ) :=
  ∀ y : ι → ℝ, (∀ i, x i = 0 → y i = 0) →
    (∀ A ∈ F, ∑ i ∈ A, x i = 1 → ∑ i ∈ A, y i = 0) → y = 0

omit [Fintype ι] in
theorem compact (h : Covers F) : IsCompact (poly F) := by
  have sub : poly F ⊆ Set.Icc (0:ι → ℝ) 1 := by
    intro w hw
    refine ⟨hw.1,fun i => ?_⟩
    obtain ⟨A,e,u⟩ := h i
    exact (single_le_sum (f:=w) (fun j _ => hw.1 j) u).trans (hw.2 A e)
  refine isCompact_Icc.of_isClosed_subset ?_ sub
  unfold poly
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_iInter fun A => isClosed_iInter fun _ =>
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem small (h : x ∈ poly F) (zero : ∀ i, x i = 0 → y i = 0)
    (eq : ∀ A ∈ F, ∑ i ∈ A, x i = 1 → ∑ i ∈ A, y i = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • y ∈ poly F := by
  have a : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ x i + t*y i := by
    apply eventually_all.mpr
    intro i
    rcases (h.1 i).eq_or_lt with e|e
    · exact Eventually.of_forall (fun t => by rw [zero i e.symm]; linarith)
    have u : ContinuousAt (fun t : ℝ => x i + t*y i) 0 := by fun_prop
    exact (u.eventually (lt_mem_nhds (by simpa using e : 0 < x i + (0:ℝ)*y i))).mono
      (fun t v => le_of_lt v)
  have b : ∀ᶠ t : ℝ in 𝓝 0, ∀ A ∈ F, ∑ i ∈ A, (x i + t*y i) ≤ 1 := by
    apply eventually_all.mpr
    intro A
    by_cases u : A ∈ F
    · simp only [u,forall_const,sum_add_distrib,← mul_sum]
      rcases (h.2 A u).eq_or_lt with e|e
      · simp [eq A u e,e]
      have v : ContinuousAt (fun t : ℝ => (∑ i ∈ A, x i) + t*∑ i ∈ A, y i) 0 := by fun_prop
      exact (v.eventually (gt_mem_nhds
        (by simpa using e : (∑ i ∈ A, x i) + (0:ℝ)*∑ i ∈ A, y i < 1))).mono
          (fun t l => le_of_lt l)
    · simp [u]
  filter_upwards [a,b] with t l u
  exact ⟨l,u⟩

theorem best (h : Covers F) (x₀ : x ∈ poly F) (r : ι → ℝ) :
    ∃ w ∈ poly F, score r x ≤ score r w ∧ Rigid F w := by
  have comp := compact h
  have cont : Continuous (score r) := by unfold score; fun_prop
  obtain ⟨u,hu,top⟩ := comp.exists_isMaxOn ⟨x,x₀⟩ cont.continuousOn
  let K := poly F ∩ {v | score r u ≤ score r v}
  have k : IsCompact K := comp.inter_right (isClosed_le continuous_const cont)
  obtain ⟨w,hw⟩ := k.extremePoints_nonempty ⟨u,hu,show score r u ≤ score r u from le_rfl⟩
  have a : w ∈ K := hw.1
  refine ⟨w,a.1,(top x₀).trans a.2,?_⟩
  intro y z e
  have pos := small a.1 z e
  have neg : ∀ᶠ t : ℝ in 𝓝 0, w - t • y ∈ poly F := by
    have v := (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa using (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).neg).eventually pos
    simpa only [neg_smul,sub_eq_add_neg] using v
  have nz : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,hp,ht⟩ := (((pos.and neg).filter_mono nhdsWithin_le_nhds).and nz).exists
  have av : score r (w+t • y) + score r (w-t • y) = 2*score r w := by
    unfold score
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]; ring
  have l : score r (w+t • y) ≤ score r u := top hp.1
  have v : score r (w-t • y) ≤ score r u := top hp.2
  have p : score r u ≤ score r w := a.2
  have b : w+t • y ∈ K := ⟨hp.1,show score r u ≤ _ by linarith⟩
  have c : w-t • y ∈ K := ⟨hp.2,show score r u ≤ _ by linarith⟩
  have q : w+t • y = w := hw.2 b c (mem_openSegment_add_sub (𝕜 := ℝ) w (t • y))
  exact (smul_eq_zero.mp (add_eq_left.mp q)).resolve_left ht

end
end Erdos287.Scheme13Polytope
