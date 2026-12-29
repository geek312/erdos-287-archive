import Erdos287.Scheme12Deletion

/-! Monotonicity survives both erasures, including the change of admissible fibres. -/
namespace Erdos287.Scheme12Projection
open Finset Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned Ordinary
open Scheme11Projection Scheme12AuxModel Scheme12Deletion Scheme12Centered Scheme12AuxRows
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X P T : ℕ} {R : ℝ}

theorem supported_divisor {u v : ι → ℕ} (hu : u ∈ support X P) (dv : ∀ i,v i ∣ u i) :
    v ∈ support X P := by
  obtain ⟨b,m,c,s⟩ := mem_filter.mp hu
  have a (i : ι) := mem_Icc.mp (Fintype.mem_piFinset.mp b i)
  have all := prod_dvd_prod_of_dvd (s:=univ) v u fun i _ => dv i
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos (dv i) (a i).1,(Nat.le_of_dvd (a i).1 (dv i)).trans (a i).2⟩,
    (Nat.le_of_dvd (prod_pos fun i _ => (a i).1) all).trans m,
    c.of_dvd_left all,s.squarefree_of_dvd all⟩

theorem pad_decreasing {y : (Sites ι → ℕ) → ℝ} (hy : Decreasing y T P) :
    Decreasing (pad T P y) X P := by
  have non (u) : 0 ≤ pad T P y u := by
    unfold pad
    split
    · exact hy.1 _ ‹_›
    · exact le_rfl
  refine ⟨fun u _ => non u,fun u _ v _ h => ?_⟩
  by_cases a : u ∈ support T P
  · have b := supported_divisor a h
    simpa [pad,a,b] using hy.2 u a v b h
  simpa [pad,a] using non v

theorem drop_decreasing {y : (Option ι → ℕ) → ℝ} (hy : Decreasing y X P) :
    Decreasing (dropY X P y) X P := by
  let S (u : ι → ℕ) := fiber none (fun x => x.elim 1 u) X P
  let g (r : Option ι → ℕ) := y r / ((r none).totient:ℝ)
  have pos (u) (r) (hr : r ∈ S u) : 0 ≤ g r :=
    div_nonneg (hy.1 _ (mem_filter.mp hr).1) (Nat.cast_nonneg _)
  refine ⟨fun u _ => sum_nonneg (pos u),fun u _ v _ h => ?_⟩
  let f (r : Option ι → ℕ) := fun x : Option ι => x.elim (r none) v
  have at_some (r) (hr : r ∈ S u) (i : ι) : r (some i) = u i := by
    simpa [eraseSlot] using congrFun (mem_filter.mp hr).2 (some i)
  have dv (r) (hr : r ∈ S u) (i : Option ι) : f r i ∣ r i := by
    cases i with
    | none => exact dvd_refl _
    | some a => rw [at_some r hr a]; exact h a
  have sub (r) (hr : r ∈ S u) : f r ∈ S v := by
    refine mem_filter.mpr ⟨supported_divisor (mem_filter.mp hr).1 (dv r hr),?_⟩
    funext x
    cases x <;> simp [eraseSlot,f]
  have inj : Set.InjOn f ↑(S u) := by
    intro a ha b hb e
    funext x
    cases x with
    | none => exact congrFun e none
    | some i => rw [at_some a ha,at_some b hb]
  change (∑ r ∈ S u,g r) ≤ ∑ r ∈ S v,g r
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr sub)
    (fun r hr _ => pos v r hr))
  rw [sum_image inj]
  exact sum_le_sum fun r hr => div_le_div_of_nonneg_right (hy.2 r (mem_filter.mp hr).1
    (f r) (mem_filter.mp (sub r hr)).1 (dv r hr)) (Nat.cast_nonneg _)

theorem relative_principal {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    (A : Sites ι → ℕ) (r : Roots (Sites ι) X (preMod W (d+1)))
    (law : RootLaw A r) (inj : ∀ p,Function.Injective (r p))
    (ht : T ≤ X) (hr : ⌊R⌋₊ ≤ X) (hR : 1 ≤ R)
    {y : (Sites ι → ℕ) → ℝ} (hy : Decreasing y T (preMod W (d+1)))
    (cap : 12*((Fintype.card ι:ℝ)+2)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 12*((Fintype.card ι:ℝ)+2)^2
    mainForm (coefficients T P y) none (some none) P T R ≤
      (1+2*c/d) * (diagonal (eraseTwo X P (pad T P y)) X P / sieveMass P R) := by
  intro P c
  rw [centered_main A r law inj ht hr y]
  exact relative_upper hW hd r inj hr hR (drop_decreasing
    (drop_decreasing (pad_decreasing hy))) cap

end
end Erdos287.Scheme12Projection

