import Erdos287.Scheme11GroupedSieve
import Erdos287.Scheme11DoubleSifted

/-! Projection from the full K-coordinate Maynard square. Reindexing by
Option (Option ι) singles out the two marks, leaving ι unrestricted. -/
namespace Erdos287.Scheme11Projection
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned Ordinary
open Scheme11Pair
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}

def dropY (T P : ℕ) (y : (Option ι → ℕ) → ℝ) (u : ι → ℕ) :=
  folded none y T P (fun o => o.elim 1 u)

def dropRoot (r : Roots (Option ι) T P) : Roots ι T P := fun p i => r p (some i)

private theorem truncated {r : Option ι → ℕ} (hr : r ∈ support T P) :
    r ∘ some ∈ support T P := by
  obtain ⟨h,hT,hc,hs⟩ := mem_filter.mp hr
  have dv : (∏ i, (r ∘ some) i) ∣ ∏ i,r i := by
    rw [Fintype.prod_option]
    exact dvd_mul_left _ _
  have pos : 0 < ∏ i,r i := prod_pos (fun i _ =>
    (mem_Icc.mp (Fintype.mem_piFinset.mp h i)).1)
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp h (some i)),
    (Nat.le_of_dvd pos dv).trans hT,(hc.symm.of_dvd_right dv).symm,hs.squarefree_of_dvd dv⟩

set_option maxHeartbeats 900000 in
theorem drop_value (r : Roots (Option ι) T P) (y : (Option ι → ℕ) → ℝ)
    (x : Sample T P) (avoid : ∀ p, x p ≠ r p none) :
    Z r y x = Z (dropRoot r) (dropY T P y) x := by
  have g (u : ι → ℕ) :
      fiber none (fun o => o.elim 1 u) T P =
        (support T P).filter (fun v => v ∘ some = u) := by
    ext v
    simp only [fiber,mem_filter,and_congr_right_iff]
    intro _
    constructor
    · intro h; funext i
      simpa [eraseSlot] using congrFun h (some i)
    · intro h; subst u
      funext o; cases o <;> simp [eraseSlot]
  unfold Z
  rw [← sum_fiberwise_of_maps_to (g:=fun v : Option ι → ℕ => v ∘ some)
    (s:=support T P) (t:=support T P) (fun _ h => truncated h)]
  apply sum_congr rfl
  intro u _
  unfold dropY folded
  rw [g,Finset.sum_div,sum_mul]
  apply sum_congr rfl
  intro v hv
  rw [← (mem_filter.mp hv).2, Fintype.prod_option, Fintype.prod_option]
  have f : centeredData r v x none = 1 := by simp [centeredData,avoid]
  rw [f,one_mul]
  congr 1
  simp only [Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
  ring

def eraseTwo (T P : ℕ) (y : (Option (Option ι) → ℕ) → ℝ) :=
  dropY T P (dropY T P y)

def marks (r : Roots (Option (Option ι)) T P) (inj : ∀ p, Function.Injective (r p)) :
    Marks (dropRoot (dropRoot r)) where
  a p := r p none
  b p := r p (some none)
  sep p := (inj p).ne (by simp)
  outside p i := ⟨(inj p).ne (by simp),(inj p).ne (by simp)⟩

theorem double_projection (r : Roots (Option (Option ι)) T P)
    (inj : ∀ p, Function.Injective (r p)) (y : (Option (Option ι) → ℕ) → ℝ) :
    modelMean (doubleSifted (marks r inj)) (fun x => Z r y x ^ 2) =
      modelMean (doubleSifted (marks r inj))
        (fun x => Z (dropRoot (dropRoot r)) (eraseTwo T P y) x ^ 2) := by
  unfold modelMean
  congr 1
  apply sum_congr rfl
  intro x hx
  have h p := mem_erase.mp (Fintype.mem_piFinset.mp hx p)
  dsimp only
  rw [drop_value r y x (fun p => (mem_erase.mp (h p).2).1),
      drop_value (dropRoot r) _ x (fun p => (h p).1)]
  rfl

set_option maxHeartbeats 1000000 in
theorem full_double_tail {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    (r : Roots (Option (Option ι)) T (preMod W (d+1))) (inj : ∀ p,Function.Injective (r p))
    {y : (Option (Option ι)→ℕ)→ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ u∈support T (preMod W (d+1)),|y u|≤B)
    (cap : 5*((Fintype.card ι:ℝ)+1)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 5*((Fintype.card ι:ℝ)+1)^2
    |modelMean (doubleSifted (marks r inj)) (fun x => Z r y x ^ 2)-
      diagonal (eraseTwo T P y) T P| ≤
      B^2*(sieveMass P T)^(Fintype.card ι + 4)*(2*c/d) := by
  intro P c
  let G := sieveMass P T
  have hg : 0 ≤ G := sum_nonneg fun _ _ => by positivity
  have bound : ∀ u∈support (ι:=ι) T P,|eraseTwo T P y u| ≤ B*G*G := by
    intro u _
    exact folded_bound none (mul_nonneg hB hg)
      (fun v _ => folded_bound none hB hy (fun o => o.elim 1 v)) _
  have ni : ∀ p, Function.Injective (dropRoot (dropRoot r) p) :=
    fun p _ _ h => Option.some.inj (Option.some.inj (inj p h))
  rw [double_projection r inj y]
  refine (double_conditioned_tail hW hd (marks r inj) ni
    (mul_nonneg (mul_nonneg hB hg) hg) bound cap).trans_eq ?_
  unfold G
  rw [pow_add]
  ring

/-- The exact algebraic kernel after both marks have been removed.
Passage from the signed Rosser principal form to this local model is a
separate estimate. -/
theorem algebraic_double_tail {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    (A : Option (Option ι) → ℕ)
    (r : Roots (Option (Option ι)) T (preMod W (d+1))) (law : RootLaw A r)
    (inj : ∀ p,Function.Injective (r p))
    {y : (Option (Option ι)→ℕ)→ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ u∈support T (preMod W (d+1)),|y u|≤B)
    (cap : 5*((Fintype.card ι:ℝ)+1)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 5*((Fintype.card ι:ℝ)+1)^2
    |algebraic (coefficients T P y) (Scheme11Grouped.doubleKernel none (some none)) T P-
      diagonal (eraseTwo T P y) T P| ≤
      B^2*(sieveMass P T)^(Fintype.card ι + 4)*(2*c/d) := by
  intro P c
  have hp (p : PrimeIndex T P) : 2 < p.val := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  rw [← Scheme11Grouped.double_model r inj (by simp : (none : Option (Option ι)) ≠ some none) hp y]
  simp_rw [pointwise_Z A r law]
  exact full_double_tail hW hd r inj hB hy cap

end
end Erdos287.Scheme11Projection
