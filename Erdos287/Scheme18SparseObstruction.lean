import Erdos287.Scheme18SparseDegree

namespace Erdos287.Scheme18Sparse
open Finset Scheme5 Scheme11GroupLimits Scheme14Retention
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
variable {G m d : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    {A : Fin G × Fin m → ℕ} {μ β a C : ℝ}

variable {E : Finset (Edge G m)} {Δ : ℕ}

/- A sharp limitation of first and within-row factorial moments. -/
def spike (i : Fin 2 × Fin (m+1)) :=
  if i.2 = 0 then 1+i.1.val else 4*i.2.val+2*i.1.val+1

theorem spike_injective : Function.Injective (spike (m:=m)) := by
  rintro ⟨g,i⟩ ⟨h,j⟩ e
  simp only [spike,Prod.mk.injEq] at *
  have : ((0 : Fin (m+1)):ℕ) = 0 := rfl
  split_ifs at e <;> constructor <;> omega

theorem spike_hits (g : Fin 2) (i : Fin (m+1)) :
    Nat.Prime (spike (g,i) * 1 + 1) ↔ i = 0 := by
  rw [mul_one]
  by_cases hi : i = 0
  · simp only [spike,hi,if_true,iff_true]
    fin_cases g
    · exact Nat.prime_two
    · exact Nat.prime_three
  simp only [spike,hi,if_false,iff_false]
  intro pr
  have : ((0 : Fin (m+1)):ℕ) = 0 := rfl
  have h := pr.eq_two_or_odd
  omega

/-- Distinct positive slopes, one trial, two groups. All mass lies on the
single omitted edge. No hypothesis about an analytic sieve is used. -/
theorem singleton_defect (m : ℕ) :
    ∃ E : Finset (Edge 2 (m+1)), E ⊆ candidates 1 2 (m+1) ∧
      (candidates 1 2 (m+1) \ E).card = 1 ∧ degreeBound 1 E 1 ∧
      ControlledMoments 2 0 {1} (fun _ => 1) (count (spike (m:=m))) ∧
      (1:ℝ)*2+1*0*2 < 2*2 ∧ (∀ e ∈ E, ¬primePair spike e 1) := by
  let e : Edge 2 (m+1) := ((0,0),(1,0))
  let F := candidates 1 2 (m+1)
  have he : e ∈ F := mem_filter.mpr ⟨mem_univ _,by
    simp [eligible,e,ValidDiff,Nat.dist]⟩
  let E := F.erase e
  have single : F \ E = {e} := by
    ext i
    by_cases h : i=e
    · simp [h,E,he]
    simp [E,h]
  have hits (g : Fin 2) : count (spike (m:=m)) 1 g = 1 := by
    have eq : (univ.filter fun i : Fin (m+1) => Nat.Prime (spike (g,i)*1 + 1)) = {0} := by
      ext i
      rw [mem_filter,mem_singleton,spike_hits]
      simp
    unfold count
    rw [eq,card_singleton]
  refine ⟨E,erase_subset _ _,single ▸ ?_,?_,?_,by norm_num,?_⟩
  · simp
  · intro i
    exact (card_filter_le _ _).trans (by rw [show candidates 1 2 (m+1) \ E = {e} from single]
                                         simp)
  · norm_num [ControlledMoments,hits]
  rintro ⟨⟨g,i⟩,h,j⟩ hmem ⟨p,q⟩
  have hi := (spike_hits g i).mp p
  have hj := (spike_hits h j).mp q
  obtain ⟨ne,mem⟩ := mem_erase.mp hmem
  have lt : g.val < h.val := (mem_filter.mp mem).2.1
  apply ne
  simp only [hi,hj,e,Prod.mk.injEq]
  refine ⟨⟨by omega,trivial⟩,by omega,trivial⟩

end
end Erdos287.Scheme18Sparse

