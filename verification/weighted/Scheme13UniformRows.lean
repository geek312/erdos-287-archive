import verification.weighted.Scheme13ActiveRank
import verification.weighted.Scheme13CyclicFamily

/-! Replacing a feasible weighted cover by a uniform subset without
decreasing any one prescribed linear objective. The construction
preserves the panel constraints, which suffice for the dimension bound. -/
namespace Erdos287.Scheme13UniformRows
open Finset Real Scheme13Polytope Scheme13ActiveRank Scheme13WindowDual Scheme13CyclicOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] {E : ℝ} {x r c : ι → ℝ} {s : ℕ}

def family (s : ℕ) (E : ℝ) (c : ι → ℝ) :=
  (range (period s E)).image (panel s E c)

theorem covered (hs : 0 < s) (E : ℝ) (c : ι → ℝ) : Covers (family s E c) := by
  intro i
  obtain ⟨j,hj,v⟩ := covers hs E c i
  exact ⟨_,mem_image_of_mem _ hj,v⟩

theorem constant (hs : 0 < s) (a : x ∈ poly (family s E c))
    (u : Rigid (family s E c) x) (z : (supp x).Nonempty) :
    ∃ d : ℕ, 0 < d ∧ ∀ i ∈ supp x, x i = 1/(d:ℝ) := by
  have t : 0 < period s E := hs.trans_le (Nat.le_add_right _ _)
  have l : ∀ i, loc s E c i < period s E := fun _ => Nat.mod_lt _ t
  have h : ∀ A ∈ tight (family s E c) x,
      ∃ i, Arc (period s E) (loc s E c) (supp x) A i := by
    intro A ha
    have ne := Scheme13ActiveRank.positive a ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_filter.mp hB).1
    exact cut (mem_range.mp hj) ne
  have anti : Scheme13CyclicFamily.Incomparable (tight (family s E c) x) :=
    fun _ ia _ ib => antichain a ia ib
  obtain ⟨d,hp,m⟩ := Scheme13CyclicFamily.uniform l anti h (rank u) z
  exact ⟨d,hp,Scheme13ActiveRank.uniform a u hp m⟩

theorem supported (a : x ∈ poly (family s E c)) (r : ι → ℝ)
    {d : ℕ} (h : ∀ i ∈ supp x, x i = 1/(d:ℝ)) :
    score r x = (∑ i ∈ supp x, r i)/d := by
  have ht : (∑ i ∈ supp x, r i * x i) = score r x :=
    sum_subset (subset_univ _) (fun i _ v => by rw [pos a v,mul_zero])
  rw [← ht,sum_div]
  exact sum_congr rfl (fun i hi => by rw [h i hi,mul_one_div])

theorem pick (hs : 0 < s) (a : x ∈ poly (family s E c)) (high : 1 < score r x) :
    ∃ (S : Finset ι) (d : ℕ), 0 < d ∧ S.Nonempty ∧
      s*S.card ≤ period s E*d ∧ (d:ℝ) < ∑ i ∈ S, r i := by
  obtain ⟨w,b,t,h⟩ := best (covered hs E c) a r
  have he := high.trans_le t
  have ne : (supp w).Nonempty := by
    by_contra bad
    have z (i : ι) : w i = 0 := pos b (fun h => bad ⟨i,h⟩)
    simp [score,z] at he
    exact zero_lt_one.not_gt he
  obtain ⟨d,hp,q⟩ := constant hs b h ne
  have dp : 0 < (d:ℝ) := by positivity
  rw [supported b r q,lt_div_iff₀ dp,one_mul] at he
  refine ⟨supp w,d,hp,ne,?_,he⟩
  have p := balanced hs E c w
  have v : (s:ℝ)*∑ i, w i ≤ period s E := by
    rw [← p]
    simpa using (sum_le_sum (s:=range (period s E)) (g:=fun _ => (1:ℝ))
      fun j hj => b.2 _ (mem_image_of_mem _ hj))
  have z : (∑ i, w i) = (supp w).card/(d:ℝ) := by
    simpa only [score,one_mul,sum_const,nsmul_eq_mul,mul_one] using supported b (fun _ => 1) q
  rw [z,← mul_div_assoc,div_le_iff₀ dp] at v
  exact_mod_cast v

end
end Erdos287.Scheme13UniformRows
