import Divisors287.Families

namespace Erdos287.Denominator
open Finset ClassicalDI ClassicalDI.Moments145
noncomputable section
set_option maxHeartbeats 900000

/-- A common colour can be retained on a large subset, even if the
sets belonging to distinct colours overlap. -/
theorem popular {α ι : Type*} [Fintype ι] (s : Finset α) (hs : s.Nonempty)
    (R : ι → α → Prop) (h : ∀ x ∈ s, ∃ i, R i x) :
    ∃ i : ι, ∃ t : Finset α, t.Nonempty ∧ t ⊆ s ∧ (∀ x ∈ t, R i x) ∧
      s.card ≤ Fintype.card ι * t.card := by
  classical
  let f := fun i => s.filter (R i)
  obtain ⟨x,hx⟩ := hs
  obtain ⟨u,hu⟩ := h x hx
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (f i).card) ⟨u, mem_univ _⟩
  have hpos : (f u).Nonempty := ⟨x,mem_filter.mpr ⟨hx,hu⟩⟩
  have hall : s ⊆ univ.biUnion f := by
    intro y hy
    obtain ⟨j,hj⟩ := h y hy
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hy,hj⟩⟩
  refine ⟨i,f i,card_pos.mp ((card_pos.mpr hpos).trans_le (hi u (mem_univ _))),
    filter_subset _ _,(fun _ h => (mem_filter.mp h).2), ?_⟩
  calc
    _ ≤ (univ.biUnion f).card := card_le_card hall
    _ ≤ ∑ j, (f j).card := card_biUnion_le
    _ ≤ ∑ _j : ι, (f i).card := sum_le_sum hi
    _ = _ := by simp

variable {k : ℕ} (A : IntegerTemplate k) (group : Fin k → Fin 145)
def good (a : Fin k × Fin k) (n : ℕ) : Prop :=
  a.1 < a.2 ∧ (A.primeForm a.1 n).Prime ∧ (A.primeForm a.2 n).Prime ∧
    39 ≤ (group a.2).val - (group a.1).val ∧ (group a.2).val - (group a.1).val ≤ 106

theorem local_pair (hm : Monotone group) {t : Finset ℕ} {n : ℕ}
    (h : n ∈ useful t (primeGroupCount A group)) : ∃ a, good A group a n := by
  obtain ⟨g,hg,l,hl,lo,hi⟩ := Moments145.exists_good_group_pair _ (mem_filter.mp h).2
  obtain ⟨i,ig,pi⟩ := (primeGroupCount_pos_iff A group n g).mp (mem_filter.mp hg).2
  obtain ⟨j,jl,pj⟩ := (primeGroupCount_pos_iff A group n l).mp (mem_filter.mp hl).2
  have u : g < l := by change g.val < l.val; omega
  have v : i < j := lt_of_not_ge fun f =>
    u.not_ge (by simpa only [ig,jl] using hm f)
  exact ⟨(i,j),v,pi,pj,by simpa only [ig,jl] using lo,by simpa only [ig,jl] using hi⟩

theorem edge_inj {i j : Fin k} (hij : i < j) : Function.Injective (A.edgeLeft i j) := by
  intro m n e
  apply Nat.eq_of_mul_eq_mul_left A.modulus_pos
  apply Nat.add_right_cancel (m:=A.point i)
  rw [← A.edgeLeft_mul hij,← A.edgeLeft_mul hij,e]

theorem coef {i j : Fin k} (hij : i < j) :
    let b := A.point i / A.edgeDifference i j
    0 < b ∧ b < A.modulus ∧ A.point j / A.edgeDifference i j = b+1 := by
  have u := Nat.mul_div_cancel' (A.edgeDifference_dvd_left hij)
  have v := Nat.mul_div_cancel' (A.edgeDifference_dvd_right hij)
  have hp := A.edgeDifference_pos hij
  have h := A.increasing hij
  have a : A.point j = A.point i + A.edgeDifference i j := by
    unfold IntegerTemplate.edgeDifference
    omega
  exact ⟨Nat.div_pos (Nat.le_of_dvd (A.positive i) (A.edgeDifference_dvd_left hij)) hp,
    lt_of_le_of_lt (Nat.div_le_self _ _) (h.trans_le (Nat.le_of_dvd A.modulus_pos
      (A.point_dvd_modulus j))),by nlinarith⟩

end
end Erdos287.Denominator
