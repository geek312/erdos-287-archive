import verification.weighted.Scheme13CyclicOrder

/-! A circular antichain on n points has at most n nonempty arcs.
In the equality case all its arcs have the same cardinality, even if
the original sampling locations were allowed to coincide. -/
namespace Erdos287.Scheme13CyclicFamily
open Finset Scheme13CyclicOrder
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

variable {ι : Type} {L : ℕ} {f : ι → ℕ} {S A B : Finset ι}
variable {T : Finset (Finset ι)} {start : Finset ι → ι}

def Incomparable (T : Finset (Finset ι)) :=
  ∀ A ∈ T, ∀ B ∈ T, A ⊆ B → A = B

theorem subset {i : ι} (h : Arc L f S A i) : A ⊆ S := by
  obtain ⟨_,t,rfl⟩ := h
  exact filter_subset _ _

theorem same (anti : Incomparable T) (h : ∀ C ∈ T, Arc L f S C (start C))
    (a : A ∈ T) (b : B ∈ T) (e : f (start A) = f (start B)) : A = B := by
  obtain ⟨_,u,p⟩ := h A a
  obtain ⟨_,v,q⟩ := h B b
  rw [e] at p
  rcases le_total u v with l|l
  · apply anti A a B b
    rw [q,p]; exact fun _ t => mem_filter.mpr ⟨(mem_filter.mp t).1,le_trans (mem_filter.mp t).2 l⟩
  · symm; apply anti B b A a
    rw [q,p]; exact fun _ t => mem_filter.mpr ⟨(mem_filter.mp t).1,le_trans (mem_filter.mp t).2 l⟩

theorem all_starts (anti : Incomparable T) (h : ∀ C ∈ T, Arc L f S C (start C))
    (size : S.card ≤ T.card) : T.image start = S := by
  have sub : T.image start ⊆ S := by
    intro i hi
    obtain ⟨A,a,rfl⟩ := mem_image.mp hi
    exact subset (h A a) (h A a).1
  have inj : Set.InjOn start T :=
    fun _ a _ b e => same anti h a b (congrArg f e)
  exact eq_of_subset_of_card_le sub (by rwa [card_image_iff.mpr inj])

theorem step (fl : ∀ i, f i < L) (anti : Incomparable T)
    (h : ∀ C ∈ T, Arc L f S C (start C))
    (size : S.card ≤ T.card) (a : A ∈ T) (b : B ∈ T) (ne : A ≠ B)
    (near : ∀ C ∈ T, C ≠ A →
      cw L (f (start A)) (f (start B)) ≤ cw L (f (start A)) (f (start C))) :
    A.card ≤ B.card := by
  obtain ⟨t,e⟩ := (h A a).2
  obtain ⟨s,u⟩ := (h B b).2
  have ns : ¬ B ⊆ A := fun sub => ne (anti B b A a sub).symm
  obtain ⟨z,zB,zA⟩ := not_subset.mp ns
  have zs := subset (h B b) zB
  have tz : t < cw L (f (start A)) (f z) :=
    lt_of_not_ge (fun v => zA (e.symm ▸ mem_filter.mpr ⟨zs,v⟩))
  have zu : cw L (f (start B)) (f z) ≤ s :=
    (mem_filter.mp (u ▸ zB : z ∈ S.filter (fun k => cw L (f (start B)) (f k) ≤ s))).2
  have sub : A.erase (start A) ⊆ B.erase z := by
    intro i hi
    obtain ⟨ia,im⟩ := mem_erase.mp hi
    have iz : i ≠ z := by rintro rfl; exact zA im
    have hm : i ∈ S := subset (h A a) im
    have r : cw L (f (start A)) (f i) ≤ t :=
      (mem_filter.mp (e ▸ im : i ∈ S.filter (fun k => cw L (f (start A)) (f k) ≤ t))).2
    obtain ⟨C,c,rfl⟩ := mem_image.mp (show i ∈ T.image start by rwa [all_starts anti h size])
    have v := near C c (by rintro rfl; exact ia rfl)
    have m := next (fl _) (fl _) (fl _) v
    have w := next (fl _) (fl _) (fl _) (v.trans (r.trans tz.le))
    refine mem_erase.mpr ⟨iz,?_⟩
    rw [u]; exact mem_filter.mpr ⟨hm,by omega⟩
  have l := card_le_card sub
  have ap := card_pos.mpr (show A.Nonempty from ⟨_,(h A a).1⟩)
  have bp := card_pos.mpr (show B.Nonempty from ⟨_,zB⟩)
  rw [card_erase_of_mem (h A a).1,card_erase_of_mem zB] at l
  omega

theorem uniform (fl : ∀ i, f i < L) (anti : Incomparable T)
    (arcs : ∀ C ∈ T, ∃ i, Arc L f S C i)
    (size : S.card ≤ T.card) (sp : S.Nonempty) :
    ∃ d : ℕ, 0 < d ∧ ∀ A ∈ T, A.card = d := by
  have l : T.Nonempty := card_pos.mp ((card_pos.mpr sp).trans_le size)
  have ni : Nonempty ι := ⟨sp.choose⟩
  choose! a h using arcs
  obtain ⟨V,v,mx⟩ := exists_max_image T Finset.card l
  refine ⟨V.card,card_pos.mpr ⟨_,(h V v).1⟩,fun C c => ?_⟩
  let U := T.filter (fun A => A.card = V.card)
  let dist := fun A B => cw L (f (a A)) (f (a B))
  obtain ⟨A,u,mu⟩ := exists_min_image U (fun A => dist A C)
    (show U.Nonempty from ⟨V,mem_filter.mpr ⟨v,rfl⟩⟩)
  obtain ⟨at',av⟩ := mem_filter.mp u
  by_cases z : C = A
  · exact z.symm ▸ av
  have alt : (T.erase A).Nonempty := ⟨C,mem_erase.mpr ⟨z,c⟩⟩
  obtain ⟨B,b,near⟩ := exists_min_image (T.erase A) (dist A) alt
  obtain ⟨ne,bt⟩ := mem_erase.mp b
  have ab := step fl anti h size at' bt ne.symm
    (fun D dt gg => near D (mem_erase.mpr ⟨gg,dt⟩))
  have bv := le_antisymm (mx B bt) (av.ge.trans ab)
  have short : dist A C ≤ dist B C := mu _ (mem_filter.mpr ⟨bt,bv⟩)
  have t : dist A C = dist A B + dist B C :=
    next (fl _) (fl _) (fl _) (near C (mem_erase.mpr ⟨z,c⟩))
  have q : dist A B = 0 := by omega
  exact False.elim (ne (same anti h at' bt (zero (fl _) q)).symm)


end
end Erdos287.Scheme13CyclicFamily
