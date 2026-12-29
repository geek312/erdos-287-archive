import verification.weighted.Scheme13Polytope

/-! At a rigid packing the distinct tight traces form an antichain
of size at least the size of the positive support. -/
namespace Erdos287.Scheme13ActiveRank
open Finset Scheme13Polytope
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] {F : Finset (Finset ι)} {x y : ι → ℝ} {A B : Finset ι}

def supp (x : ι → ℝ) := univ.filter (fun i => 0 < x i)

def tight (F : Finset (Finset ι)) (x : ι → ℝ) :=
  (F.filter (fun A => (∑ i ∈ A, x i) = 1)).image (fun A => A ∩ supp x)

def extend (S : Finset ι) (f : S → ℝ) (i : ι) :=
  if h : i ∈ S then f ⟨i,h⟩ else 0

def sums (S : Finset ι) (T : Finset (Finset ι)) : (S → ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun f A := ∑ i ∈ A.val, extend S f i
  map_add' f g := by
    ext A
    simp only [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold extend; split <;> simp
  map_smul' c f := by
    ext A
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by unfold extend; split <;> simp

theorem pos (e : x ∈ poly F) {i : ι} (v : i ∉ supp x) : x i = 0 :=
  le_antisymm (not_lt.mp (fun h => v (mem_filter.mpr ⟨mem_univ _,h⟩))) (e.1 i)

theorem restrict (A : Finset ι) (z : ∀ i, i ∉ supp x → y i = 0) :
    ∑ i ∈ A ∩ supp x, y i = ∑ i ∈ A, y i :=
  sum_subset inter_subset_left (fun i hi out => z i (fun a => out (mem_inter.mpr ⟨hi,a⟩)))

theorem unique (r : Rigid F x)
    (z : ∀ i, i ∉ supp x → y i = 0) (c : ∀ A ∈ tight F x, (∑ i ∈ A, y i) = 0) : y = 0 := by
  apply r
  · intro i hi
    exact z i (fun a => (mem_filter.mp a).2.ne' hi)
  intro A a b
  rw [← restrict A z]
  exact c _ (mem_image.mpr ⟨A,mem_filter.mpr ⟨a,b⟩,rfl⟩)

theorem rank (r : Rigid F x) : (supp x).card ≤ (tight F x).card := by
  have inj : Function.Injective (sums (supp x) (tight F x)) := by
    intro f g eq
    have u : extend (supp x) f - extend (supp x) g = 0 := by
      apply unique r
      · intro i h; simp [extend,h]
      intro A a
      simp only [Pi.sub_apply,sum_sub_distrib,sub_eq_zero]
      exact congrFun eq ⟨A,a⟩
    ext i
    simpa [extend,i.property] using congrFun (sub_eq_zero.mp u) i.val
  simpa using LinearMap.finrank_le_finrank_of_injective inj

theorem info (e : x ∈ poly F) (a : A ∈ tight F x) :
    A ⊆ supp x ∧ ∑ i ∈ A, x i = 1 := by
  obtain ⟨S,h,rfl⟩ := mem_image.mp a
  exact ⟨inter_subset_right,(restrict S (fun _ => pos e)).trans (mem_filter.mp h).2⟩

theorem positive (e : x ∈ poly F) (a : A ∈ tight F x) : A.Nonempty := by
  by_contra! h
  have u := (info e a).2
  simp [h] at u

theorem antichain (e : x ∈ poly F) (a : A ∈ tight F x) (b : B ∈ tight F x) (s : A ⊆ B) :
    A = B := by
  by_contra ne
  obtain ⟨i,hi,he⟩ := (ssubset_iff_of_subset s).mp (Finset.ssubset_iff_subset_ne.mpr ⟨s,ne⟩)
  have t := sum_lt_sum_of_subset (f:=x) s hi he (mem_filter.mp ((info e b).1 hi)).2
    (fun j _ _ => e.1 j)
  rw [(info e a).2,(info e b).2] at t
  exact t.false

theorem uniform {d : ℕ} (e : x ∈ poly F) (r : Rigid F x) (dp : 0 < d)
    (c : ∀ A ∈ tight F x, A.card = d) :
    ∀ i ∈ supp x, x i = 1/(d:ℝ) := by
  let y := fun i => if i ∈ supp x then x i - 1/(d:ℝ) else 0
  have u : y = 0 := by
    apply unique r (fun i v => if_neg v)
    intro A a
    have b : ∑ i ∈ A, y i = ∑ i ∈ A, (x i - 1/(d:ℝ)) :=
      sum_congr rfl (fun _ h => if_pos ((info e a).1 h))
    rw [b,sum_sub_distrib,(info e a).2,sum_const,c A a,nsmul_eq_mul,mul_one_div,
      div_self (show (d:ℝ) ≠ 0 by positivity),sub_self]
  intro i hi
  simpa [y,hi,sub_eq_zero] using congrFun u i

end
end Erdos287.Scheme13ActiveRank
