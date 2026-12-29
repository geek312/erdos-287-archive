import Erdos287.Scheme14DigitRow
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! Growth of a subset of the prime field under translation. The number
of new elements is subadditive in the translation. Cauchy--Davenport
then turns one large shift into one large shift from a dense list. -/
namespace Erdos287.Scheme15Row
open Finset
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 900000

variable {p m : ℕ} {R A : Finset (ZMod p)}

def shift (R : Finset (ZMod p)) (a : ZMod p) := R.image (· + a)

def gain (R : Finset (ZMod p)) (a : ZMod p) := (shift R a \ R).card

theorem shift_gain (R : Finset (ZMod p)) (a : ZMod p) :
    (shift R a ∪ R).card = gain R a + R.card := by
  rw [← sdiff_union_self_eq_union,card_union_of_disjoint sdiff_disjoint]
  rfl

theorem gain_add (R : Finset (ZMod p)) (a b : ZMod p) :
    gain R (a+b) ≤ gain R a + gain R b := by
  have sub : shift R (a+b) \ R ⊆ shift (shift R a \ R) b ∪ (shift R b \ R) := by
    intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    by_cases h : t+a ∈ R
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image.mpr ⟨t+a,h,add_assoc _ _ _⟩,hn⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨t+a,
        mem_sdiff.mpr ⟨mem_image.mpr ⟨t,ht,rfl⟩,h⟩,add_assoc _ _ _⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

theorem gain_formula (R : Finset (ZMod p)) (a : ZMod p) :
    gain R a = ∑ t ∈ R, if t+a ∉ R then 1 else 0 := by
  have eq : shift R a \ R = (R.filter (fun t => t+a ∉ R)).image (· + a) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,hn⟩,rfl⟩
    · intro hx
      obtain ⟨t,h,rfl⟩ := mem_image.mp hx
      obtain ⟨ht,hn⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨t,ht,rfl⟩,hn⟩
  have inj : Function.Injective (· + a) := fun _ _ h => add_right_cancel h
  rw [gain,eq,card_image_of_injective _ inj,card_filter]

variable [Fact p.Prime]

theorem gain_sum (R : Finset (ZMod p)) :
    ∑ a : ZMod p, gain R a = R.card * (p - R.card) := by
  have row (t : ZMod p) : (∑ a : ZMod p, if t+a ∉ R then 1 else 0 : ℕ) = p-R.card := by
    have eq : (univ.filter (fun x => x ∉ R)) = Rᶜ := by ext; simp
    rw [Fintype.sum_equiv (Equiv.addLeft t) (fun x => if t+x ∉ R then 1 else 0 : ZMod p → ℕ) (fun x => if x ∉ R then 1 else 0)
      (fun _ => rfl),← card_filter,eq,card_compl,ZMod.card]
  simp_rw [gain_formula]
  rw [sum_comm]
  simp only [row, sum_const,smul_eq_mul]

theorem diameter (R : Finset (ZMod p)) (A : Finset (ZMod p)) (nz : 0 ∉ A)
    (F : ℕ) (h : ∀ a ∈ A, gain R a ≤ F) (j : ℕ) :
    min p (1 + j*A.card) ≤ (univ.filter (fun x => gain R x ≤ j*F)).card := by
  have zero : gain R 0 = 0 := by simp [gain,shift]
  induction j with
  | zero =>
    have b := card_pos.mpr (show (univ.filter (fun x => gain R x ≤ 0*F)).Nonempty from
      ⟨0,mem_filter.mpr ⟨mem_univ _,by simp [zero]⟩⟩)
    omega
  | succ j ih =>
    let S := univ.filter (fun x => gain R x ≤ j*F)
    have sx : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,by simp [zero]⟩⟩
    have sub : S + insert 0 A ⊆ univ.filter (fun x => gain R x ≤ (j+1)*F) := by
      intro x hx
      obtain ⟨s,hs,a,ha,rfl⟩ := mem_add.mp hx
      have b := (mem_filter.mp hs).2
      have u : gain R a ≤ F := (mem_insert.mp ha).elim (fun he => by rw [he,zero];omega) (h a)
      exact mem_filter.mpr ⟨mem_univ _,(gain_add R _ _).trans
        (by rw [Nat.succ_mul]; exact Nat.add_le_add b u)⟩
    have v := ZMod.cauchy_davenport (Fact.out : p.Prime) sx (insert_nonempty 0 A)
    refine le_trans ?_ (v.trans (card_le_card sub))
    rw [card_insert_of_notMem nz,Nat.succ_mul]
    change min p (1+j*A.card) ≤ S.card at ih
    omega

theorem gain_exists (hd : p ≤ m*A.card) (nz : 0 ∉ A)
    (hr : p ≤ m*R.card) (hu : p ≤ m*(p-R.card)) :
    ∃ a ∈ A, p ≤ m^3 * gain R a := by
  have hp := (Fact.out : p.Prime).pos
  have ap := Nat.pos_of_mul_pos_left (hp.trans_le hd)
  obtain ⟨a,ha,hmax⟩ := exists_max_image A (gain R) (card_pos.mp ap)
  have h := diameter R A nz _ hmax m
  rw [min_eq_left (by omega)] at h
  have full : univ.filter (fun x => gain R x ≤ m*gain R a) = univ :=
    eq_univ_of_card _ ((card_le_univ _).antisymm (by rw [ZMod.card]; exact h))
  have upper := sum_le_card_nsmul univ (gain R) (m*gain R a)
    (fun x _ => (mem_filter.mp (show x ∈ univ.filter (fun y => gain R y ≤ m*gain R a)
      by rw [full]; exact mem_univ x)).2)
  rw [gain_sum,card_univ,ZMod.card,smul_eq_mul] at upper
  refine ⟨a,ha,Nat.le_of_mul_le_mul_left ?_ hp⟩
  calc
    p*p ≤ m*R.card*(m*(p-R.card)) := Nat.mul_le_mul hr hu
    _ = m^2*(R.card*(p-R.card)) := by ring
    _ ≤ m^2*(p*(m*gain R a)) := Nat.mul_le_mul_left _ upper
    _ = p*(m^3*gain R a) := by ring

end
end Erdos287.Scheme15Row
