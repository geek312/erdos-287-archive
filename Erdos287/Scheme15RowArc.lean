import Erdos287.Scheme15RowCoverage

/-! The short-arc estimate for a nontrivial frequency, independently
of the additive argument used for exact inverse coverage. -/
namespace Erdos287.Scheme15Row
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p V : ℕ} [Fact p.Prime] {η : ℝ} {U : Finset ℕ}

def arc (z : ZMod p) : ℝ := |(z.val:ℝ)/p - round ((z.val:ℝ)/p)|

theorem ends {z : ZMod p} (h : arc z ≤ η) :
    z.val ≤ ⌊η*p⌋₊ ∨ p-z.val ≤ ⌊η*p⌋₊ := by
  let t : ℝ := (z.val:ℝ)/p
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨l,u⟩ := abs_le.mp h
  change -η ≤ t - (round t:ℝ) at l
  change t - (round t:ℝ) ≤ η at u
  by_cases b : round t ≤ 0
  · have r : (round t:ℝ) ≤ 0 := by exact_mod_cast b
    exact Or.inl (Nat.le_floor ((div_le_iff₀ hp).mp
      (show (z.val:ℝ)/p ≤ η from show t ≤ η by linarith)))
  · have r : (1:ℝ) ≤ round t := by exact_mod_cast (show (1:ℤ) ≤ round t by omega)
    have s : 1-η ≤ t := by linarith
    have y : (1-η)*p ≤ (z.val:ℝ) := (le_div_iff₀ hp).mp s
    right
    apply Nat.le_floor
    rw [Nat.cast_sub (ZMod.val_lt z).le]
    linarith

theorem arc_residues (A : Finset (ZMod p)) {b : ZMod p} (hb : b ≠ 0)
    (nz : ∀ z ∈ A, z ≠ 0) (arcBound : ∀ z ∈ A, arc (b*z) ≤ η) :
    A.card ≤ 2*⌊η*p⌋₊ := by
  let r := ⌊η*p⌋₊
  have h : A.card ≤ (Icc 1 r ∪ Ico (p-r) p).card := by
    apply card_le_card_of_injOn (fun z => (b*z).val)
    · intro z hz
      have pos : 0 < (b*z).val := ZMod.val_pos.mpr (mul_ne_zero hb (nz z hz))
      have lt := (b*z).val_lt
      rcases ends (arcBound z hz) with l|u
      · exact mem_union_left _ (mem_Icc.mpr ⟨pos,l⟩)
      · exact mem_union_right _ (mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact Nat.sub_le_iff_le_add.mp u),lt⟩)
    · intro x _ y _ e
      exact mul_left_cancel₀ hb (ZMod.val_injective p e)
  refine h.trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Icc,Nat.card_Ico]
  change _ ≤ 2*r
  omega

theorem short_arc_count (pv : p ≤ V) (safe : ∀ j ∈ U, j ≤ V ∧ ¬ p ∣ j)
    {b : ZMod p} (hb : b ≠ 0) (he : 0 ≤ η) :
    ((U.filter (fun j : ℕ => arc (b*(j:ZMod p)⁻¹) ≤ η)).card:ℝ) ≤ 4*η*V := by
  let S := U.filter (fun j : ℕ => arc (b*(j:ZMod p)⁻¹) ≤ η)
  let A := S.image (fun j : ℕ => (j:ZMod p)⁻¹)
  have mx : ∀ j ∈ S, j ≤ V := fun j hj => (safe _ (mem_filter.mp hj).1).1
  have e : S.card ≤ (V/p+1)*A.card :=
    card_le_mul_card_image (f:=fun j : ℕ => (j:ZMod p)⁻¹) S _
      (fun a _ => fiber_size mx a)
  have size : A.card ≤ 2*⌊η*p⌋₊ := by
    refine arc_residues A hb ?_ ?_
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact inv_ne_zero fun h => (safe _ (mem_filter.mp hj).1).2
        ((ZMod.natCast_eq_zero_iff _ _).mp h)
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hj).2
  have low : p*(V/p+1) ≤ 2*V := by
    rw [Nat.mul_add,Nat.mul_one,mul_comm p]
    have := Nat.div_mul_le_self V p
    omega
  have high := (Nat.mul_le_mul_left p e)
  rw [← Nat.mul_assoc] at high
  have q : (p:ℝ)*S.card ≤ 2*V*(2*(⌊η*p⌋₊:ℝ)) := by
    exact_mod_cast high.trans (Nat.mul_le_mul low size)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fact.out : p.Prime).pos : (0:ℝ) < p)
  refine q.trans ?_
  have le := Nat.floor_le (mul_nonneg he (Nat.cast_nonneg p))
  calc
    _ ≤ 2*V*(2*(η*p)) := by gcongr
    _ = _ := by ring

end
end Erdos287.Scheme15Row
