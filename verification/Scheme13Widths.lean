import verification.Scheme13Fusion

/-! The two smaller reciprocal scales sum to one. This makes the
simultaneous counting bound twice the individual one. -/
namespace Erdos287.Scheme13Widths
open Filter Real Finset Scheme13Coordinates Scheme13Fusion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000

def width (b t x : ℝ) := max (min t x - b*t) 0

variable {P : ℕ → Prop} {s l a b Y t x : ℝ} {Z X : ℕ}

theorem single (hb : 0 ≤ b) (hu : b ≤ 1) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    width b t x ≤ (1-b)*min t x := by
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left t x) hb]
  · exact mul_nonneg (sub_nonneg.mpr hu) (le_min ht hx)

theorem combined (hb : 1/2 ≤ b) (hu : b ≤ 1) (hl : 0 ≤ l) (hr : l ≤ 1)
    (hy : 0 ≤ Y) (hx : 0 ≤ x) :
    width b Y x + width b (l*Y) x + width b ((1-l)*Y) x ≤ 2*(1-b)*x := by
  have hp : 0 ≤ b := by linarith
  have hf := sub_nonneg.mpr hu
  have p := single hp hu (mul_nonneg hl hy) hx
  have q := single hp hu (mul_nonneg (sub_nonneg.mpr hr) hy) hx
  by_cases h : min Y x - b*Y ≤ 0
  · rw [width,max_eq_right h]
    linarith only [p.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hf),
      q.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hf)]
  have r : width b (l*Y) x + width b ((1-l)*Y) x ≤ (1-b)*Y := by
    linarith only [p.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hf),
      q.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hf)]
  rw [width,max_eq_left (le_of_not_ge h)]
  rcases le_total Y x with g|g
  · rw [min_eq_left g]
    linarith only [r,mul_le_mul_of_nonneg_left g hf]
  · rw [min_eq_right g]
    linarith only [r,mul_le_mul_of_nonneg_left g (show 0 ≤ 2*b-1 by linarith)]

theorem band (_hb : 0 ≤ b) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    ((Ioc ⌊b*t⌋₊ ⌊min t x⌋₊).card:ℝ) ≤ 1 + width b t x := by
  rw [Nat.card_Ioc,width]
  rcases le_total ⌊b*t⌋₊ ⌊min t x⌋₊ with h|h
  · rw [Nat.cast_sub h]
    linarith only [Nat.floor_le (le_min ht hx), Nat.lt_floor_add_one (b*t),
      le_max_left (min t x-b*t) (0:ℝ)]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact add_nonneg zero_le_one (le_max_right _ _)

theorem count (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ Y)
    (hl : 0 ≤ l) (inv : l*s = 1) (sel : Cut P s Z X a b Y) :
    ((occurs P X).card:ℝ) ≤ Z+1+a*(l*Y)+width b (l*Y) X := by
  have lp : 0 < l := lt_of_le_of_ne hl (by intro h; rw [← h,zero_mul] at inv; norm_num at inv)
  let U := Icc 1 ⌊(Z:ℝ)+a*(l*Y)⌋₊
  let V := Ioc ⌊b*(l*Y)⌋₊ ⌊min (l*Y) (X:ℝ)⌋₊
  have sub : occurs P X ⊆ U ∪ V := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hn).1
    rcases lt_or_ge n Z with nz|nz
    · exact mem_union_left _ (mem_Icc.mpr ⟨lo,Nat.le_floor
        ((show (n:ℝ) ≤ Z by exact_mod_cast nz.le).trans
          (le_add_of_nonneg_right (by positivity)))⟩)
    obtain ⟨small,h|h⟩ := sel n hn nz
    · have k := mul_le_mul_of_nonneg_left h hl
      rw [← mul_assoc,inv,one_mul] at k
      exact mem_union_left _ (mem_Icc.mpr ⟨lo,Nat.le_floor
        (by linarith only [k,Nat.cast_nonneg (α:=ℝ) Z])⟩)
    · have k := mul_lt_mul_of_pos_left h lp
      have t := mul_le_mul_of_nonneg_left small hl
      rw [← mul_assoc l s,inv,one_mul] at k t
      exact mem_union_right _ (mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr
        (by linarith only [k]),Nat.le_floor (le_min t (by exact_mod_cast hi))⟩)
  have c : ((occurs P X).card:ℝ) ≤ (U.card:ℝ)+V.card :=
    by exact_mod_cast (card_le_card sub).trans (card_union_le U V)
  have f : (U.card:ℝ) ≤ Z+a*(l*Y) := by
    simpa [U,Nat.card_Icc] using (Nat.floor_le (show 0 ≤ (Z:ℝ)+a*(l*Y) by positivity))
  have g : (V.card:ℝ) ≤ 1+width b (l*Y) X := band hb (by positivity) (by positivity)
  linarith

end
end Erdos287.Scheme13Widths
