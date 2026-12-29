import verification.Scheme13Widths

/-! Quantitative bounds at a common height. -/
namespace Erdos287.Scheme13JointBounds
open Filter Real Finset Scheme13Coordinates Scheme13Fusion Scheme13Widths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

def Any (n : ℕ) := ExceptionalMax n ∨ ExceptionalMin n ∨ ExceptionalArity n

def size (P : ℕ → Prop) (X : ℕ) := ((occurs P X).card:ℝ)

theorem total (X : ℕ) :
    size Any X ≤ size ExceptionalMax X + size ExceptionalMin X + size ExceptionalArity X := by
  let S := occurs ExceptionalMax X
  let T := occurs ExceptionalMin X
  let U := occurs ExceptionalArity X
  have h : occurs Any X ⊆ S ∪ T ∪ U := by
    intro n hn
    obtain ⟨e,a|a|a⟩ := mem_filter.mp hn
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨e,a⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨e,a⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨e,a⟩)
  unfold size
  exact_mod_cast (card_le_card h).trans ((card_union_le (S ∪ T) U).trans
    (Nat.add_le_add_right (card_union_le S T) _))

variable {P : ℕ → Prop} {l a b Y : ℝ} {Z X : ℕ}

theorem individual (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : b ≤ 1)
    (hy : 0 ≤ Y) (hx : Y ≤ 3*X) (hl : 0 ≤ l) (hr : l ≤ 1)
    (c : size P X ≤ Z+1+a*(l*Y)+width b (l*Y) X) :
    size P X ≤ Z+1+(1-b+3*a)*X := by
  have v := (mul_le_of_le_one_left hy hr).trans hx
  have w := single hb hu (mul_nonneg hl hy) (Nat.cast_nonneg (α:=ℝ) X)
  linarith only [c,mul_le_mul_of_nonneg_left v ha,
    w.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hu))]

theorem bounds (ha : 0 ≤ a) (hb : 1/2 ≤ b) (hu : b ≤ 1)
    (hx : 0 ≤ Y) (hy : Y ≤ 3*X)
    (p : Cut ExceptionalMax 1 Z X a b Y)
    (q : Cut ExceptionalMin (exp 1) Z X a b Y)
    (r : Cut ExceptionalArity scale Z X a b Y) :
    size ExceptionalMin X ≤ Z+1+(1-b+3*a)*X ∧
    size ExceptionalArity X ≤ Z+1+(1-b+3*a)*X ∧
    size ExceptionalMax X ≤ Z+1+(1-b+3*a)*X ∧
    size Any X ≤ 3*(Z+1)+(2*(1-b)+6*a)*X := by
  let l := 1/exp 1
  have hl : 0 ≤ l := by unfold l; positivity
  have hr : l ≤ 1 := (div_le_iff₀ (exp_pos 1)).mpr (by linarith [large])
  have iv : (1-l)*scale = 1 := by
    unfold l scale
    have ne := (sub_pos.mpr large).ne'
    field_simp
  have hp : 0 ≤ b := by linarith
  have m := Scheme13Widths.count ha hp hx zero_le_one (one_mul 1) p
  have n := Scheme13Widths.count ha hp hx hl (by unfold l; field_simp) q
  have k := Scheme13Widths.count ha hp hx (sub_nonneg.mpr hr) iv r
  refine ⟨individual ha hp hu hx hy hl hr n,
    individual ha hp hu hx hy (sub_nonneg.mpr hr) (by linarith) k,
    individual ha hp hu hx hy zero_le_one le_rfl m,?_⟩
  rw [one_mul] at m
  have all := total X
  unfold size at *
  have sum := combined hb hu hl hr hx (Nat.cast_nonneg (α:=ℝ) X)
  linarith only [all,n,k,m,sum,mul_le_mul_of_nonneg_left hy ha]

end
end Erdos287.Scheme13JointBounds
