import verification.Scheme13Coordinates

/-! One common cut for all three coordinates. Each value may be
realized by a different representation and a different maximum. -/
namespace Erdos287.Scheme13Fusion
open Filter Real Finset Scheme13IntervalIsolation Scheme13Coordinates
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

def occurs (P : ℕ → Prop) (X : ℕ) := (Icc 1 X).filter P

def values (P : ℕ → Prop) (s : ℝ) (Z X : ℕ) :=
  ((occurs P X).filter (Z ≤ ·)).image (fun n : ℕ => s*(n:ℝ))

def Cut (P : ℕ → Prop) (s : ℝ) (Z X : ℕ) (a b Y : ℝ) :=
  ∀ n ∈ occurs P X, Z ≤ n → s*n ≤ Y ∧ (s*n ≤ a*Y ∨ b*Y < s*n)

variable {P : ℕ → Prop} {s a b Y : ℝ} {Z T X : ℕ}

theorem realize (p : Represents P s) (h : s ≤ 3) (T : ℕ) :
    ∀ᶠ Z : ℕ in atTop, ∀ X : ℕ, ∀ u ∈ values P s Z X,
      u ≤ 3*X ∧ ∃ M ≥ T, Interval M u := by
  obtain ⟨U,r⟩ := eventually_atTop.mp p.2
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop T] with Z hz ht X u hu
  obtain ⟨n,e,rfl⟩ := mem_image.mp hu
  obtain ⟨hn,he⟩ := mem_filter.mp e
  obtain ⟨hx,hn⟩ := mem_filter.mp hn
  obtain ⟨M,hm,hi⟩ := r n (hz.trans he) hn
  exact ⟨mul_le_mul h (by exact_mod_cast (mem_Icc.mp hx).2) (by positivity) (by norm_num),
    M,(ht.trans he).trans hm,hi⟩

theorem of_segment {V : Finset ℝ} (sub : values P s Z X ⊆ V)
    (seg : ∀ u ∈ V, u ≤ Y ∧ (u ≤ a*Y ∨ b*Y < u)) : Cut P s Z X a b Y :=
  fun n hn e => seg _ (sub (mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,e⟩,rfl⟩))

theorem cut_values (ha : 0 < a) (hab : a < b) (sep : Isolated (1/b) (1/a)) :
    ∃ Z : ℕ, ∀ X : ℕ, ∃ Y : ℝ, 0 ≤ Y ∧ Y ≤ 3*X ∧
      Cut ExceptionalMax 1 Z X a b Y ∧ Cut ExceptionalMin (exp 1) Z X a b Y ∧
      Cut ExceptionalArity scale Z X a b Y := by
  obtain ⟨T,h⟩ := sep
  have hb := ha.trans hab
  have es : scale ≤ 3 := by
    rw [scale,div_le_iff₀ (sub_pos.mpr large)]
    linarith [exp_one_gt_d9]
  obtain ⟨Z,⟨m,n⟩,k⟩ := (((realize maximum (by norm_num) T).and
    (realize minimum (by linarith [exp_one_lt_d9]) T)).and (realize arity es T)).exists
  refine ⟨Z,fun X => ?_⟩
  let V := values ExceptionalMax 1 Z X ∪ values ExceptionalMin (exp 1) Z X ∪
    values ExceptionalArity scale Z X
  have shape : ∀ u ∈ V, u ≤ 3*X ∧ ∃ M ≥ T, Interval M u := by
    intro u hu
    rcases mem_union.mp hu with t|t
    · rcases mem_union.mp t with v|v
      · exact m X u v
      · exact n X u v
    · exact k X u t
  let W := insert (0:ℝ) V
  have zero : (0:ℝ) ∈ W := mem_insert_self _ _
  let y := W.max' ⟨0,zero⟩
  have ym : y ∈ W := W.max'_mem _
  have yp : 0 ≤ y := W.le_max' _ zero
  have yu : y ≤ 3*X := by
    rcases mem_insert.mp ym with v|v
    · rw [v]; positivity
    · exact (shape _ v).1
  have seg : ∀ u ∈ V, u ≤ y ∧ (u ≤ a*y ∨ b*y < u) := by
    intro u hu
    have uy : u ≤ y := W.le_max' _ (mem_insert_of_mem hu)
    refine ⟨uy,?_⟩
    by_contra! t
    have nz : y ≠ 0 := by intro e; rw [e,mul_zero] at t; linarith
    obtain ⟨M,hm,i⟩ := (shape u hu).2
    obtain ⟨N,hn,j⟩ := (shape y ((mem_insert.mp ym).resolve_left nz)).2
    apply h M hm N hn u y i j
    · rw [one_div,inv_mul_le_iff₀ hb]; exact t.2
    · rw [one_div,le_inv_mul_iff₀ ha]; exact t.1.le
  exact ⟨y,yp,yu,of_segment (fun _ u => mem_union_left _ (mem_union_left _ u)) seg,
    of_segment (fun _ u => mem_union_left _ (mem_union_right _ u)) seg,
    of_segment (fun _ u => mem_union_right _ u) seg⟩

end
end Erdos287.Scheme13Fusion
