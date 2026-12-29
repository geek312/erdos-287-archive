import Mathlib

/-! Real finite sums of products with an explicit total coefficient bound. -/
namespace Erdos287.Scheme13Separation
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {X Y : Type} {f g : X → Y → ℝ} {a b : ℝ}

def Sep (c : ℝ) (h : X → Y → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → ℝ) (l : I → X → ℝ) (r : I → Y → ℝ),
    (∑ i, |v i|) ≤ c ∧ (∀ i x, |l i x| ≤ 1) ∧ (∀ i y, |r i y| ≤ 1) ∧
    ∀ x y, h x y = ∑ i, v i * (l i x * r i y)

theorem Sep.mono (h : Sep a f) (ha : a ≤ b) : Sep b f := by
  obtain ⟨I,inst,v,l,r,u,w⟩ := h
  exact ⟨I,inst,v,l,r,u.trans ha,w⟩

theorem Sep.congr (h : Sep a f) (e : ∀ x y, f x y = g x y) : Sep a g := by
  rwa [show g = f from (funext fun x => funext <| e x).symm]

theorem Sep.pure (l : X → ℝ) (r : Y → ℝ) (hl : ∀ x, |l x| ≤ 1) (hr : ∀ y, |r y| ≤ 1) :
    Sep 1 (fun x y => l x * r y) := by
  exact ⟨Unit,inferInstance,fun _ => 1,fun _ => l,fun _ => r,by simp,
    fun _ => hl,fun _ => hr,by simp⟩

theorem Sep.zero : Sep 0 (fun (_ : X) (_ : Y) => 0) :=
  ⟨Empty,inferInstance,fun _ => 0,fun _ _ => 0,fun _ _ => 0,
    by simp,by simp,by simp,by simp⟩

theorem Sep.add (h : Sep a f) (k : Sep b g) : Sep (a+b) (fun x y => f x y + g x y) := by
  obtain ⟨I,ii,v,l,r,u,w,z,e⟩ := h
  obtain ⟨J,jj,v',l',r',u',w',z',e'⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim v v',Sum.elim l l',Sum.elim r r',?_,?_,?_,?_⟩
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using
      (show (∑ i : I, |v i|) + (∑ j : J, |v' j|) ≤ a+b from add_le_add u u')
  · rintro (i|j)
    · exact w i
    · exact w' j
  · rintro (i|j)
    · exact z i
    · exact z' j
  · intro x y
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,e x y,e' x y]

theorem product_unit {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

theorem Sep.mul (h : Sep a f) (k : Sep b g) : Sep (a*b) (fun x y => f x y * g x y) := by
  obtain ⟨I,ii,v,l,r,u,w,z,e⟩ := h
  obtain ⟨J,jj,v',l',r',u',w',z',e'⟩ := k
  refine ⟨I × J,inferInstance,fun p => v p.1 * v' p.2,
    fun p x => l p.1 x * l' p.2 x,fun p y => r p.1 y * r' p.2 y,?_,
    fun _ _ => product_unit (w _ _) (w' _ _),fun _ _ => product_unit (z _ _) (z' _ _),?_⟩
  · rw [Fintype.sum_prod_type]
    have t := mul_le_mul u u' (by positivity) (le_trans (by positivity) u)
    rw [Finset.sum_mul] at t
    simpa only [Finset.mul_sum,abs_mul] using t
  · intro x y
    dsimp only
    rw [e,e',Fintype.sum_prod_type,Finset.sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring

theorem Sep.flip (h : Sep a f) : Sep a (fun y x => f x y) := by
  obtain ⟨I,ii,v,l,r,u,w,z,e⟩ := h
  exact ⟨I,ii,v,r,l,u,z,w,fun y x => by simp only [e x y,mul_comm (l _ x)]⟩

variable {p q : X → Y → Prop}

def Rect (c : ℝ) (p : X → Y → Prop) := Sep c (fun x y => if p x y then 1 else 0)

theorem Rect.mono (h : Rect a p) (ha : a ≤ b) : Rect b p := Sep.mono h ha

theorem Rect.iff (h : Rect a p) (e : ∀ x y, p x y ↔ q x y) : Rect a q := by
  rwa [show q = p from (funext fun x => funext fun y => propext (e x y)).symm]

theorem Rect.left (u : X → Prop) : Rect 1 (fun x (_ : Y) => u x) := by
  unfold Rect
  simpa only [mul_one] using
    Sep.pure (fun x => if u x then 1 else 0) (fun _ : Y => 1)
      (by intro; split <;> simp) (by simp)

theorem Rect.right (u : Y → Prop) : Rect 1 (fun (_ : X) y => u y) :=
  Sep.flip (Rect.left u (Y:=X))

theorem Rect.and (h : Rect a p) (k : Rect b q) :
    Rect (a*b) (fun x y => p x y ∧ q x y) := by
  apply Sep.congr (Sep.mul h k)
  intro x y
  by_cases hp : p x y <;> by_cases hq : q x y <;> simp [hp,hq]

theorem Rect.or (h : Rect a p) (k : Rect b q) (d : ∀ x y, p x y → q x y → False) :
    Rect (a+b) (fun x y => p x y ∨ q x y) := by
  apply Sep.congr (Sep.add h k)
  intro x y
  by_cases hp : p x y
  · simp [hp,show ¬ q x y from d x y hp]
  · simp [hp]

theorem Rect.flip (h : Rect a p) : Rect a (fun y x => p x y) := Sep.flip h

theorem Rect.localLeft (h : Rect a p) (u : X → Prop) :
    Rect a (fun x y => u x ∧ p x y) := by
  simpa only [one_mul] using (Rect.left u).and h

theorem Rect.localRight (h : Rect a p) (u : Y → Prop) :
    Rect a (fun x y => u y ∧ p x y) := by
  simpa only [one_mul] using (Rect.right u).and h


end
end Erdos287.Scheme13Separation
