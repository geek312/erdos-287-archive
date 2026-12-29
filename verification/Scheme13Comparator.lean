import verification.Scheme13Separation

/-! Exact comparisons of finite labels. Each binary digit costs one
unit of total coefficient mass. The shared prefix is tested by signs. -/
namespace Erdos287.Scheme13Comparator
open Finset Scheme13Separation
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {X Y I : Type}
def sign (s : I → Bool) (i : I) : ℝ := if s i then 1 else -1

theorem sign_abs (s : I → Bool) (i : I) : |sign s i| ≤ 1 := by
  unfold sign
  split <;> simp

def switch (i : I) (s : I → Bool) (j : I) :=
  if j = i then !(s j) else s j

theorem invol (i : I) : Function.Involutive (switch i) := by
  intro s
  funext j
  by_cases h : j = i <;> simp [switch,h]

theorem orthogonal [Fintype I] {i j : I} (h : i ≠ j) :
    (∑ s : I → Bool, sign s i * sign s j) = 0 := by
  let e : (I → Bool) ≃ (I → Bool) := (invol i).toPerm
  have v (s : I → Bool) : sign (e s) i * sign (e s) j = -(sign s i * sign s j) := by
    change sign (switch i s) i * sign (switch i s) j = _
    cases a : s i <;> cases b : s j <;> simp [sign,switch,h.symm,a,b]
  have t := Equiv.sum_comp e (fun s => sign s i * sign s j)
  simp only [v,sum_neg_distrib] at t
  linarith

theorem matchCost [Fintype I] (l : X → I) (r : Y → I) : Rect 1 (fun x y => l x = r y) := by
  let c : ℝ := Fintype.card (I → Bool)
  have cp : 0 < c := by unfold c; positivity
  refine ⟨I → Bool,inferInstance,fun _ => c⁻¹,fun s x => sign s (l x),
    fun s y => sign s (r y),?_,fun _ _ => sign_abs _ _,fun _ _ => sign_abs _ _,?_⟩
  · simp only [sum_const,card_univ,nsmul_eq_mul,abs_of_pos (inv_pos.mpr cp)]
    exact le_of_eq (mul_inv_cancel₀ cp.ne')
  · intro x y
    dsimp only
    rw [← Finset.mul_sum]
    by_cases h : l x = r y
    · have u (s : I → Bool) : sign s (r y) * sign s (r y) = 1 := by
        unfold sign
        split <;> norm_num
      simp only [h,u,sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact (inv_mul_cancel₀ cp.ne').symm
    · rw [if_neg h,orthogonal h,mul_zero]

theorem binary (n : ℕ) (l : X → ℕ) (r : Y → ℕ) (u : ∀ x, l x < 2^n)
    (v : ∀ y, r y < 2^n) : Rect n (fun x y => l x < r y) := by
  induction n generalizing l r with
  | zero =>
    rw [Nat.cast_zero]
    refine Sep.congr Sep.zero ?_
    intro x y
    have h : ¬ l x < r y := by have := v y; rw [pow_zero] at this; omega
    simp [h]
  | succ n ih =>
    let s := fun x => l x/2
    let t := fun y => r y/2
    have us (x) : s x < 2^n := by
      have := u x
      rw [pow_succ] at this
      unfold s
      omega
    have vt (y) : t y < 2^n := by
      have := v y
      rw [pow_succ] at this
      unfold t
      omega
    have e : Rect 1 (fun x y => s x = t y) :=
      (matchCost (fun x => (⟨_,us x⟩ : Fin (2^n)))
        (fun y => (⟨_,vt y⟩ : Fin (2^n)))).iff fun _ _ => Fin.ext_iff
    have w := (e.localLeft fun x => l x%2 = 0).localRight fun y => r y%2 = 1
    rw [Nat.cast_succ]
    apply ((ih s t us vt).or w (fun _ _ h k => h.ne k.2.2)).iff
    intro x y
    dsimp only [s,t]
    omega

variable {Z : Type} [LinearOrder Z] [Fintype X] {n : ℕ}

theorem rankCost (hn : Fintype.card X < 2^n) (l : X → Z)
    (p : X → Y → Prop) (mono : ∀ x x' y, l x' ≤ l x → p x y → p x' y) : Rect n p := by
  let s (x : X) := univ.filter (fun i => l i < l x)
  let t (y : Y) := univ.filter (fun i => p i y)
  have b := binary n (fun x => (s x).card) (fun y => (t y).card)
    (fun _ => lt_of_le_of_lt (card_le_univ _) hn)
    (fun _ => lt_of_le_of_lt (card_le_univ _) hn)
  apply b.iff
  intro x y
  constructor
  · intro h
    by_contra bad
    have sub : t y ⊆ s x := fun i hi =>
      mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun le => bad (mono i x y le (mem_filter.mp hi).2)⟩
    exact h.not_ge (card_le_card sub)
  · intro h
    apply card_lt_card
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,mono x i y (mem_filter.mp hi).2.le h⟩,?_⟩
    intro he
    exact (lt_irrefl (l x)) (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ x,h⟩))).2

theorem below (hn : Fintype.card X < 2^n) (l : X → Z) (r : Y → Z) :
    Rect n (fun x y => l x < r y) :=
  rankCost hn l _ (fun _ _ _ h b => lt_of_le_of_lt h b)

theorem above (hn : Fintype.card X < 2^n) (l : X → Z) (r : Y → Z) :
    Rect n (fun x y => r y < l x) :=
  rankCost hn (fun x => OrderDual.toDual (l x)) _ (fun _ _ _ h b => lt_of_lt_of_le b h)

theorem product_lt (hn : Fintype.card X < 2^n) (l : X → ℝ) (r : Y → ℝ)
    (h : ∀ y, 0 ≤ r y) (D : ℝ) : Rect n (fun x y => l x * r y < D) :=
  rankCost hn l _ (fun _ _ y he e => lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (h y)) e)

theorem product_gt (hn : Fintype.card X < 2^n) (l : X → ℝ) (r : Y → ℝ)
    (h : ∀ y, 0 ≤ r y) (D : ℝ) : Rect n (fun x y => D < l x * r y) :=
  rankCost hn (fun x => OrderDual.toDual (l x)) _
    (fun _ _ y he e => lt_of_lt_of_le e (mul_le_mul_of_nonneg_right he (h y)))


end
end Erdos287.Scheme13Comparator
