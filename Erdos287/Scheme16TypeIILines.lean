import Erdos287.Scheme16TypeIIDefs
namespace Erdos287.Scheme16TypeII
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 500000

variable {V H T A r : ℕ} {D : ℝ} {x y : Entry}

theorem products (ha : 0 < A) (hr : 0 < r) (eq : key A r y = key A r x) :
    y.t * det y = x.t * det x ∧ y.n*y.m = x.n*x.m := by
  simp only [key,Prod.mk.injEq] at eq
  exact ⟨Nat.mul_left_cancel (by positivity : 0 < 2*A) eq.1,Nat.mul_left_cancel hr eq.2.1⟩

theorem labels_bound (ha : 0 < A) (hr : 0 < r) (th : T*H ≤ V) (bd : Budget V H D)
    (S : Finset Entry) (rows : ∀ x ∈ S, Off V H T x) (k : ℕ × ℕ × ℕ) :
    (((S.filter (fun x => key A r x = k)).image coarse).card:ℝ) ≤ D^2 := by
  by_cases hv : (S.filter (fun x => key A r x = k)).Nonempty
  · obtain ⟨x,hx⟩ := hv
    obtain ⟨h,e⟩ := mem_filter.mp hx
    have b := rows _ h
    have sub : (S.filter (fun x => key A r x = k)).image coarse ⊆
        (x.n*x.m).divisors ×ˢ (x.t*det x).divisors := by
      intro c hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      obtain ⟨u,v⟩ := products ha hr ((mem_filter.mp hy).2.trans e.symm)
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,(Nat.mul_pos b.np b.mp).ne'⟩,
        Nat.mem_divisors.mpr ⟨?_,(Nat.mul_pos b.tp (Nat.sub_pos_of_lt b.pos)).ne'⟩⟩
      · rw [←v];exact dvd_mul_right _ _
      · rw [←u];exact dvd_mul_right _ _
    have v : x.t*det x ≤ V*V := by
      refine (Nat.mul_le_mul b.tt ((Nat.sub_le _ _).trans (Nat.mul_le_mul b.hh b.mv))).trans ?_
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ th
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
    rw [card_product,Nat.cast_mul,sq]
    exact mul_le_mul (bd.tau _ (Nat.mul_le_mul b.nv b.mv)) (bd.tau _ v)
      (Nat.cast_nonneg _) bd.nonneg
  rw [not_nonempty_iff_eq_empty.mp hv,image_empty,card_empty,Nat.cast_zero]
  exact sq_nonneg _

structure Line (x y : Entry) : Prop where
  n : x.n = y.n
  m : x.m = y.m
  t : x.t = y.t
  eq : x.h*x.m + y.k*x.n = y.h*x.m + x.k*x.n

theorem line_of (ha : 0 < A) (hr : 0 < r) (b : Off V H T x) (c : Off V H T y)
    (eq : key A r y = key A r x) (e : coarse y = coarse x) : Line x y := by
  obtain ⟨i,j⟩ := products ha hr eq
  have n : x.n = y.n := congrArg Prod.fst e.symm
  have t : x.t = y.t := congrArg Prod.snd e.symm
  have m : x.m = y.m := Nat.mul_left_cancel b.np (by rw [← j,n])
  rw [← t] at i
  have h : det y = det x := Nat.mul_left_cancel b.tp i
  have p := b.pos
  have q := c.pos
  unfold det at h
  rw [←n,←m] at h q
  exact ⟨n,m,t,by omega⟩

theorem Line.unique (h : Line x y) (p : 0 < x.n) (a : x.h = y.h) : x = y := by
  have t := h.eq
  rw [a] at t
  exact Entry.ext h.n h.m a (Nat.mul_right_cancel p (Nat.add_left_cancel t).symm) h.t

theorem Line.divides (h : Line x y) :
    x.n ∣ Nat.dist x.h y.h * x.m := by
  rw [← Nat.dist_mul_right]
  have a : x.n ∣ x.h*x.m - y.h*x.m := by
    rw [show x.h*x.m - y.h*x.m = x.k*x.n - y.k*x.n by have := h.eq;omega]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
  have b : x.n ∣ y.h*x.m - x.h*x.m := by
    rw [show y.h*x.m - x.h*x.m = y.k*x.n - x.k*x.n by have := h.eq;omega]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
  exact dvd_add a b

end
end Erdos287.Scheme16TypeII
