import Erdos287.Scheme16LongEntries

namespace Erdos287.Scheme16Long
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 1250000

variable {R H Q D A u l : ℕ} {S : Finset Entry}

theorem compatible_count (all : ∀ x ∈ S, Row R H D x) (qp : 0 < Q) (qd : Q ≤ D)
    (hp : 0 < H) (a b : ℕ) :
    ((S.filter (fun x => pair x = (a,b))).card:ℝ) ≤
      6*(H:ℝ)^2*(1/(Q:ℝ)+1/(H:ℝ)) := by
  have dp := qp.trans_le qd
  let T := S.filter (fun x => pair x = (a,b))
  have card : T.card ≤ ((range (2*H+1)) ×ˢ (range (2*H/Q+1))).card := by
    apply card_le_card_of_injOn (fun x => (x.h,x.k/D))
    · intro x hx
      have h := all x (mem_filter.mp hx).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.hh),mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.div_le_div_right h.kh).trans (Nat.div_le_div_left qd qp)))⟩
    intro x hx y hy e
    exact class_inj dp (all x (mem_filter.mp hx).1) (all y (mem_filter.mp hy).1)
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
  rw [card_product,card_range,card_range] at card
  have xy : (0:ℝ) < Q := by exact_mod_cast qp
  have yp : (0:ℝ) < H := by exact_mod_cast hp
  have coarse : (2*(H:ℝ)+1) ≤ 3*(H:ℝ) := by exact_mod_cast (show 2*H+1≤3*H by omega)
  have frac : (↑(2*H/Q:ℕ):ℝ) ≤ 2*(H:ℝ)/Q :=
    (le_div_iff₀ xy).mpr (by exact_mod_cast Nat.div_mul_le_self (2*H) Q)
  refine (Nat.cast_le.mpr card).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul coarse (show (↑(2*H/Q:ℕ):ℝ)+1 ≤ 2*(H:ℝ)/Q+2 by linarith)
    (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by field_simp;ring)

theorem labels (all : ∀ x ∈ S, Row R H D x) (lp : 0 < l) (k : ℕ × ℕ × ℕ) :
    (((S.filter (fun x => key A u l x = k)).image pair).card:ℝ) ≤ tau (k.2.2 / l^2) := by
  let T := (S.filter (fun x => key A u l x = k)).image pair
  have eq (x : Entry) (h : key A u l x = k) : k.2.2 / l^2 = x.a * x.b := by
    rw [← h]
    exact Nat.mul_div_cancel_left _ (by positivity : 0 < l^2)
  have live (p : ℕ × ℕ) (hp : p ∈ T) :
      0 < p.1 ∧ 0 < p.2 ∧ k.2.2 / l^2 = p.1*p.2 := by
    obtain ⟨x,h,rfl⟩ := mem_image.mp hp
    have a := all x (mem_filter.mp h).1
    exact ⟨a.ap,a.bp,eq x (mem_filter.mp h).2⟩
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro p h
    obtain ⟨a,b,c⟩ := live _ h
    rw [c]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos a b).ne'⟩
  intro p hp q hq e
  obtain ⟨a,_,c⟩ := live _ hp
  have d := (live _ hq).2.2
  rw [← e] at d
  exact Prod.ext e (Nat.eq_of_mul_eq_mul_left a (c.symm.trans d))

end
end Erdos287.Scheme16Long
