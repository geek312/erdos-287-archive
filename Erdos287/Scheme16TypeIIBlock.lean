import Erdos287.Scheme16DivHarmonic
import Erdos287.Scheme16TypeIIPair
namespace Erdos287.Scheme16TypeII
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 500000

open Scheme16Div
variable {x : Entry} {A r V H T : ℕ} {S : Finset Entry}

theorem mem_block {y : Entry} (h : y ∈ block A r S x) :
    y ∈ S ∧ key A r y = key A r x ∧ y.n = x.n ∧ y.m = x.m := by
  simpa only [block,mem_filter,pair,Prod.mk.injEq] using h

theorem diff_count (ha : 0 < A) (hr : 0 < r) (rows : ∀ x ∈ S, Off V H T x)
    (hx : x ∈ S) (hn : H ≤ 2*x.n) (ne : x.n ≠ x.m) :
    ((block A r S x).card:ℝ) ≤ 3 * (x.n.gcd x.m : ℝ) * (Nat.dist x.n x.m).divisors.card := by
  let g := x.n.gcd x.m
  let c := x.n/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (rows _ hx).np
  have cp : 0 < c := Nat.div_pos (Nat.le_of_dvd (rows _ hx).np (Nat.gcd_dvd_left x.n x.m)) gp
  have ul : H / c + 1 ≤ 3 * g := by
    have a : H / c ≤ 2 * g := by
      apply Nat.le_of_mul_le_mul_right _ cp
      rw [mul_assoc,show g*c = x.n from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      exact (Nat.div_mul_le_self H c).trans hn
    omega
  refine (box_card _ (range (H / c + 1)) (fun y => y.h/c) Entry.t
    (fun _ => Nat.dist x.n x.m) ?_ ?_ ?_ (fun _ _ => le_rfl)).trans ?_
  rotate_left 3
  · rw [card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ul) (Nat.cast_nonneg _)
  · intro y hy
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (rows y (mem_block hy).1).hh))
  · intro y hy
    obtain ⟨u,_,n,m⟩ := mem_block hy
    exact Nat.mem_divisors.mpr ⟨by rw [← n,← m];exact (rows _ u).step,
      (Nat.dist_pos_of_ne ne).ne'⟩
  intro y hy z hz he ht
  obtain ⟨u,i,n,m⟩ := mem_block hy
  obtain ⟨v,j,l,_⟩ := mem_block hz
  have line := line_of ha hr (rows _ u) (rows _ v) (j.trans i.symm)
    (Prod.ext (l.trans n.symm) ht.symm)
  apply bucket_inj (rows _ u).np line
  rw [n,m]
  exact he

theorem same_count (ha : 0 < A) (hr : 0 < r) (rows : ∀ x ∈ S, Off V H T x)
    (hx : x ∈ S) (eq : x.n = x.m) :
    ((block A r S x).card:ℝ) ≤ H * ((x.t.divisors.card:ℝ) * (Nat.dist x.h x.k).divisors.card) := by
  have step (y : Entry) (hy : y ∈ S) (e : y.n = y.m) :
      det y = Nat.dist y.h y.k * y.n ∧ 0 < Nat.dist y.h y.k := by
    have p := (rows _ hy).pos
    rw [←e] at p
    have a : y.k < y.h := Nat.lt_of_mul_lt_mul_right p
    rw [det,←e,Nat.dist_comm,Nat.dist_eq_sub_of_le a.le,Nat.sub_mul]
    exact ⟨rfl,Nat.sub_pos_of_lt a⟩
  refine (box_card _ (Icc 1 H) Entry.h Entry.t (fun _ => x.t*Nat.dist x.h x.k)
    ?_ ?_ ?_ (fun _ _ => card_mul_real _ _)).trans_eq ?_
  rotate_left 3
  · rw [Nat.card_Icc,Nat.add_sub_cancel]
  · intro y hy
    have b := rows _ (mem_block hy).1
    exact mem_Icc.mpr ⟨b.hp,b.hh⟩
  · intro y hy
    obtain ⟨u,i,n,m⟩ := mem_block hy
    have v := (products ha hr i).1
    rw [(step y u (n.trans (eq.trans m.symm))).1,(step x hx eq).1,n,
      ← mul_assoc,← mul_assoc] at v
    exact Nat.mem_divisors.mpr ⟨by rw [← Nat.mul_right_cancel (rows _ hx).np v];exact dvd_mul_right _ _,
      (Nat.mul_pos (rows _ hx).tp (step x hx eq).2).ne'⟩
  intro y hy z hz he ht
  obtain ⟨u,i,n,_⟩ := mem_block hy
  obtain ⟨v,j,l,_⟩ := mem_block hz
  have line := line_of ha hr (rows _ u) (rows _ v) (j.trans i.symm)
    (Prod.ext (l.trans n.symm) ht.symm)
  exact line.unique (rows _ u).np he

end
end Erdos287.Scheme16TypeII
