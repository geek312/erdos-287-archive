import Erdos287.Scheme16LongEntries

namespace Erdos287.Scheme16Long
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 1250000

variable {x y : Entry} {R H D A u l : ℕ} {S : Finset Entry}

theorem line_inj (ap : 0 < A) (r : Row R H D x) (s : Row R H D y)
    (pair_eq : pair x = pair y) (ke : key A u l x = key A u l y)
    (e : x.h / (x.a / x.a.gcd x.b) = y.h / (x.a / x.a.gcd x.b)) : x = y := by
  obtain ⟨a,b⟩ := same_pair pair_eq
  have z : x.z = y.z := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*A)
    (Prod.mk.inj ke).1
  let d := x.a.gcd x.b
  have dp : 0 < d := Nat.gcd_pos_of_pos_left x.b r.ap
  have aa : d * (x.a/d) = x.a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have bb : d * (x.b/d) = x.b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have eq : x.h*x.b + y.k*x.a = y.h*x.b + x.k*x.a := by
    have t := s.law
    rw [← a,← b,← z] at t
    have := r.law
    omega
  have ee : x.h*(x.b/d) + y.k*(x.a/d) = y.h*(x.b/d) + x.k*(x.a/d) := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [mul_add,mul_add,mul_left_comm d x.h,bb,mul_left_comm d y.k,aa,
      mul_left_comm d y.h,bb,mul_left_comm d x.k,aa]
    exact eq
  have cc : x.h*(x.b/d) ≡ y.h*(x.b/d) [MOD x.a/d] := by
    apply Nat.ModEq.trans (b:=x.h*(x.b/d) + y.k*(x.a/d))
    · exact (Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)).symm
    · rw [ee]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
  have h := bucket (Nat.ModEq.cancel_right_of_coprime (Nat.coprime_div_gcd_div_gcd dp) cc) e
  rw [h] at eq
  exact Entry.ext a b h (Nat.eq_of_mul_eq_mul_right r.ap (Nat.add_left_cancel eq.symm)) z

theorem line_count (ap : 0 < A) (all : ∀ x ∈ S, Row R H D x) (hx : x ∈ S) :
    ((S.filter (fun y => key A u l y = key A u l x ∧ pair y = pair x)).card : ℝ)
      ≤ 1 + 2*(H:ℝ)*((x.a.gcd x.b:ℝ)/x.a) := by
  let d := x.a.gcd x.b
  let c := x.a/d
  have r := all x hx
  have cp : 0 < c := Nat.div_pos (Nat.le_of_dvd r.ap (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ r.ap)
  let T := S.filter fun y => key A u l y = key A u l x ∧ pair y = pair x
  have b : T.card ≤ (range (2*H/c+1)).card := by
    apply card_le_card_of_injOn (fun y => y.h/c)
    · intro y hy
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (all y (mem_filter.mp hy).1).hh))
    intro y hy z hz he
    obtain ⟨v,ky,py⟩ := mem_filter.mp hy
    obtain ⟨w,kz,pz⟩ := mem_filter.mp hz
    refine line_inj ap (all y v) (all z w) (py.trans pz.symm) (ky.trans kz.symm) ?_
    rw [(same_pair py).1,(same_pair py).2]
    exact he
  rw [card_range] at b
  refine (Nat.cast_le.mpr b).trans ?_
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  apply add_le_add_right
  have ca : (c:ℝ)*d = x.a := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left x.a x.b)
  have ax : (0:ℝ) < x.a := by exact_mod_cast r.ap
  rw [← mul_div_assoc,le_div_iff₀ ax,← ca,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self (2*H) c)
    (Nat.cast_nonneg _)

end
end Erdos287.Scheme16Long
