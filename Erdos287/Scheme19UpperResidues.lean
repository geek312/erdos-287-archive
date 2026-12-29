import Erdos287.Scheme19UpperRows
import Erdos287.Scheme19APResidues

namespace Erdos287.Scheme19Upper
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 900000
variable {m D i j k l : ℕ}

open Scheme18AP ArithmeticFunction

theorem ap_digit_surj {t : ℕ} (hm : 0 < m) (ht : t < m^2) :
    ∃ i < m, ∃ j < m, i+t = m-1 + m*j := by
  refine ⟨m-1-t%m,by omega,t/m, (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [←sq]),?_⟩
  have u := Nat.mod_add_div t m
  have v := Nat.mod_lt t hm
  omega

theorem ap_common_zero (R : Rows m) {p : ℕ} (hi : i < m) (hj : j < m)
    (eq : ((R.x+R.A*i:ℕ):ZMod p) = ((R.y+R.B*j:ℕ):ZMod p)) :
    ((R.x+R.A*i:ℕ):ZMod p) = 0 ∧ ((R.y+R.B*j:ℕ):ZMod p) = 0 := by
  have z : (i,j) ∈ pairs m := mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩
  have e := congrArg (fun k : ℕ => (k:ZMod p)) (R.gap (i,j) z)
  change ((R.x+R.A*i+R.h (i,j):ℕ):ZMod p) = ((R.y+R.B*j:ℕ):ZMod p) at e
  rw [Nat.cast_add,eq] at e
  have dvd := (ZMod.natCast_eq_zero_iff _ _).mp (add_eq_left.mp e)
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd.trans (R.good _ z))
  exact ⟨h,eq.symm.trans h⟩

theorem ap_unique_residue {p a x : ℕ} (hp : p.Prime) (ha : ¬p ∣ a)
    (hi : i < p) (hj : j < p)
    (eq : ((x+a*i:ℕ):ZMod p) = ((x+a*j:ℕ):ZMod p)) : i = j := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.cast_add,Nat.cast_mul,add_right_inj] at eq
  have n : (a:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr ha
  have e := congrArg ZMod.val (mul_left_cancel₀ n eq)
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at e

/-- The m² consecutive gap digits imply a quadratic prime obstruction
for the radix ratio, irrespective of the offset. -/
theorem ap_radix_obstruction (R : Rows m) (ratio : R.B = m*R.A)
    {p : ℕ} (hp : p.Prime) (h : 2*p ≤ m^2) : p ∣ R.A*R.B := by
  by_cases sm : p ≤ m
  · exact prime_obstruction R hp sm
  let : Fact p.Prime := ⟨hp⟩
  by_contra bad
  have am : ¬ p ∣ R.A := fun d => bad (dvd_mul_of_dvd_left d _)
  have bm : ¬ p ∣ R.B := fun d => bad (dvd_mul_of_dvd_right d _)
  have an : (R.A:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr am
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e] at h; norm_num at h; omega)
  let t : ZMod p := ((R.x:ZMod p) + R.A*((m-1:ℕ):ZMod p) - R.y)/R.A
  have exist (u : ℕ) (small : u < m^2) (same : (u:ZMod p) = t) :
      ∃ i < m, ∃ j < m, i+u = m-1 + m*j ∧
        ((R.x+R.A*i:ℕ):ZMod p) = 0 ∧ ((R.y+R.B*j:ℕ):ZMod p) = 0 := by
    obtain ⟨i,hi,j,hj,d⟩ := ap_digit_surj mp small
    refine ⟨i,hi,j,hj,d,ap_common_zero R hi hj ?_⟩
    have e := congrArg (fun n : ℕ => (n:ZMod p)) d
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul] at e
    have f : (u:ZMod p)*R.A = (R.x:ZMod p) + R.A*((m-1:ℕ):ZMod p) - R.y :=
      (eq_div_iff an).mp same
    rw [ratio,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    linear_combination (R.A:ZMod p)*e - f
  have v := t.val_lt
  obtain ⟨i,hi,j,hj,d,a,b⟩ := exist t.val (by omega) (ZMod.natCast_zmod_val t)
  obtain ⟨k,hk,l,hl,e,c,g⟩ := exist (t.val+p) (by omega) (by simp)
  have ik := ap_unique_residue hp am (by omega : i < p) (by omega : k < p) (a.trans c.symm)
  have jl := ap_unique_residue hp bm (by omega : j < p) (by omega : l < p) (b.trans g.symm)
  subst k l
  omega

theorem ap_radix_theta (R : Rows m) (ratio : R.B = m*R.A) :
    Chebyshev.theta ((m^2/2:ℕ):ℝ) ≤ log ((R.A*R.B:ℕ):ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log,←vonMangoldt_sum]
  have ap := Nat.mul_pos R.a R.b
  apply le_trans (b:=∑ p ∈ (m^2/2).primesLE, vonMangoldt p)
  · exact le_of_eq (sum_congr rfl fun p hp => (vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2).symm)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro p h
  obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp h
  exact Nat.mem_divisors.mpr ⟨ap_radix_obstruction R ratio hp (by omega),ap.ne'⟩

end
end Erdos287.Scheme19Upper
