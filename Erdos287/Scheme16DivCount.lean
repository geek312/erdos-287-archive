import Erdos287.Scheme16DivHarmonic

/-! Counting multiples in a progression with arbitrary signed step.
The length is at least the tested modulus, so the end point cost is harmless. -/
namespace Erdos287.Scheme16Div
open Finset

theorem period {l D t : ℕ} (hl : 0 < l) (dvd : l ∣ D*t) :
    l / l.gcd D ∣ t := by
  have pos := Nat.gcd_pos_of_pos_left D hl
  apply (Nat.coprime_div_gcd_div_gcd pos).dvd_of_dvd_mul_left
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left l D) pos,
    ← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right l D)]
  exact dvd

theorem quotient_unique {i j l : ℕ} {a d : ℤ} (hl : 0 < l) (le : i ≤ j)
    (hi : l ∣ (a+d*i).natAbs) (hj : l ∣ (a+d*j).natAbs)
    (eq : i/(l/l.gcd d.natAbs) = j/(l/l.gcd d.natAbs)) : i = j := by
  let b := l/l.gcd d.natAbs
  have h := dvd_sub (Int.natCast_dvd.mpr hj) (Int.natCast_dvd.mpr hi)
  rw [show (a+d*j)-(a+d*i) = d*((j-i:ℕ):ℤ) by rw [Nat.cast_sub le]; ring,
    Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at h
  have dvd : b ∣ j-i := period hl h
  have pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hl)
  have sm : j < i+b := calc
    _ < j/b*b+b := Nat.lt_div_mul_add pos
    _ = i/b*b+b := by rw [show j/b=i/b from eq.symm]
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self i b) b
  by_contra ne
  have := Nat.le_of_dvd (show 0 < j-i by omega) dvd
  omega

theorem count {J l : ℕ} (hl : l ∈ Icc 1 J) (a d : ℤ) {A : Finset ℕ}
    (hA : A ⊆ range J) :
    ((A.filter (fun i : ℕ => l ∣ (a+d*i).natAbs)).card : ℝ) ≤
      2 * J * (l.gcd d.natAbs : ℝ) / l := by
  let g := l.gcd d.natAbs
  let b := l/g
  obtain ⟨p,lJ⟩ := mem_Icc.mp hl
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ p
  have bp : 0 < b := Nat.div_pos (Nat.le_of_dvd p (Nat.gcd_dvd_left _ _)) gp
  have lo : b ≤ J := (Nat.div_le_self l g).trans lJ
  have c : (A.filter (fun i : ℕ => l ∣ (a+d*i).natAbs)).card ≤ J/b+1 := by
    rw [← card_range (J/b+1)]
    apply card_le_card_of_injOn (fun i => i/b)
    · intro i hi
      have small := mem_range.mp (hA (mem_filter.mp hi).1)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right small.le))
    · intro i hi j hj eq
      have u := (mem_filter.mp hi).2
      have v := (mem_filter.mp hj).2
      rcases le_total i j with le|le
      · exact quotient_unique p le u v eq
      · exact (quotient_unique p le v u eq.symm).symm
  have bmul : b*g = l := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h : (J/b+1)*l ≤ 2*J*g := by
    rw [← bmul,← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [Nat.add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) lo
  rw [le_div_iff₀ (show 0 < (l:ℝ) by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right l c).trans h

end Erdos287.Scheme16Div

