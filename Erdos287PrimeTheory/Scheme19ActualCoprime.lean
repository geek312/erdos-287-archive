import Erdos287PrimeTheory.Scheme18UnconditionalMobius
import Erdos287PrimeTheory.EbadiPareto

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open Erdos287PrimeTheory.Fusion
def mixedMain (U D t : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 U with a.Coprime (2*D), (μ a:ℝ) * t.totient / (t*a).totient

theorem mixed_prime_step (U D t p : ℕ) (hp : p.Prime) (ht : 0 < t) (fresh : ¬ p ∣ t) :
    (p:ℝ)*mixedMain U D (p*t) =
      (p-1:ℝ)*mixedMain U D t + mixedMain U (D*p) t := by
  unfold mixedMain
  simp only [sum_filter, mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have al := (mem_Icc.mp ha).1
  have tp : 0 < ((t*a).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by positivity))
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  simp only [←mul_assoc 2 D p, Nat.coprime_mul_iff_right (m:=2*D) (n:=p)]
  by_cases adm : a.Coprime (2*D)
  · rw [if_pos adm,if_pos adm,Nat.totient_mul_of_prime_of_not_dvd hp fresh,
      Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one, mul_assoc p t a]
    by_cases dv : p ∣ a
    · have bad : ¬a.Coprime p := fun h => hp.coprime_iff_not_dvd.mp h.symm dv
      rw [if_neg (show ¬(a.Coprime (2*D) ∧ a.Coprime p) from fun h => bad h.2),Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right dv t),
        Nat.cast_mul]
      field_simp
      ring
    · have nd : ¬p ∣ t*a := fun h => (hp.dvd_mul.mp h).elim fresh dv
      rw [if_pos (And.intro adm (hp.coprime_iff_not_dvd.mpr dv).symm),Nat.totient_mul_of_prime_of_not_dvd hp nd,
        Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
      have pp' : 0 < (p:ℝ)-1 := by linarith
      field_simp
      ring
  · simp only [if_neg adm,if_neg (show ¬(a.Coprime (2*D) ∧ a.Coprime p) from fun h => adm h.1),mul_zero,add_zero]

theorem mixed_dvd_step (U D t p : ℕ) (hp : p.Prime) (dv : p ∣ t) :
    mixedMain U D (p*t) = mixedMain U D t := by
  unfold mixedMain
  apply sum_congr rfl
  intro a _
  rw [mul_assoc p t a,Nat.totient_mul_of_prime_of_dvd hp dv,
    Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_left dv a),
    Nat.cast_mul,Nat.cast_mul,←mul_assoc,mul_comm _ (p:ℝ),mul_assoc]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)

theorem mixed_convex_bound {U Y : ℕ} {L : ℝ}
    (bd : ∀ d ∈ Icc 1 Y, |coprimeMain U d| ≤ L)
    (t D : ℕ) (tp : 0 < t) (dp : 0 < D) (size : D*t ≤ Y) :
    |mixedMain U D t| ≤ L := by
  induction t using Nat.strong_induction_on generalizing D with
  | h t ih =>
    by_cases h : t = 1
    · subst t
      simpa [mixedMain,coprimeMain] using bd D (mem_Icc.mpr ⟨dp,by simpa using size⟩)
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨b,rfl⟩ := dv
    have bp := Nat.pos_of_mul_pos_left tp
    have lt : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt bp
    have sm := ih b lt D bp dp ((Nat.mul_le_mul_left D lt.le).trans size)
    by_cases old : p ∣ b
    · rwa [mixed_dvd_step _ _ _ _ hp old]
    have lg := ih b lt (D*p) bp (Nat.mul_pos dp hp.pos) (by rwa [mul_assoc])
    have pp : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (p:ℝ))
    have w := abs_mul (p:ℝ) (mixedMain U D (p*b))
    rw [abs_of_pos (by linarith : 0 < (p:ℝ)),mixed_prime_step _ _ _ _ hp bp old] at w
    rw [←w]
    exact abs_add_le _ _ |>.trans (by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ (p:ℝ)-1)]
      linarith [mul_le_mul_of_nonneg_left sm (by linarith : 0 ≤ (p:ℝ)-1)])

end
end Erdos287PrimeTheory.Scheme19Actual
