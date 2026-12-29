import Erdos287.Scheme16Endpoints

/-! A row at the first prime power above the square root. Localization is imposed on the rational cofactor sum, so its terms may have nonunit denominators. -/
namespace Erdos287.Scheme16Extension
open Filter Finset Real Scheme14 Scheme14Digit Scheme15Completion
noncomputable section
set_option maxHeartbeats 1200000

def tier (M p : ℕ) := p^(Nat.log p (Nat.sqrt M)+1)

def selection (M p : ℕ) (A : Finset ℕ) := A.filter (fun n => tier M p ∣ n)

def rowSum (M p : ℕ) (A : Finset ℕ) :=
  ∑ n ∈ selection M p A, (((n / tier M p:ℕ):ℚ))⁻¹

def HighRows (M : ℕ) (A : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ (rowSum M p A / p).den

variable {M p k : ℕ} {A B : Finset ℕ} {q : ℚ}

/-- Exact p-local form of the denominator bound. -/
theorem local_den (hp : p.Prime) :
    ¬ p ∣ (((p:ℚ)^k)*q).den ↔ q.den.factorization p ≤ k := by
  have pk : p^k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have shift (d : ℕ) (hd : d ≠ 0) :
      (((p:ℚ)^k)*q).den ∣ d ↔ q.den ∣ p^k*d := by
    rw [grid (Nat.pos_of_ne_zero hd), grid (Nat.pos_of_ne_zero (mul_ne_zero pk hd)),
      Nat.cast_mul,Nat.cast_pow,mul_comm ((p:ℚ)^k) d,mul_assoc]
  constructor
  · intro h
    have r := (shift _ (Rat.den_ne_zero _)).mp (dvd_refl _)
    have l := (Nat.factorization_le_iff_dvd q.den_ne_zero (mul_ne_zero pk
      (Rat.den_ne_zero _))).mpr r p
    rw [Nat.factorization_mul pk (Rat.den_ne_zero _),Finsupp.add_apply,
      Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd h,add_zero] at l
    exact l
  intro h
  obtain ⟨d,e⟩ := Nat.ordProj_dvd q.den p
  change q.den = p^(q.den.factorization p)*d at e
  have hd : d ≠ 0 := by
    intro f
    exact q.den_ne_zero (by rw [e,f,mul_zero])
  have qd : q.den ∣ p^k*d := by
    rw [e]
    exact mul_dvd_mul_right (pow_dvd_pow p h) d
  intro dv
  obtain ⟨u,r⟩ := dv.trans ((shift d hd).mpr qd)
  have bad : p^(q.den.factorization p + 1) ∣ q.den :=
    ⟨u,by conv_lhs => rw [e,r]
          rw [pow_succ,mul_assoc]⟩
  exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization q.den_ne_zero).mp bad)

theorem row_identity (hp : p.Prime) (M : ℕ) (A : Finset ℕ) :
    rowSum M p A / p =
      (p:ℚ)^(Nat.log p (Nat.sqrt M))*mass (selection M p A) := by
  rw [rowSum,mass,sum_div,mul_sum]
  apply sum_congr rfl
  intro n hn
  have t : 0 < tier M p := pow_pos hp.pos _
  obtain ⟨j,rfl⟩ := (mem_filter.mp hn).2
  rw [Nat.mul_div_cancel_left _ t,Nat.cast_mul,tier,Nat.cast_pow,pow_succ]
  have pp : 0 < (p:ℚ) := Nat.cast_pos.mpr hp.pos
  rw [mul_inv_rev,mul_inv_rev,div_eq_mul_inv]
  field_simp

end
end Erdos287.Scheme16Extension
