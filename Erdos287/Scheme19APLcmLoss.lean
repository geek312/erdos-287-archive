import Erdos287.Scheme19APSiteSharp

namespace Erdos287.Scheme19AP
open Finset Real
noncomputable section
set_option maxHeartbeats 1300000

def aprod (x A m : ℕ) := ∏ i ∈ range m, (x+A*i)

/-- Delete the first and last point in turn and subtract. -/
theorem ap_factorial_raw (m x A L : ℕ) (mult : ∀ i ≤ m, x+A*i ∣ L) :
    aprod x A (m+1) ∣ L*m.factorial*A^m := by
  induction m generalizing x with
  | zero => simpa [aprod] using mult 0 le_rfl
  | succ k ih =>
      let J := L*k.factorial*A^k
      have front : aprod x A (k+1) ∣ J := ih x (fun i hi => mult i (by omega))
      have back : aprod (x+A) A (k+1) ∣ J := by
        apply ih
        intro i hi
        rw [show x+A+A*i = x+A*(i+1) by ring]
        exact mult _ (by omega)
      have v : aprod x A (k+1+1) ∣ J*(x+A*(k+1)) := by
        rw [aprod,prod_range_succ]
        exact Nat.mul_dvd_mul_right front _
      have u : aprod x A (k+1+1) ∣ J*x := by
        rw [aprod,prod_range_succ']
        simp only [mul_zero,add_zero,show ∀ i, x+A*(i+1) = x+A+A*i by intro i;ring]
        exact Nat.mul_dvd_mul_right back _
      have h := Nat.dvd_sub v u
      rw [←Nat.mul_sub,Nat.add_sub_cancel_left] at h
      convert h using 1
      rw [Nat.factorial_succ,pow_succ]
      unfold J
      ring

theorem ap_factorial_divisibility (m x A : ℕ) (xp : 0 < x) :
    let g := Nat.gcd x A
    rowLcm x A (m+1)*g^m ∣ aprod x A (m+1) ∧
      aprod x A (m+1) ∣ rowLcm x A (m+1)*g^m*m.factorial := by
  let g := Nat.gcd x A
  let y := x/g
  let B := A/g
  have gp : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) xp
  have eq (i : ℕ) : x+A*i = g*(y+B*i) := by
    unfold y B
    rw [Nat.left_distrib,←mul_assoc,Nat.mul_div_cancel' (show g ∣ x from Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (show g ∣ A from Nat.gcd_dvd_right _ _)]
  have e : aprod x A (m+1) = g^(m+1)*aprod y B (m+1) := by
    unfold aprod
    simp_rw [eq,prod_mul_distrib,prod_const,card_range]
  have cm (i : ℕ) (hi : i ≤ m) : x+A*i ∣ rowLcm x A (m+1) :=
    dvd_lcm (f:=fun j => x+A*j) (mem_range.mpr (by omega))
  obtain ⟨l,hl⟩ := (show g ∣ rowLcm x A (m+1) from
    (show g ∣ x from Nat.gcd_dvd_left _ _).trans (by simpa using cm 0 (by omega)))
  constructor
  · rw [e,pow_succ,mul_assoc]
    change rowLcm x A (m+1)*g^m ∣ _
    rw [mul_comm (rowLcm x A (m+1))]
    apply Nat.mul_dvd_mul_left
    apply Finset.lcm_dvd
    intro i hi
    rw [eq]
    exact Nat.mul_dvd_mul_left _ (dvd_prod_of_mem (f:=fun j => y+B*j) hi)
  · have hp : (aprod y B (m+1)).Coprime B := Nat.Coprime.prod_left
      (fun i _ => (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_div_gcd_div_gcd gp))
    have d : aprod y B (m+1) ∣ l*m.factorial := by
      apply (hp.pow_right m).dvd_of_dvd_mul_right
      apply ap_factorial_raw
      intro i hi
      have a := cm i hi
      rw [eq,hl] at a
      exact (Nat.mul_dvd_mul_iff_left gp).mp a
    change aprod x A (m+1) ∣ rowLcm x A (m+1)*g^m*m.factorial
    rw [e,hl,show g*l*g^m*m.factorial=g^(m+1)*(l*m.factorial) by ring]
    exact Nat.mul_dvd_mul_left _ d

theorem ap_log_loss (m x A : ℕ) (xp : 0 < x) :
    let g := Nat.gcd x A
    let loss := log (aprod x A (m+1)) - log (rowLcm x A (m+1))
    m*log g ≤ loss ∧ loss ≤ m*log g + log (m.factorial:ℝ) := by
  obtain ⟨u,v⟩ := ap_factorial_divisibility m x A xp
  have lp : 0 < rowLcm x A (m+1) :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun i _ => by positivity))
  have gp : 0 < Nat.gcd x A := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) xp
  have pp : 0 < aprod x A (m+1) := prod_pos (fun _ _ => by positivity)
  have fp := Nat.factorial_pos m
  have l := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos lp (pow_pos gp m)))
    (Nat.cast_le.mpr (Nat.le_of_dvd pp u))
  have r := log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos lp (pow_pos gp m)) fp) v))
  push_cast at l r
  rw [log_mul (by positivity) (by positivity),log_pow] at l
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at r
  dsimp only
  constructor <;> linarith
end
end Erdos287.Scheme19AP
