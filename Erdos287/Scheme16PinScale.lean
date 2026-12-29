import Erdos287.Scheme16PinBinary

/-! Row choices and a scaled correction grid. -/
namespace Erdos287.Scheme16Pin
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
noncomputable section
set_option maxHeartbeats 1500000

variable {M d N : ℕ}

structure Scale (M d N : ℕ) : Prop where
  low : Nat.sqrt M < d
  high : d ≤ 6*Nat.sqrt M
  eq : M/d = N
  cap : N ≤ Nat.sqrt M
  rise : Nat.sqrt M ≤ 6*N+6
  smooth : M ≤ N^3
  pos : 0<N
  even : Even d
  grid : d*Nat.lcmUpto (cut N) ∣ Nat.lcmUpto (Nat.sqrt M)
  avoid : ∀ t p b j : ℕ, p.Prime → t = p^(b+1) → j ∣ Nat.lcmUpto (cut N) → ¬d ∣ t*j

theorem lcm_product {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    Nat.lcmUpto a * Nat.lcmUpto b ∣ Nat.lcmUpto (a*b) := by
  apply (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (Nat.lcmUpto_ne_zero a) (Nat.lcmUpto_ne_zero b)) (Nat.lcmUpto_ne_zero _)).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _),
      Finsupp.add_apply, Nat.factorization_lcmUpto _ hp,
      Nat.factorization_lcmUpto _ hp,Nat.factorization_lcmUpto _ hp]
  apply Nat.le_log_of_pow_le hp.one_lt
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ ha.ne') (Nat.pow_log_le_self _ hb.ne')

theorem no_overlap {k : ℕ} (lo : cut N < 2^(k+1)) {t p b j : ℕ}
    (hp : p.Prime) (ht : t = p^(b+1)) (hj : j ∣ Nat.lcmUpto (cut N)) :
    ¬ 6^(k+1) ∣ t*j := by
  intro h
  rw [ht,show (6:ℕ) = 2*3 by decide,mul_pow] at h
  by_cases e : p = 2
  · have c : (3^(k+1)).Coprime (p^(b+1)) := by
      rw [e]; exact ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    have d := (dvd_mul_left (3^(k+1)) (2^(k+1))).trans h
    exact higher_power Nat.prime_three
      (lo.trans_le (Nat.pow_le_pow_left (by decide) _)) ((c.dvd_of_dvd_mul_left d).trans hj)
  · have c : (2^(k+1)).Coprime (p^(b+1)) :=
      ((hp.coprime_iff_not_dvd.mpr
        (fun a => e ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp a))).symm.pow_left _).pow_right _
    exact higher_power Nat.prime_two lo
      ((c.dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans h)).trans hj)

theorem scales : ∀ᶠ M : ℕ in atTop, ∃ d N : ℕ, Scale M d N := by
  filter_upwards [eventually_ge_atTop ((6^10)^2)] with M hM
  let S := Nat.sqrt M
  let k := Nat.log 6 S
  let d := 6^(k+1)
  let N := M/d
  have sb : 6^10 ≤ S := Nat.le_sqrt'.mpr hM
  have sl : 1000 ≤ S := by omega
  have sp : 0 < S := by omega
  have kl : 10 ≤ k := Nat.le_log_of_pow_le (by decide) sb
  have dp : 0<d := by unfold d; positivity
  have dl : S < d := Nat.lt_pow_succ_log_self (by decide) S
  have du : d ≤ 6*S := by
    unfold d; rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ sp.ne')
  have mu : M < (S+1)*(S+1) := Nat.lt_succ_sqrt M
  have ml : S*S ≤ M := Nat.sqrt_le M
  have nu : N ≤ S := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dp).mpr
      (mu.trans_le (Nat.mul_le_mul_left (S+1) dl)))
  have nn : M < (N+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (lt_add_one N)
  have su : S ≤ 6*N+6 := by
    have t : S*S < (6*N+6)*S := by
      calc
        _ < _ := ml.trans_lt nn
        _ ≤ (N+1)*(6*S) := Nat.mul_le_mul_left _ du
        _ = _ := by ring
    exact (Nat.lt_of_mul_lt_mul_right t).le
  have np : 100 ≤ N := by omega
  have fit : M ≤ N^3 := by
    calc
      _ ≤ _ := mu.le
      _ ≤ (10*N)*(10*N) := Nat.mul_le_mul (by omega) (by omega)
      _ = N^2*100 := by ring
      _ ≤ N^2*N := Nat.mul_le_mul_left _ np
      _ = _ := (pow_succ _ 2).symm
  have cp : 0 < cut N := Nat.le_floor (by
    push_cast
    exact one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num))
  have ct : cut N ^ 10 ≤ N := by
    have v : (cut N:ℝ)^10 ≤ (N:ℝ) := by
      refine (pow_le_pow_left₀ (by positivity)
        (show (cut N:ℝ) ≤ (N:ℝ)^((1:ℝ)/10) from Nat.floor_le (by positivity)) 10).trans ?_
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    exact_mod_cast v
  have c : 6*cut N ≤ 2^(k+1) := by
    apply (Nat.pow_le_pow_iff_left (show 10≠0 by decide)).mp
    calc
      _ = 6^10*cut N^10 := mul_pow _ _ _
      _ ≤ 6^(k+1)*6^(k+1) := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (by omega)) (ct.trans (nu.trans dl.le))
      _ = (6*6)^(k+1) := (mul_pow ..).symm
      _ ≤ (2^10)^(k+1) := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul,Nat.mul_comm, pow_mul]
  have v : 3^(k+1)*cut N ≤ S := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0<6 by decide)
    calc
      _ = 3^(k+1)*(6*cut N) := by ring
      _ ≤ 3^(k+1)*2^(k+1) := Nat.mul_le_mul_left _ c
      _ = d := (mul_pow _ _ _).symm
      _ ≤ _ := du
  have dv : d ∣ Nat.lcmUpto (3^(k+1)) := by
    change (2*3)^(k+1) ∣ _
    rw [mul_pow]
    exact (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
      (member_lcm (show 0 < _ by positivity) (Nat.pow_le_pow_left (by decide) _))
      (member_lcm (show 0 < _ by positivity) le_rfl)
  refine ⟨d,N,dl,du,rfl,nu,su,fit,by omega,?_,?_,?_⟩
  · exact even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans (dvd_pow_self _ (by omega)))
  · exact (Nat.mul_dvd_mul dv (dvd_refl _)).trans ((lcm_product (by positivity) cp).trans (mono_lcm v))
  · intro t p b j
    exact no_overlap (by omega)

end
end Erdos287.Scheme16Pin

