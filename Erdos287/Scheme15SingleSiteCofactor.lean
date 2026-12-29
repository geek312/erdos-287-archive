import Erdos287.Scheme14NineLock
import Erdos287.Scheme14Force

/-! The log cost of sampling comes from the product. The large prime
divisor at a site costs only that site's height. -/
namespace Erdos287.Scheme15
open Scheme12ExplicitFar Scheme13ClosedGRHFar Erdos287GapTheory
open private lcmUpTo_eq from Erdos287.SharedBasic
noncomputable section
set_option maxHeartbeats 1200000

theorem cofactor_bound {M p v D q z Δ : ℕ} {a : ℝ} (hp : 0 < p)
    (ha : 0 < a) (hd : 0 < Δ) (dv : Δ ≤ q) (hz : a*M ≤ z)
    (eq : q*z = v*p) (hv : v ≤ D) :
    M / p ≤ ⌊(D:ℝ)/(a*Δ)⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ (by positivity : 0 < a*Δ)).mpr
  have l : ((M / p : ℕ):ℝ)*p ≤ M := by exact_mod_cast Nat.div_mul_le_self M p
  have r : (Δ:ℝ)*z ≤ (D:ℝ)*p := by
    exact_mod_cast (Nat.mul_le_mul_right z dv).trans (eq.le.trans (Nat.mul_le_mul_right p hv))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hp : (0:ℝ) < p)
  calc
    _ = (Δ:ℝ) * (a * (((M / p : ℕ):ℝ)*p)) := by ring
    _ ≤ (Δ:ℝ) * z := by gcongr; exact (mul_le_mul_of_nonneg_left l ha.le).trans hz
    _ ≤ _ := r

theorem site_large {v D U Δ n M : ℕ} (hv : v ≤ D) (dv : v ∣ U*Δ)
    (dp : 0 < Δ) (sm : M < U*n) : M < D * (U*Δ/v*n+1) := by
  refine sm.trans_le ?_
  calc
    U*n ≤ (U*Δ)*n := Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right _ dp)
    _ = v*(U*Δ/v*n) := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' dv]
    _ ≤ _ := Nat.mul_le_mul hv (Nat.le_succ _)

theorem site_threshold {D M p : ℕ} (pp : 0 < p)
    (bound : M < D*p) (size : D * BThreshold D ≤ M) : B (M/p) < p := by
  have lo : M/p < D := (Nat.div_lt_iff_lt_mul pp).mpr bound
  have hi : BThreshold D < p := Nat.lt_of_mul_lt_mul_left (size.trans_lt bound)
  exact (B_mono lo.le).trans_lt (by simpa only [BThreshold,lcmUpTo_eq,B] using hi)

theorem stage_estimate {D U N e : ℕ} (hp : 0 < D)
    (hu : U ≤ 2^e) (hn : N ≤ 2^e) :
    10000*(D+U+1)+U*(N+BThreshold D+1) + D*BThreshold D ≤ 2^(2*e+8*D+20) := by
  have dn := (Nat.lt_two_pow_self (n:=D)).le
  have b := (threshold_le hp).trans (Nat.mul_le_mul_right _ dn)
  rw [← pow_add,show D+5*D=6*D by omega] at b
  let W := 2^(2*e+8*D)
  have le {k : ℕ} (h : k ≤ 2*e+8*D) : 2^k ≤ W := Nat.pow_le_pow_right (by decide) h
  have db := (Nat.mul_le_mul dn b)
  have ub := Nat.mul_le_mul hu b
  have un := Nat.mul_le_mul hu hn
  rw [← pow_add] at db ub un
  have a := db.trans (le (by omega))
  have c := ub.trans (le (by omega))
  have d := un.trans (le (by omega))
  have f := dn.trans (le (by omega))
  have g := hu.trans (le (by omega))
  have u : 1 ≤ W := pow_pos (by decide : 0 < (2:ℕ)) _
  rw [Nat.mul_add U,Nat.mul_add U,Nat.mul_one,pow_add _ (2*e+8*D)]
  change _ ≤ W * 1048576
  omega

theorem raise_two {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h

theorem upper_power {h : ℕ} (hh : 30 ≤ h) :
    2^(240000+10) ≤ tower h :=
  raise_two (le_trans (by decide : 240000+10 ≤ (2:ℕ)^30) (raise_two hh))

theorem room {D e H : ℕ} (a : 2^(e+10) ≤ H) (b : 2^256 * D ≤ H) :
    2*(2^e)+8*D+20 ≤ H := by
  rw [pow_add] at a
  have l : 256*D ≤ H := (Nat.mul_le_mul_right _ (by decide : 256 ≤ 2^256)).trans b
  have c : 0 < (2:ℕ)^e := pow_pos (by decide) _
  omega

theorem stage_symbolic {h t u D U M : ℕ} (hp : 0 < D)
    (hd : 2^256*D ≤ tower h) (hu : U ≤ tower u)
    (hh : 2^(u+10) ≤ tower h) (ht : t ≤ u) (hx : 2^tower h ≤ M) :
    10000*(D+U+1)+U*(tower t+BThreshold D+1) + D*BThreshold D ≤ M :=
  (stage_estimate (e:=2^u) hp hu (tower_mono ht)).trans ((raise_two (room hh hd)).trans hx)

theorem stage_onset {h t D U M : ℕ} (hp : 0 < D)
    (hd : 2^256*D ≤ tower h) (hu : U ≤ tower 240000)
    (hh : 30 ≤ h) (ht : t ≤ 240000) (hx : 2^tower h ≤ M) :
    10000*(D+U+1)+U*(tower t+BThreshold D+1) + D*BThreshold D ≤ M := by
  exact stage_symbolic hp hd hu (upper_power hh) ht hx

theorem slack_step {D h h' : ℕ} (hd : D ≤ tower h) (he : 8 ≤ h) (hf : h+1 ≤ h') :
    2^256*D ≤ tower h' := by
  have a : 2^256 ≤ tower h := raise_two
    ((by decide : 256 ≤ (2:ℕ)^8).trans (raise_two he))
  exact (Nat.mul_le_mul a hd).trans (Scheme14NineGrid.tower_of_square (le_refl (tower h)) hf)

theorem far_onset {D U X : ℕ} (hp : 0 < D) (hd : D ≤ tower 4389) (hu : U ≤ tower 5262)
    (hx : 2^tower 4390 ≤ X) :
    10000*(D+U+1)+U*(tower 40000+BThreshold D+1) ≤ X := by
  have slack : 2^256*D ≤ tower 4390 := slack_step hd (by decide) (by decide)
  exact (Nat.le_add_right _ (D*BThreshold D)).trans (stage_onset (t:=40000) hp slack
    (hu.trans (tower_mono (by decide))) (by decide) (by decide) hx)

end
end Erdos287.Scheme15

