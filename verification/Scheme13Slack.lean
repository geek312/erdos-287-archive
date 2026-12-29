import verification.Scheme13Decompose
import Erdos287.Scheme13SignedLimit

/-! Charge a fixed amount of exponent slack, uniformly in the endpoint,
the presieve and every prescribed split of its new level. -/
namespace Erdos287.Scheme13Slack
open Real Finset Scheme10Far Scheme13Packets Scheme13Decompose
open Scheme13Mertens Scheme13SignedLimit Scheme13Limits
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {L x : ℝ} {N X j : ℕ} {b δ β α : ℝ}

theorem digits_bound (hx : 2 ≤ x) (hl : 1 ≤ log x) (hp : 0 ≤ L) (hu : L ≤ x) :
    2*(digits L:ℝ) ≤ 10*log x := by
  let m := ⌊L⌋₊+1
  have hm : (m:ℝ) ≤ x^2 := by
    dsimp [m]
    push_cast
    nlinarith [Nat.floor_le hp]
  have h : 0 < (m:ℝ) := by dsimp [m]; positivity
  have v := log_le_log h hm
  rw [log_pow] at v
  have u := Real.natLog_le_logb m 2
  rw [Real.logb,Nat.cast_ofNat] at u
  have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  rw [le_div_iff₀ (by linarith : 0 < log 2)] at u
  have z : (Nat.log 2 m:ℝ)*(1/2) ≤ log m :=
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans u
  change 2*((Nat.log 2 m+1:ℕ):ℝ) ≤ _
  push_cast at v ⊢
  linarith

theorem budget_le (j : ℕ) (hx : 2 ≤ x) (hl : 1 ≤ log x) (hp : 0 ≤ L) (hu : L ≤ x) :
    budget j L ≤ 10^(3*j+4)*(log x)^(3*j+4) := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (digits_bound hx hl hp hu) _

theorem level_lift (hN : 1 ≤ (N:ℝ)) (hX : N ≤ X) (hb : 0 < b) (hβ : b < β)
    (hj : b ≤ (β-b)*j) :
    1 ≤ (N:ℝ)^(β-b) ∧ level b N * (N:ℝ)^(β-b) ≤ level β X ∧
      level b N ≤ ((N:ℝ)^(β-b))^j := by
  have hn : 0 < (N:ℝ) := by linarith
  refine ⟨Real.one_le_rpow hN (sub_nonneg.mpr hβ.le),?_,?_⟩
  · rw [level,level,← rpow_add hn,add_sub_cancel]
    exact Real.rpow_le_rpow hn.le (by exact_mod_cast hX) (hb.trans hβ).le
  · rw [← Real.rpow_mul_natCast hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hN hj

theorem split (P K : ℕ) (hN : 1 ≤ (N:ℝ)) (hX : N ≤ X)
    (hb : 0 < b) (hβ : b < β) (hj : b ≤ (β-b)*j) (h : 2 ≤ level b N) :
    EverySplit (level β X) (fun t => aggregate (upperCut P N b) K t / budget j (level β X)) := by
  obtain ⟨hw,v,g⟩ := level_lift hN hX hb hβ hj
  rw [← upperCut_level (P:=P) h] at v g
  exact every_split _ _ _ hw v g

theorem small_labels (hN : 1 ≤ (N:ℝ)) (hX : N ≤ X) (hd : 0 < δ) (ha : 2*δ ≤ α) :
    ((cut δ N:ℝ)^2) ≤ level α X := by
  have hn : 0 < (N:ℝ) := by linarith
  calc
    _ ≤ ((N:ℝ)^δ)^2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
    _ = (N:ℝ)^(2*δ) := by rw [← Real.rpow_mul_natCast hn.le,Nat.cast_ofNat,mul_comm δ]
    _ ≤ (N:ℝ)^α := Real.rpow_le_rpow_of_exponent_le hN ha
    _ ≤ (X:ℝ)^α := Real.rpow_le_rpow hn.le (by exact_mod_cast hX) (by linarith)

end
end Erdos287.Scheme13Slack
