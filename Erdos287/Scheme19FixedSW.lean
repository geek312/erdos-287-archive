import Erdos287.Scheme18WitnessTrim

namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme15Spectral OAI.LargePrimeGaps
noncomputable section
set_option maxHeartbeats 1100000

theorem shiftHB (X : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ range X, if P (i+1) then hb X (i+1) else 0) =
      ∑ n ∈ Ioc 0 X with P n, ArithmeticFunction.vonMangoldt n := by
  rw [sum_filter,show Ioc 0 X = Ico 1 (X+1) by ext;simp;omega,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_comm 1, hb_eq (mem_range.mp hi)]

/-- The single endpoint follows by positivity from the proved BV estimate,
whose small-conductor input is the principal library's Siegel-Walfisz theorem. -/
theorem fixedSW (F a : ℕ) (hf : 0 < F) :
    ∀ᶠ X : ℕ in atTop, |(∑ i ∈ range X, if i+1 ≡ 1 [MOD F] then hb X (i+1) else 0) -
      (X:ℝ)/F.totient| ≤ (X:ℝ)/(Real.log X)^a := by
  obtain ⟨b,_,M,mp,x₀,_,bv⟩ := bombieriVinogradov_of_siegelWalfisz siegelWalfisz
    ((a+1:ℕ):ℝ) (by positivity)
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have l := tendsto_log_atTop.comp t
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp t
  filter_upwards [t.eventually_ge_atTop x₀,l.eventually_ge_atTop M,h.eventually_ge_atTop F,
    t.eventually (eventually_log_rpow_le_rpow b (by norm_num : (0:ℝ)<1/4)),
    eventually_gt_atTop 0] with X hx hm fu hu xp
  change M ≤ log X at hm
  change (F:ℝ) ≤ (X:ℝ)^((1:ℝ)/4) at fu
  have xl := mp.trans_le hm
  have fq : (F:ℝ) ≤ (X:ℝ)^((1:ℝ)/2) * (Real.log X)^(-b) := by
    rw [rpow_neg xl.le,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    apply (mul_le_mul fu hu (by positivity) (by positivity)).trans
    rw [←rpow_add (by positivity : (0:ℝ) < X)]
    norm_num
  have cop : Nat.Coprime (1%F) F := by
    by_cases e : F = 1
    · simp [e]
    rw [Nat.mod_eq_of_lt (by omega : 1 < F)]
    simp
  rw [shiftHB X (fun n => n ≡ 1 [MOD F])]
  apply (endpointClassError_le X (Nat.mod_lt 1 hf) cop).trans
  apply le_trans _ ((show _ ≤ _ from bv X hx).trans ?_)
  · exact single_le_sum (f:=fun q => (endpointError X q:ℝ)) (fun i _ => by positivity)
      (mem_Icc.mpr ⟨hf,Nat.le_floor fq⟩)
  rw [rpow_neg xl.le,rpow_natCast,pow_succ,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (X:ℝ)*(log X)^a by positivity)]

theorem fixedSW_unit (F a : ℕ) (hf : 0 < F) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ X*X →
      |(∑ i ∈ range X, if i+1 ≡ 1 [MOD F] ∧ (i+1).Coprime d then hb X (i+1) else 0) -
         (X:ℝ)/F.totient| ≤ (X:ℝ)/(Real.log X)^a := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [fixedSW F (a+1) hf,(tendsto_log_atTop.comp t).eventually_ge_atTop 8,
    t.eventually (eventually_log_rpow_le_rpow ((a+4:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)),
    eventually_gt_atTop 0] with X h hl hu xp d dp du
  change 8 ≤ log X at hl
  rw [rpow_natCast,rpow_one,pow_add] at hu
  have lp : 0 < log X := by linarith
  have dl : log d ≤ 2 * log X := by
    have dd := log_le_log (show (0:ℝ) < d by positivity) (Nat.cast_le.mpr du)
    rwa [Nat.cast_mul,log_mul (by positivity) (by positivity),←two_mul] at dd
  have lg : (Nat.log 2 X:ℝ) ≤ 2 * log X := by
    have b := Real.log_le_log (show (0:ℝ) < ((2:ℕ)^(Nat.log 2 X):ℕ) by positivity)
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 xp.ne'))
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at b
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)]
  rw [shiftHB X (fun n => n ≡ 1 [MOD F])] at h
  rw [shiftHB X (fun n => n ≡ 1 [MOD F] ∧ n.Coprime d)]
  let S := (Ioc 0 X).filter (fun n => n ≡ 1 [MOD F])
  have eq : (Ioc 0 X).filter (fun n => n ≡ 1 [MOD F] ∧ n.Coprime d) =
      S.filter (fun n => n.Coprime d) := by simp only [S,filter_filter]
  have lost : (∑ n ∈ S with ¬ n.Coprime d, ArithmeticFunction.vonMangoldt n) ≤ 4*(log X)^2 := by
    apply (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (filter_subset _ _)) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
    apply (vonMangoldt_noncoprime_sum_le X dp).trans
    exact (mul_le_mul lg dl (log_nonneg (by exact_mod_cast dp)) (by positivity)).trans_eq (by ring)
  rw [eq]
  have split := sum_filter_add_sum_filter_not S (fun n => n.Coprime d) ArithmeticFunction.vonMangoldt
  have nn := sum_nonneg (s:=S.filter (fun n => ¬ n.Coprime d))
    (fun n _ => ArithmeticFunction.vonMangoldt_nonneg (n:=n))
  have hh : 4*(log X)^2 ≤ (X:ℝ)/(log X)^(a+1) := by
    rw [le_div_iff₀ (by positivity),pow_succ _ a]
    apply le_trans _ hu
    nlinarith only [mul_le_mul_of_nonneg_right (show 4 ≤ log X by linarith)
      (show 0 ≤ (log X)^a*(log X)^3 by positivity)]
  have ly : 2*((X:ℝ)/(log X)^(a+1)) ≤ (X:ℝ)/(log X)^a := by
    rw [←mul_div_assoc,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ log X by linarith)
      (show 0 ≤ (X:ℝ)*(log X)^a by positivity)]
  apply le_trans _ ly
  change |(∑ n ∈ S, ArithmeticFunction.vonMangoldt n) - _| ≤ _ at h
  rw [←split] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith

end
end Erdos287.Scheme19Rect
