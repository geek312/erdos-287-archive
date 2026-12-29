import Erdos287.Scheme16Abel
import Erdos287.Scheme16PinSupply
import Erdos287.Scheme16Scales

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion Scheme13EntropyTheta
noncomputable section
set_option maxHeartbeats 1600000

open private log_lt_sum_recip_Icc from Erdos287.Scheme11Loss

theorem fine_supply :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, 20*N ≥ Nat.sqrt M →
    ∃ S ⊆ Ioo (M/2) M, c * M ≤ (S.card:ℝ) ∧
      ∀ n ∈ S, Even n ∧ n ∣ Nat.lcmUpto (cut N) := by
  obtain ⟨c,cp,good⟩ := Scheme16PinSupply.lcm_supply
    (show (0:ℝ)<1/2 by norm_num) (show (1:ℝ)/2<1 by norm_num)
  refine ⟨c,cp,?_⟩
  filter_upwards [mt.eventually good,eventually_ge_atTop ((20*441)^2)] with M ok big N le
  have n : 441 ≤ N := by have := Nat.le_sqrt'.mpr big;omega
  have v : M ≤ N^3 := calc
    M ≤ (Nat.sqrt M+1)^2 := (Nat.lt_succ_sqrt' _).le
    _ ≤ (21*N)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 441*N^2 := by ring
    _ ≤ N^3 := by rw [show N^3 = N*N^2 by ring];gcongr
  have l : ⌊(M:ℝ)^((1:ℝ)/30)⌋₊ ≤ cut N := by
    apply Nat.floor_mono
    refine (Real.rpow_le_rpow (Nat.cast_nonneg M)
      (show (M:ℝ) ≤ (N:ℝ)^3 by exact_mod_cast v) (by norm_num : (0:ℝ) ≤ 1/30)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  obtain ⟨S,s,p⟩ := ok 3 0 (by decide) (by decide) (by decide)
  refine ⟨S,?_,s,fun n hn => ⟨Nat.even_iff.mpr (p n hn).2.2.1,
    (p n hn).2.2.2.2.trans (mono_lcm l)⟩⟩
  intro j hj
  obtain ⟨a,b,_⟩ := p j hj
  have h : M < 2*j := by exact_mod_cast (show (M:ℝ)<2*j by linarith)
  exact mem_Ioo.mpr ⟨by omega,by exact_mod_cast (show (j:ℝ)<M by linarith)⟩

theorem dense_mass_of_counts
    (h : ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 1≤a → a≤b → b≤M →
      153/1000*((b:ℝ)-a)-100*M/log M ≤
        (((Icc a b).filter (fun n => Even n ∧ n ∣ Nat.lcmUpto (Nat.sqrt M))).card:ℝ)) :
    ∀ᶠ M : ℕ in atTop, 105/1000 ≤ (mass (((Icc (M/2+1) M).filter
      (fun z => Even z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M)))):ℝ) := by
  filter_upwards [h,eventually_ge_atTop 10000,xt.eventually_ge_atTop 1000000]
    with M c b xp
  change 1000000 ≤ log M at xp
  let a := M/2+1
  have ap : 0<a := by unfold a;omega
  have am : a≤M := by unfold a;omega
  have m : (10000:ℝ) ≤ M := by exact_mod_cast b
  have hi : 2*(a:ℝ) ≤ M+2 := by exact_mod_cast (show 2*a ≤ M+2 by unfold a;omega)
  have lo : (M:ℝ) < 2*a := by exact_mod_cast (show M < 2*a by unfold a;omega)
  have l : 69/100 ≤ (mass (Icc a M):ℝ) := by
    rw [cast_mass]
    refine le_trans ?_ (log_lt_sum_recip_Icc ap am).le
    have z := log_le_sub_one_of_pos (show 0 < 2*(a:ℝ)/(M+1) by positivity)
    rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity)] at z
    have small : 2*(a:ℝ)/(M+1) ≤ 1001/1000 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [log_div (by positivity) (by positivity)]
    linarith [Real.log_two_gt_d9]
  let S := (Icc a M).filter (fun z => Even z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M))
  have t : 153/1000*(mass (Icc a M):ℝ)-(100*M/log M+1)/a ≤ (mass S:ℝ) := by
    apply weighted_lower ap am (filter_subset _ _) (Subset.refl _)
    intro j hj
    obtain ⟨aj,jm⟩ := mem_Icc.mp hj
    have e : pref S j = ((Icc a j).filter (fun z => Even z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M))).card := by
      unfold pref S
      congr 1
      ext n
      simp only [mem_filter,mem_Icc]
      exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨⟨h.1.1,h.1.2.trans jm⟩,h.2⟩,h.1.2⟩⟩
    rw [e,pref_all aj jm]
    linarith only [c a j ap aj jm]
  have small : (100*M/log M+1)/(a:ℝ) ≤ 1/2000 := by
    rw [div_le_iff₀ (by positivity)]
    have q : 100*M/log M ≤ (M:ℝ)/10000 := by
      rw [div_le_iff₀ (by linarith)]
      linarith only [mul_le_mul_of_nonneg_left xp (Nat.cast_nonneg (α:=ℝ) M)]
    linarith
  change _ ≤ (mass S:ℝ)
  linarith only [t,l,small]

end
end Erdos287.Scheme16
