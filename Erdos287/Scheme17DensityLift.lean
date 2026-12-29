import Erdos287.Scheme17DensityCRT

/-! Möbius inversion for mixed counts and exact uniformity of unit lifts. -/
namespace Erdos287.Scheme17Density
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000


variable {b c d e X L : ℕ}

def lifts (X d b e : ℕ) : ℝ :=
  ∑ m ∈ range X, if m ≡ b [MOD e] ∧ d.Coprime m then 1 else 0

private theorem mu_filter (hd : 0 < d) (m : ℕ) :
    (∑ t ∈ d.divisors, if m ≡ 0 [MOD t] then (μ t : ℝ) else 0) =
    if d.Coprime m then 1 else 0 := by
  have eq : d.divisors.filter (fun t => m ≡ 0 [MOD t]) = (d.gcd m).divisors := by
    ext i
    simp [Nat.mem_divisors,Nat.modEq_zero_iff_dvd,Nat.dvd_gcd_iff,
      hd.ne',(Nat.gcd_pos_of_pos_left m hd).ne']
  rw [← sum_filter,eq]
  simp only [← intCoe_apply,← coe_zeta_mul_apply,coe_zeta_mul_coe_moebius,
    one_apply,Nat.coprime_iff_gcd_eq_one]

theorem lifts_moebius (hd : 0 < d) :
    lifts X d b e = ∑ t ∈ d.divisors, (μ t : ℝ) * joint X 0 t b e := by
  simp only [lifts,joint,mul_sum]
  rw [sum_comm (s:=d.divisors)]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : m ≡ b [MOD e]
  · simpa [h] using (mu_filter hd m).symm
  · simp [h]

theorem lifts_round (hd : 0 < d) (he : 0 < e) :
    |lifts X d b e - X / (d.lcm e:ℝ) * lifts (d.lcm e) d b e| ≤ d.divisors.card := by
  rw [lifts_moebius hd,lifts_moebius hd,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hp : (d.lcm e:ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd he).ne'
  calc
    _ ≤ ∑ _ ∈ d.divisors, (1:ℝ) := by
      refine sum_le_sum fun t h => ?_
      have ht := Nat.pos_of_mem_divisors h
      have hdiv := Nat.lcm_dvd ((Nat.dvd_of_mem_divisors h).trans (Nat.dvd_lcm_left d e))
        (Nat.dvd_lcm_right d e)
      rw [joint_period ht he hdiv,mul_left_comm _ (μ t : ℝ),← mul_assoc _ _ (density _ _ _ _),
        div_mul_cancel₀ _ hp,← mul_sub,abs_mul]
      have hm : |(μ t : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=t))
      exact mul_le_one₀ hm (abs_nonneg _) (joint_round ht he)
    _ = _ := by simp

private theorem zero_compat (hb : b.Coprime e) (t : ℕ) :
    0 ≡ b [MOD t.gcd e] ↔ t.gcd e = 1 := by
  refine ⟨fun h => ?_,fun h => by rw [h];exact Nat.modEq_one⟩
  exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right t e) hb.symm).eq_one_of_dvd
    (Nat.modEq_zero_iff_dvd.mp h.symm)

theorem lifts_uniform (hd : 0 < d) (he : 0 < e) (h : e ∣ d)
    (hb : b.Coprime e) (hc : c.Coprime e) : lifts d d b e = lifts d d c e := by
  rw [lifts_moebius hd,lifts_moebius hd]
  refine sum_congr rfl fun t ht => ?_
  have ht' := Nat.pos_of_mem_divisors ht
  have dvd := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ht) h
  simp only [joint_period ht' he dvd,density,zero_compat hb,zero_compat hc]

theorem unit_lifts (hd : 0 < d) (he : 0 < e) (h : e ∣ d) (hb : b.Coprime e) :
    lifts d d b e = (d.totient:ℝ) / e.totient := by
  have ht : (e.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr he).ne'
  apply (eq_div_iff ht).mpr
  let U := (range e).filter (fun c => e.Coprime c)
  calc
    _ = ∑ _ ∈ U, lifts d d b e := by rw [sum_const,nsmul_eq_mul,mul_comm]; rfl
    _ = ∑ c ∈ U, lifts d d c e := by
      exact sum_congr rfl fun c hc => lifts_uniform hd he h hb (mem_filter.mp hc).2.symm
    _ = ∑ m ∈ range d, if d.Coprime m then (1:ℝ) else 0 := by
      unfold lifts
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : d.Coprime m
      · have mem : m % e ∈ U := by
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt m he),Nat.coprime_comm.mpr ?_⟩
          rw [Nat.coprime_iff_gcd_eq_one,(Nat.mod_modEq m e).gcd_eq]
          exact (Nat.Coprime.of_dvd_left h hm).symm
        rw [if_pos hm,sum_eq_single_of_mem _ mem]
        · simp [hm,(Nat.mod_modEq m e).symm]
        · intro c hc hne
          apply if_neg
          intro a
          exact hne ((Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hc).1)).symm.trans
            a.1.symm)
      · simp [hm]
    _ = _ := by rw [sum_boole]; rfl

theorem mixed_period (hd : 0 < d) (he : 0 < e) (hb : b.Coprime e) :
    lifts (d.lcm e) d b e = ((d.lcm e).totient:ℝ) / e.totient := by
  rw [← unit_lifts (Nat.lcm_pos hd he) he (Nat.dvd_lcm_right _ _) hb]
  refine sum_congr rfl fun m _ => ?_
  have iff : (m ≡ b [MOD e] ∧ d.Coprime m) ↔ (m ≡ b [MOD e] ∧ (d.lcm e).Coprime m) := by
    refine ⟨fun ⟨h,c⟩ => ⟨h,?_⟩,fun ⟨h,c⟩ =>
      ⟨h,Nat.Coprime.of_dvd_left (Nat.dvd_lcm_left _ _) c⟩⟩
    apply Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul d e)
    exact Nat.coprime_mul_iff_left.mpr ⟨c,Nat.coprime_comm.mpr
      (h.gcd_eq.trans hb.gcd_eq_one)⟩
  simp only [iff]

end
end Erdos287.Scheme17Density

