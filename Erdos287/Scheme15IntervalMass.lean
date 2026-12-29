import Erdos287.Scheme15Interval
namespace Erdos287.Scheme15Completion
open Real Filter Finset Scheme14 Scheme14Digit Scheme14Completion
noncomputable section
set_option maxHeartbeats 1300000
variable {M n C B : ℕ} {F S A₀ A₁ P : Finset ℕ}

open private sum_recip_Ioc_lt_log from Erdos287.Scheme11Loss

theorem cut_le (m : 1 ≤ M) : cut M ≤ Nat.sqrt M := by
  rw [Nat.le_sqrt]
  have low : (1:ℝ) ≤ M := by exact_mod_cast m
  have h : (cut M:ℝ)^2 ≤ M := calc
    _ ≤ ((M:ℝ)^((1:ℝ)/10))^2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
    _ = (M:ℝ)^((1:ℝ)/5) := by rw [← rpow_mul_natCast (by positivity)];norm_num
    _ ≤ M := (rpow_le_rpow_of_exponent_le low (by norm_num : (1:ℝ)/5 ≤ 1)).trans_eq (rpow_one _)
  rw [sq] at h
  exact_mod_cast h

theorem allowed_mass (b : Base M) (a : Allowed M F) :
    1+8/5*κ M ≤ (mass (J M \ F):ℝ) ∧ (mass (J M \ F):ℝ) ≤ 1+8*κ M := by
  have h := interval_estimate b
  have ml : (100:ℝ) ≤ M := by exact_mod_cast b.1
  have mp : 0 < (M:ℝ) := by linarith
  have l : M/4 ≤ (left M:ℝ) := b.2.2.2.2.2.1
  have hs : F ⊆ J M := fun n hn => (a.1 n hn).1
  rw [show mass (J M \ F) = mass (J M) - mass F from sum_sdiff_eq_sub hs,Rat.cast_sub, cast_mass F]
  have cost : (∑ n ∈ F, (1:ℝ)/n) ≤ 2/5*κ M := calc
    _ ≤ ∑ _n ∈ F, (4:ℝ)/M := by
      apply sum_le_sum
      intro n hn
      have hi := l.trans (Nat.cast_le.mpr (mem_Icc.mp (hs hn)).1)
      rw [div_le_div_iff₀ (by linarith) mp];linarith
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ mp]
      linarith only [a.2.1]
  have v : 0 ≤ ∑ n ∈ F, (1:ℝ)/n := sum_nonneg fun _ _ => by positivity
  constructor <;> linarith

open scoped Classical in
theorem pool_spec (M : ℕ) (F : Finset ℕ) (n : ℕ) :
    n ∈ pool M F ↔ Safe M (J M \ F) n ∧ n ∣ Nat.lcmUpto (cut M) :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1.1,h⟩⟩

theorem pool_full (b : Base M) (a : Allowed M F)
    (ev : Even n) (l : M < 2*n) (r : n < M)
    (d : n ∣ Nat.lcmUpto (cut M)) (x : n-1 ∉ F) (y : n+1 ∉ F) : n ∈ pool M F := by
  have u := b.2.2.2.2.2.2
  have nd : n ∉ F := fun bad => (a.1 n bad).2
    (d.trans (mono_lcm (cut_le (by omega))))
  apply (pool_spec M F n).mpr
  refine ⟨⟨mem_sdiff.mpr ⟨mem_Icc.mpr ?_,nd⟩,mem_sdiff.mpr ⟨mem_Icc.mpr ?_,x⟩,
    mem_sdiff.mpr ⟨mem_Icc.mpr ?_,y⟩,ev,l,r⟩,d⟩ <;> omega

theorem pool_mass (b : Base M) (cp : 0 < C) (size : M ≤ C*(pool M F).card) :
    1/(C:ℝ) ≤ (mass (pool M F):ℝ) ∧ mass (pool M F) < 1 := by
  have m := b.1
  have p : 0 < M := by omega
  have w : pool M F ⊆ Ioc (M/2) M := by
    intro n hn
    obtain ⟨l,h⟩ := ((pool_spec M F n).mp hn).1.2.2.2.2
    exact mem_Ioc.mpr (by omega)
  have hi : (mass (pool M F):ℝ) < 1 := by
    rw [cast_mass]
    refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg w (by intros;positivity))
      ((sum_recip_Ioc_lt_log (by omega) (by omega)).trans ?_)
    have g : 2*M ≤ 5*(M/2) := by omega
    have gg : 2*(M:ℝ) ≤ 5*↑(M/2) := by exact_mod_cast g
    have pp : 0 < ((M/2:ℕ):ℝ) := by exact_mod_cast (show 0<M/2 by omega)
    apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
    rw [div_lt_iff₀ pp]
    nlinarith only [gg,mul_lt_mul_of_pos_right exp_one_gt_d9 pp]
  refine ⟨?_,by exact_mod_cast hi⟩
  rw [cast_mass]
  calc
    _ ≤ ∑ _n ∈ pool M F, (1:ℝ)/M := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀
        (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast size
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      have d := mem_Ioc.mp (w hn)
      have pp : 0 < n := by omega
      exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr d.2)

end
end Erdos287.Scheme15Completion
