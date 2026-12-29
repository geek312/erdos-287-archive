import Erdos287.Scheme16Start

/-! A uniform reciprocal allowance at variable lower endpoints. -/
namespace Erdos287.Scheme16Endpoints
open Real Finset Filter Scheme14 Scheme15Completion Scheme13EntropyTheta Scheme16
open private sum_recip_Ioc_lt_log from Erdos287.Scheme11Loss
noncomputable section
set_option maxHeartbeats 1200000

theorem upper_interval {M a : ℕ} (m : (10:ℝ)^6 ≤ M) (ap : 2≤a) (am : a≤M)
    (lo : 332/1000*(M:ℝ) ≤ a) : (mass (Icc a M):ℝ) ≤ 1+103/1000 := by
  have span : Icc a M = Ioc (a-1) M := by ext;simp;omega
  have mp : 0 < (M:ℝ) := by linarith
  have p : 0 < (a:ℝ)-1 := by linarith
  have g : 2718/1000 * (1+103/1000+(103/1000)^2/2) ≤ exp (1+103/1000) := by
    rw [exp_add]
    exact mul_le_mul (by linarith [exp_one_gt_d9])
      (quadratic_le_exp_of_nonneg (by norm_num)) (by norm_num) (exp_pos _).le
  rw [cast_mass,span]
  refine (sum_recip_Ioc_lt_log (by omega) (by omega)).le.trans ?_
  rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one,log_le_iff_le_exp (by positivity),
    div_le_iff₀ p]
  linarith only [lo,m,mul_le_mul_of_nonneg_right g p.le]

theorem room (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ M : ℕ in atTop, ∀ a : ℕ, 332/1000*(M:ℝ) ≤ a →
      (a:ℝ) ≤ (exp (-1) - (10*C+10)*log (log M)/log M)*M →
      ∀ F ⊆ Icc a M, (F.card:ℝ) ≤ C*log (log M)/log M*M →
        2≤a ∧ a≤M/2 ∧ 1+2/log M ≤ (mass (Icc a M \ F):ℝ) ∧
        (mass (Icc a M \ F):ℝ) ≤ 1+103/1000 := by
  filter_upwards [mt.eventually_ge_atTop (10^6),xt.eventually_ge_atTop 1,
    yt.eventually_ge_atTop 1] with M m u v a lo hi F sub cnt
  change (10:ℝ)^6 ≤ M at m
  change (1:ℝ) ≤ log M at u
  change (1:ℝ) ≤ log (log M) at v
  have mp : 0 < (M:ℝ) := by linarith
  have xp := zero_lt_one.trans_le u
  have yp := zero_lt_one.trans_le v
  have cp := zero_lt_one.trans_le hC
  have ap : 2≤a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  let d := (10*C+10)*log (log M)/log M
  change (a:ℝ) ≤ (exp (-1)-d)*M at hi
  have dp : 0 ≤ d := by unfold d; positivity
  have e := exp_bounds.2
  have am : a ≤ M/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    exact_mod_cast (show (a:ℝ)*2 ≤ M by
      linarith only [mp,hi,mul_le_mul_of_nonneg_right e mp.le,mul_nonneg dp mp.le])
  have ul := upper_interval m ap (by omega) lo
  have ds : d ≤ 1 := by
    apply le_of_mul_le_mul_right _ mp
    linarith only [mp,lo,hi,mul_le_mul_of_nonneg_right e mp.le]
  have ub : (a:ℝ) ≤ exp (-1)*(1-d)*M := hi.trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_le_mul_of_nonneg_right e dp,dp]) mp.le)
  have ll := lower_mass (by omega) (by omega) ds ub
  have cost : (mass F:ℝ) ≤ 4*(C*log (log M)/log M) := by
    rw [cast_mass]
    calc
      _ ≤ ∑ _n ∈ F, (4:ℝ)/M := by
        apply sum_le_sum
        intro n hn
        have large := lo.trans (Nat.cast_le.mpr (mem_Icc.mp (sub hn)).1)
        rw [div_le_div_iff₀ (by linarith) mp]
        linarith only [large,mp]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ mp]
        linarith only [cnt]
  have nneg : 0 ≤ (mass F:ℝ) := by
    rw [cast_mass]
    apply sum_nonneg
    intros
    positivity
  have margin : 2/log M + 4*(C*log (log M)/log M) ≤ d := by
    unfold d
    rw [← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right xp]
    nlinarith only [v,mul_pos cp yp]
  have eq : mass (Icc a M \ F) = mass (Icc a M) - mass F := sum_sdiff_eq_sub sub
  rw [eq,Rat.cast_sub]
  exact ⟨ap,am,by linarith only [ll,margin,cost],by linarith only [ul,nneg]⟩

end
end Erdos287.Scheme16Endpoints
