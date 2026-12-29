import Erdos287.Scheme15Neighbor
import Erdos287.Scheme11Loss
import Erdos287.Scheme14ModeOnset

/-! The initial interval and the allowed omissions. Membership in the lcm
is the smoothness condition on prime powers, including their exponents. -/
namespace Erdos287.Scheme15Completion
open Real Filter Finset Scheme14 Scheme14Digit
open private sum_recip_Ioc_lt_log log_lt_sum_recip_Icc from Erdos287.Scheme11Loss
noncomputable section
set_option maxHeartbeats 1500000

variable {M n Y : ℕ} {F S : Finset ℕ}

def κ (M : ℕ) := 1/(log M)^((1:ℝ)/8)
def left (M : ℕ) := ⌊((exp 1)⁻¹-κ M)*M⌋₊
def J (M : ℕ) := Icc (left M) M
def cut (M : ℕ) := ⌊(M:ℝ)^((1:ℝ)/10)⌋₊

def Allowed (M : ℕ) (F : Finset ℕ) : Prop :=
  (∀ n ∈ F, n ∈ J M ∧ ¬ n ∣ Nat.lcmUpto (Nat.sqrt M)) ∧
  (F.card:ℝ) ≤ κ M*M/10 ∧
  ∀ n ∈ F, Odd n → Scheme15Neighbor.huge M n

def Completed (M : ℕ) (A₀ : Finset ℕ) : Prop :=
  ∃ A ⊆ A₀, mass A = 1 ∧ NoNew A₀ A ∧ (M ∈ A ↔ M ∈ A₀) ∧
    ∀ z ∈ A₀ \ A, Safe M A₀ z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M)

open scoped Classical in
def pool (M : ℕ) (F : Finset ℕ) :=
  (J M \ F).filter (fun z => Safe M (J M \ F) z ∧ z ∣ Nat.lcmUpto (cut M))

def Base (M : ℕ) : Prop :=
  100 ≤ M ∧ 0 < κ M ∧ κ M ≤ 1/100 ∧
  1/log M ≤ κ M ∧ 2 ≤ κ M*M ∧
  (M:ℝ)/4 ≤ left M ∧ 2 * left M + 4 ≤ M

theorem κ_zero : Tendsto κ atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<1/8)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem base : ∀ᶠ M : ℕ in atTop, Base M := by
  have little := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).def
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [eventually_ge_atTop 100,κ_zero.eventually_le_const
    (show (0:ℝ)<1/100 by norm_num),tendsto_natCast_atTop_atTop.eventually little,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with M hm sm littleM l
  change 1 ≤ log M at l
  have big : (100:ℝ) ≤ M := by exact_mod_cast hm
  have hM : 0 < (M:ℝ) := by linarith
  have p := zero_lt_one.trans_le l
  have ip : 0 < κ M := one_div_pos.mpr (by positivity)
  have lb : 1/log M ≤ κ M := one_div_le_one_div_of_le (by positivity)
    ((Real.rpow_le_rpow_of_exponent_le l (show (1:ℝ)/8 ≤ 1 by norm_num)).trans_eq (rpow_one _))
  have product : 2 ≤ κ M*M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lb hM.le)
    rw [one_div,le_inv_mul_iff₀ p]
    simp only [Real.norm_eq_abs,abs_of_pos p, Real.rpow_one,abs_of_pos hM] at littleM
    linarith
  have e : (1:ℝ)/3 < (exp 1)⁻¹ ∧ (exp 1)⁻¹ ≤ 2/5 := by
    rw [lt_inv_comm₀ (by norm_num) (exp_pos _),inv_le_comm₀ (exp_pos _) (by norm_num)]
    constructor <;> linarith [exp_one_gt_d9,exp_one_lt_d9]
  have ep : 0 < (exp 1)⁻¹-κ M := by linarith
  have l₁ := Nat.floor_le (mul_pos ep hM).le
  have l₂ := Nat.lt_floor_add_one (((exp 1)⁻¹-κ M)*M)
  refine ⟨hm,ip,sm,lb,product,?_,?_⟩
  · unfold left
    nlinarith only [big,hM,l₂,mul_le_mul_of_nonneg_right sm hM.le,
      mul_lt_mul_of_pos_right e.1 hM]
  · have v : 2*(left M:ℝ)+4 ≤ M := by
      unfold left
      nlinarith only [big,l₁,mul_pos ip hM,mul_le_mul_of_nonneg_right e.2 hM.le]
    exact_mod_cast v

theorem cast_mass (S : Finset ℕ) : (mass S:ℝ) = ∑ n ∈ S, (1:ℝ)/n := by
  simp [mass,one_div]

theorem interval_estimate (b : Base M) :
    1+2*κ M ≤ (mass (J M):ℝ) ∧ (mass (J M):ℝ) ≤ 1+8*κ M := by
  obtain ⟨m,p,s,_,bgt,minb,maxb⟩ := b
  have ml : (100:ℝ) ≤ M := by exact_mod_cast m
  have l : 0 < left M := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have u : left M ≤ M := by omega
  have mm : 0 < (M:ℝ) := by linarith
  have aa : 0 < (left M:ℝ) := by positivity
  have ll : 0 < (left M:ℝ)-1 := by linarith
  have e := exp_pos 1
  have ep : 0 < (exp 1)⁻¹-κ M := by
    have x : (1:ℝ)/3 < (exp 1)⁻¹ := (lt_inv_comm₀ (by norm_num) e).mpr
      (by linarith [exp_one_lt_d9])
    linarith
  have low : (left M:ℝ) ≤ ((exp 1)⁻¹-κ M)*M := Nat.floor_le (mul_pos ep mm).le
  have high : ((exp 1)⁻¹-κ M)*M < (left M:ℝ)+1 := Nat.lt_floor_add_one _
  rw [cast_mass,J]
  constructor
  · refine le_trans ?_ (log_lt_sum_recip_Icc l u).le
    have f := log_le_sub_one_of_pos (show 0 < exp 1*left M / ((M:ℝ)+1) by positivity)
    rw [log_div (by positivity) (by positivity),log_mul e.ne' aa.ne',log_exp] at f
    have g : exp 1*left M / ((M:ℝ)+1) ≤ 1-2*κ M := by
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left low e.le
      rw [← mul_assoc,mul_sub,mul_inv_cancel₀ e.ne'] at h
      nlinarith only [h,p,s,mul_le_mul_of_nonneg_right
        (show 2 ≤ exp 1 by linarith [exp_one_gt_d9]) (mul_pos p mm).le]
    rw [log_div (by positivity) (by positivity)]
    linarith
  · have l1 : 0 < left M - 1 := by
      have h : 1 < (left M:ℝ) := by linarith
      exact Nat.sub_pos_of_lt (by exact_mod_cast h)
    have id : Icc (left M) M = Ioc (left M-1) M := by ext; simp;omega
    rw [id]
    refine (sum_recip_Ioc_lt_log l1 (by omega)).le.trans ?_
    rw [Nat.cast_sub l,Nat.cast_one]
    have f := log_le_sub_one_of_pos (div_pos mm (mul_pos e ll))
    rw [log_div mm.ne' (by positivity),log_mul e.ne' ll.ne',log_exp] at f
    have g : (M:ℝ)/(exp 1*(left M-1:ℝ)) ≤ 1+8*κ M := by
      rw [div_le_iff₀ (by positivity),mul_left_comm,mul_comm (exp 1),← div_le_iff₀ e,div_eq_inv_mul]
      have stronger : (M:ℝ)/4 ≤ (left M:ℝ)-1 := by
        have z : 1/3 < (exp 1)⁻¹ := (lt_inv_comm₀ (by norm_num) e).mpr
          (by linarith [exp_one_lt_d9])
        nlinarith only [ml,high,mul_lt_mul_of_pos_right z mm,mul_le_mul_of_nonneg_right s mm.le]
      nlinarith only [high,bgt,mul_le_mul_of_nonneg_left stronger p.le]
    rw [log_div mm.ne' ll.ne']
    linarith

end
end Erdos287.Scheme15Completion

