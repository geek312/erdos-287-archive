import Erdos287PrimeTheory.Scheme17MovingStrip

/-! Uniform estimates for the short-divisor and point contributions. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open ArithmeticFunction hiding log
open OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

noncomputable section
set_option maxHeartbeats 950000

namespace Moving

variable {N U t l u B : ℕ} {c : ℝ}

structure Estimates (c : ℝ) (N U B : ℕ) : Prop where
  pos : 1 ≤ N
  logBound : 1 ≤ log N
  small : (U:ℝ) ≤ (N:ℝ)^(1/1000:ℝ)
  large : 1 ≤ gain N B
  dis : Discrepancy c (901/1000) N (B+1)
  cancellation : ∀ t ∈ Icc 1 N, |coprimeMain U t| * log N ^ B ≤ 1

def ShortRow (N t : ℕ) := 0 < t ∧ (t:ℝ) ≤ (N:ℝ)^(9/10:ℝ)

theorem below {x : ℝ} (hn : 1 ≤ N) (hx : x ≤ 1) : (N:ℝ)^x ≤ (N:ℝ) := by
  simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ (N:ℝ) by exact_mod_cast hn) hx

theorem plain_le_wt (ht : 0 < t) : 1/(t:ℝ) ≤ wt t :=
  div_le_div_of_nonneg_right (one_tau ht) (Nat.cast_nonneg _)

theorem mu_bound (a : ℕ) : |(μ a:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=a)

theorem gain_step (hl : 1 ≤ log N) (B : ℕ) : gain N (B+1)*log N = gain N B := by
  have := zero_lt_one.trans_le hl
  rw [gain,gain,pow_succ]
  field_simp

theorem strip_bound (h : Estimates c N U B) (row : ShortRow N t)
    (hu : u ≤ N) :
    |strip c N U t l u| ≤ 3 * gain N B * wt t := by
  have g := gain_nn (B:=B) h.logBound
  have tv := wt_nonneg t
  by_cases lu : l ≤ u
  swap
  · rw [strip,Ioc_eq_empty_of_le (le_of_not_ge lu),sum_empty,abs_zero]
    positivity
  by_cases valid : Odd t ∧ Squarefree t
  swap
  · rw [strip_support l u valid,abs_zero]
    positivity
  have nt : t ≤ N := Nat.cast_le.mp (row.2.trans (below h.pos (by norm_num)))
  have tp := row.1
  have lp := zero_lt_one.trans_le h.logBound
  have nr : 0 < (N:ℝ) := by exact_mod_cast h.pos
  have main : |(((u:ℝ)-l)/log N) * (1/(t.totient:ℝ)) * coprimeMain U t| ≤
      gain N B * wt t := by
    have non : 0 ≤ ((u:ℝ)-l)/log N :=
      div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr lu)) lp.le
    have size := (div_le_self (sub_nonneg.mpr (show (l:ℝ) ≤ u by exact_mod_cast lu)) h.logBound).trans
      ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hu))
    have ck := (le_div_iff₀ (by positivity : 0 < log N^B)).mpr
      (h.cancellation t (mem_Icc.mpr ⟨tp,nt⟩))
    rw [abs_mul,abs_mul,abs_of_nonneg non,abs_of_nonneg (by positivity : 0 ≤ 1/(t.totient:ℝ))]
    exact (mul_le_mul (mul_le_mul size (totient_bound tp) (by positivity) nr.le)
      ck (abs_nonneg _) (by positivity)).trans (by rw [gain]; exact le_of_eq (by ring))
  have modtest (a : ℕ) (ha : a ∈ admissible U t) : t*a ∈ moduli (901/1000) N := by
    obtain ⟨mem,cop,sf⟩ := mem_filter.mp ha
    obtain ⟨ap,au⟩ := mem_Icc.mp mem
    obtain ⟨ao,at'⟩ := Nat.coprime_mul_iff_right.mp cop
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos tp ap,Nat.le_floor ?_⟩,
      valid.1.mul (Nat.coprime_two_right.mp ao),Nat.squarefree_mul_iff.mpr ⟨at'.symm,valid.2,sf⟩⟩
    rw [Nat.cast_mul,show (901/1000:ℝ) = 9/10+1/1000 by norm_num,rpow_add nr]
    exact mul_le_mul row.2 ((Nat.cast_le.mpr au).trans h.small) (Nat.cast_nonneg _)
      (by positivity)
  have gn := gain_nn (B:=B+1) h.logBound
  have ab : admissible U t ⊆ Icc 1 N := (filter_subset _ _).trans
    (Icc_subset_Icc_right (Nat.cast_le.mp (h.small.trans (below h.pos (by norm_num)))))
  rw [strip_exact]
  apply le_trans (abs_add_le _ _)
  calc
    _ ≤ gain N B * wt t + ∑ a ∈ admissible U t, gain N (B+1)/t * (1/a:ℝ) := by
      refine add_le_add main ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_))
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (mu_bound a)).trans
        ((err_le h.dis h.logBound (modtest a ha) lu hu).trans ?_)
      rw [Nat.cast_mul,div_mul_div_comm,mul_one]
    _ ≤ gain N B * wt t + ∑ a ∈ Icc 1 N, gain N (B+1)/t * (1/a:ℝ) := by
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ab (by intros; positivity))
    _ ≤ gain N B * wt t + gain N (B+1)/t * (2*log N) := by
      rw [← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by simpa using harmonic_bound 0 h.pos h.logBound) (by positivity))
    _ = gain N B * wt t + 2 * gain N B * (1/t:ℝ) := by
      rw [← gain_step h.logBound B]; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (plain_le_wt tp) g]

theorem atom_bound (h : Estimates c N U B) (row : ShortRow N t) :
    |rhoPlus c N t| ≤ 2 * gain N B * wt t := by
  have tp := row.1
  have nt : t ≤ N := Nat.cast_le.mp (row.2.trans (below h.pos (by norm_num)))
  have tv := wt_nonneg t
  have g := gain_nn (B:=B) h.logBound
  by_cases ne : rhoPlus c N t = 0
  · rw [ne,abs_zero]; positivity
  have low : t ∈ moduli (901/1000) N := mem_filter.mpr ⟨mem_Icc.mpr ⟨tp,
    Nat.le_floor (row.2.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast h.pos)
      (by norm_num)))⟩,rho_factor ne (dvd_refl t)⟩
  have err := err_le h.dis h.logBound low (Nat.sub_le t 1) nt
  have site : (Ioc (t-1) t).filter (fun x => t ∣ x) = {t} := by
    ext x
    simp only [mem_filter,mem_Ioc,mem_singleton]
    exact ⟨fun h => by omega,by rintro rfl;exact ⟨⟨by omega,le_rfl⟩,dvd_refl _⟩⟩
  rw [movingError,site,sum_singleton,Nat.cast_sub tp,Nat.cast_one,sub_sub_cancel] at err
  have lp := zero_lt_one.trans_le h.logBound
  have gs := gain_nn (B:=B+1) h.logBound
  have step : gain N (B+1) ≤ gain N B := by
    rw [← gain_step h.logBound B]
    exact le_mul_of_one_le_right gs h.logBound
  have ma : |1/((t.totient:ℝ)*log N)| ≤ gain N B*wt t := by
    rw [abs_of_nonneg (by positivity),show 1/((t.totient:ℝ)*log N) = 1/(t.totient:ℝ)/log N by ring]
    exact (div_le_self (by positivity) h.logBound).trans
      ((totient_bound tp).trans (le_mul_of_one_le_left tv h.large))
  have er := err.trans ((div_le_div_of_nonneg_right step (Nat.cast_nonneg _)).trans
    (show gain N B / t ≤ gain N B * wt t by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left (plain_le_wt tp) g))
  have v := abs_add_le (rhoPlus c N t - 1/((t.totient:ℝ)*log N)) (1/((t.totient:ℝ)*log N))
  rw [sub_add_cancel] at v
  linarith

end Moving

end
end Erdos287PrimeTheory.Fusion
