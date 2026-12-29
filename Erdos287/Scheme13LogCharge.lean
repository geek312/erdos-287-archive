import Erdos287.Scheme11Entropy

/-! A second logarithm from summing the cofactor charges.
Only upper bounds for the number of primes are needed. -/
namespace Erdos287.Scheme13LogCharge
open Finset Real Scheme11Entropy
open private large_count from Erdos287.Scheme11Entropy
open scoped Classical
noncomputable section

def cost (a : ℕ) := 1 / (1 + log a)

theorem positive (a : ℕ) : 0 < cost a := by
  exact one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos (log_natCast_nonneg _))

theorem step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b-a)/b ≤ log b - log a := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  rw [sub_div,div_self hb.ne']
  linarith

theorem one_step {n : ℕ} (hn : 1 ≤ n) :
    ((n:ℝ)+1)⁻¹ * cost (n+1) ≤ log (1+log (n+1:ℝ)) - log (1+log n) := by
  have nh : 0 < (n:ℝ) := by positivity
  have pos := add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 1) (log_natCast_nonneg n)
  have pos' : 0 < 1 + log ((n:ℝ)+1) := by
    have l := log_natCast_nonneg (n+1)
    push_cast at l
    linarith
  have a := step nh (by positivity : 0 < (n:ℝ)+1)
  rw [add_sub_cancel_left,one_div] at a
  unfold cost
  push_cast
  rw [mul_one_div]
  exact le_trans (div_le_div_of_nonneg_right
    (show ((n:ℝ)+1)⁻¹ ≤ 1+log ((n:ℝ)+1)-(1+log n) by linarith only [a]) pos'.le)
    (step pos pos')

theorem telescope (n : ℕ) :
    ∑ j ∈ Icc 1 n, (j:ℝ)⁻¹ * cost j ≤ 1+log (1+log n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simp [cost]
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_add,Nat.cast_one]
    linarith only [one_step (show 1 ≤ n by omega),ih]

theorem cap {t p : ℕ} (ht : 1 < t) (hp : p ∈ large t 1) :
    1 ≤ t/p ∧ (t/p:ℕ) ≤ ⌊log t⌋₊ := by
  obtain ⟨h,hp⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp h
  rw [Nat.div_one] at h₁
  have pp : 0 < (p:ℝ) := by exact_mod_cast h₂.pos
  have ll := log_pos (by exact_mod_cast ht : 1 < (t:ℝ))
  have high : (t:ℝ) < p*log t := (div_lt_iff₀ ll).mp
    (lt_of_not_ge fun he => hp.not_ge (Nat.le_floor he))
  have le : ((t/p:ℕ):ℝ) * p ≤ (t:ℝ) := by exact_mod_cast Nat.div_mul_le_self t p
  exact ⟨Nat.div_pos h₁ h₂.pos,
    Nat.le_floor (le_of_mul_le_mul_right (le.trans (by rw [mul_comm]; exact high.le)) pp)⟩

theorem swapped {t : ℕ} (ht : 1 < t) :
    (∑ p ∈ large t 1, ∑ a ∈ Icc 1 (t/p), cost a) ≤
      (4*t/log t)*(1+log (1+log ⌊log t⌋₊)) := by
  let N := ⌊log t⌋₊
  have lift (p : ℕ) (h : p ∈ large t 1) :
      Icc 1 (t/p) = (Icc 1 N).filter (fun a => a ≤ t/p) := by
    have h₀ : t/p ≤ N := (cap ht h).2
    ext a
    simp only [mem_filter,mem_Icc]
    omega
  have fibres (a : ℕ) (ha : a ∈ Icc 1 N) :
      (large t 1).filter (fun p => a ≤ t/p) = large t a := by
    have ap : 0 < a := (mem_Icc.mp ha).1
    ext p
    simp only [large,mem_filter,Nat.mem_primesLE,Nat.div_one]
    constructor
    · rintro ⟨⟨⟨_,pr⟩,hh⟩,u⟩
      have v := (Nat.le_div_iff_mul_le pr.pos).mp u
      exact ⟨⟨(Nat.le_div_iff_mul_le ap).mpr (by rwa [mul_comm]),pr⟩,hh⟩
    · rintro ⟨⟨u,pr⟩,hh⟩
      have v := (Nat.le_div_iff_mul_le ap).mp u
      exact ⟨⟨⟨u.trans (Nat.div_le_self _ _),pr⟩,hh⟩,
        (Nat.le_div_iff_mul_le pr.pos).mpr (by rwa [mul_comm])⟩
  have hl := log_pos (by exact_mod_cast ht : 1 < (t:ℝ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (telescope N) (by positivity))
  calc
    _ = ∑ p ∈ large t 1, ∑ a ∈ Icc 1 N, if a ≤ t/p then cost a else 0 := by
      exact sum_congr rfl fun p hp => by rw [lift p hp,sum_filter]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [← sum_filter,fibres a ha,sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (large_count ht (mem_Icc.mp ha).1) (positive _).le

end
end Erdos287.Scheme13LogCharge
