import Erdos287.Scheme15SmoothBlocks

/-! Proper prime powers above a threshold. Charge each prime once, to
its first power with exponent at least two above the threshold. One
telescoping majorant handles both sides of the square root. -/
namespace Erdos287.Scheme15Smooth
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def proper (Y : ℝ) (n : ℕ) : Prop :=
  ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p^e ∣ n ∧ Y < (p:ℝ)^e

def charge (Y : ℝ) (p : ℕ) : ℕ := p ^ max 2 (Nat.log p ⌊Y⌋₊+1)

variable {p M n e : ℕ} {Y : ℝ}

theorem charge_dvd (hy : 1 ≤ Y) (he : 2 ≤ e)
    (dv : p^e ∣ n) (large : Y < (p:ℝ)^e) : charge Y p ∣ n := by
  have t : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hy)
  have h : ⌊Y⌋₊ < p^e := (Nat.floor_lt (zero_le_one.trans hy)).mpr (by simpa using large)
  exact (pow_dvd_pow p (max_le he (Nat.log_lt_of_lt_pow (by omega) h))).trans dv

theorem charge_lower (hy : 1 ≤ Y) (hp : p.Prime) :
    Y ≤ (charge Y p:ℝ) ∧ (p:ℝ)^2 ≤ charge Y p := by
  have h : ⌊Y⌋₊ < charge Y p := (Nat.lt_pow_succ_log_self hp.one_lt _).trans_le
    (Nat.pow_le_pow_right hp.pos (le_max_right _ _))
  exact ⟨((Nat.floor_lt (zero_le_one.trans hy)).mp h).le,
    by exact_mod_cast Nat.pow_le_pow_right hp.pos (le_max_left 2 (Nat.log p ⌊Y⌋₊+1))⟩

def tail (Y : ℝ) (p : ℕ) := 1/(√Y + (p:ℝ))

theorem charge_cost (hy : 1 ≤ Y) (hp : p.Prime) :
    1/(charge Y p:ℝ) ≤ 8*(tail Y p - tail Y (p+1)) := by
  obtain ⟨h₁,h₂⟩ := charge_lower hy hp
  have hY := zero_lt_one.trans_le hy
  have hQ := hY.trans_le h₁
  let u := √Y + (p:ℝ)
  have h : 1 ≤ u := le_add_of_le_of_nonneg (Real.one_le_sqrt.mpr hy) (Nat.cast_nonneg _)
  have hu : 0 < u := zero_lt_one.trans_le h
  have s : u^2 ≤ 4*(charge Y p:ℝ) := by
    unfold u
    nlinarith only [h₁,h₂,Real.sq_sqrt hY.le,sq_nonneg (√Y - (p:ℝ))]
  have v : u*(u+1) ≤ 8*(charge Y p:ℝ) := by nlinarith only [s,mul_le_mul_of_nonneg_left h hu.le]
  rw [tail,tail,Nat.cast_add,Nat.cast_one,← add_assoc]
  change 1/(charge Y p:ℝ) ≤ 8*(1/u-1/(u+1))
  have vp := add_pos hu zero_lt_one
  field_simp
  linarith only [v]

theorem tail_mono (hy : 1 ≤ Y) (p : ℕ) : tail Y (p+1) ≤ tail Y p := by
  have hY := zero_lt_one.trans_le hy
  unfold tail
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  omega

theorem proper_count (hy : 1 ≤ Y) (M : ℕ) :
    (((Ioc 0 M).filter (proper Y)).card:ℝ) ≤ 8*(M:ℝ)/√Y := by
  let W := fun p => (Ioc 0 M).filter (fun n => charge Y p ∣ n)
  let Q := (range (M+1)).filter Nat.Prime
  have sub : (Ioc 0 M).filter (proper Y) ⊆ Q.biUnion W := by
    intro n hn
    obtain ⟨h,p,e,hp,he,dv,large⟩ := mem_filter.mp hn
    have b := mem_Ioc.mp h
    have pm := (Nat.le_of_dvd b.1 ((dvd_pow_self p (by omega : e≠0)).trans dv)).trans b.2
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,
      mem_filter.mpr ⟨h,charge_dvd hy he dv large⟩⟩
  have step (p : ℕ) (h : p ∈ Q) : ((W p).card:ℝ) ≤
      8*(M:ℝ)*(tail Y p-tail Y (p+1)) := by
    have hp : p.Prime := (mem_filter.mp h).2
    have ht := charge_cost hy hp
    have pp : 0 < charge Y p := pow_pos hp.pos _
    have t : (((M / charge Y p):ℕ):ℝ) * charge Y p ≤ (M:ℝ) :=
      by exact_mod_cast Nat.div_mul_le_self M (charge Y p)
    unfold W
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    refine ((le_div_iff₀ (Nat.cast_pos.mpr pp)).mpr t).trans ?_
    have m := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg M)
    rw [mul_one_div] at m
    linarith only [m]
  calc
    _ ≤ ((∑ p ∈ Q, (W p).card:ℕ):ℝ) :=
      Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ p ∈ Q, 8*(M:ℝ)*(tail Y p-tail Y (p+1)) := by
      rw [Nat.cast_sum]; exact sum_le_sum step
    _ ≤ ∑ p ∈ range (M+1), 8*(M:ℝ)*(tail Y p-tail Y (p+1)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
        mul_nonneg (by positivity) (sub_nonneg.mpr (tail_mono hy p)))
    _ = 8*(M:ℝ)*(tail Y 0-tail Y (M+1)) := by
      rw [← mul_sum]
      congr 1
      rw [sum_sub_distrib]
      have h := sum_range_sub (tail Y) (M+1)
      rw [sum_sub_distrib] at h
      linarith only [h]
    _ ≤ _ := by
      have u : 0 ≤ tail Y (M+1) := by unfold tail; positivity
      refine (mul_le_mul_of_nonneg_left (sub_le_self _ u)
        (show 0 ≤ 8*(M:ℝ) by positivity)).trans_eq ?_
      simp [tail,div_eq_mul_inv]

theorem lcm_of_smooth (hn : 0<n) (hy : 1 ≤ Y)
    (small : ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ Y)
    (safe : ¬proper Y n) : n ∣ Nat.lcmUpto ⌊Y⌋₊ := by
  apply (Nat.factorization_le_iff_dvd hn.ne' (Nat.lcmUpto_ne_zero _)).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto _ hp]
    by_cases dv : p ∣ n
    · have l : p ≤ ⌊Y⌋₊ := Nat.le_floor (small p hp dv)
      have a : 1 ≤ Nat.log p ⌊Y⌋₊ := Nat.le_log_of_pow_le hp.one_lt (by simpa using l)
      by_contra! large
      have f := Nat.lt_pow_of_log_lt hp.one_lt large
      have u := (Nat.floor_lt (zero_le_one.trans hy)).mp f
      exact safe ⟨p,n.factorization p,hp,by omega,Nat.ordProj_dvd n p,by simpa using u⟩
    rw [Nat.factorization_eq_zero_of_not_dvd dv]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

end
end Erdos287.Scheme15Smooth
