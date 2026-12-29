import Paper287.Rounded

/-! # Density of the odd divisor grid

A certificate for the odd lcm through 23, followed by an overlap argument
for successive values of the lcm. -/

namespace Paper287.OddDense

open Finset Paper287.Rounded

/-- Starting at n, check divisibility, the ratio bound on each edge
and the terminal lower bound t. -/
private def chain (q t : ℕ) : ℕ → List ℕ → Bool
  | n, [] => decide (n ∣ q ∧ t ≤ n)
  | n, a :: l => decide (n ∣ q ∧ 2 * a ≤ 3 * n) && chain q t a l

private theorem interpolate (q t : ℕ) {x : ℝ} (hu : x ≤ t)
    (l : List ℕ) (n : ℕ) (hc : chain q t n l) (hx : (n : ℝ) ≤ 3*x/2) :
    ∃ u : ℕ, u ∣ q ∧ x ≤ u ∧ (u : ℝ) ≤ 3*x/2 := by
  induction l generalizing n with
  | nil =>
    simp only [chain, decide_eq_true_eq] at hc
    exact ⟨n, hc.1, hu.trans (Nat.cast_le.mpr hc.2), hx⟩
  | cons a l ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases le_total x (n : ℝ) with h | h
    · exact ⟨n, hc.1.1, h, hx⟩
    · have hrat : 2 * (a : ℝ) ≤ 3 * n := by exact_mod_cast hc.1.2
      exact ih a hc.2 (by linarith)

set_option maxRecDepth 4000 in
private theorem start : oddLcm 23 = 334639305 := by decide +kernel

set_option maxRecDepth 4000 in
private theorem base {x : ℝ} (hx : 5 ≤ x) (hu : x ≤ (oddLcm 23 : ℝ)/5) :
    ∃ u : ℕ, u ∣ oddLcm 23 ∧ x ≤ u ∧ (u : ℝ) ≤ 3*x/2 := by
  rw [start] at hu ⊢
  refine interpolate 334639305 66927861 (by norm_num at hu ⊢; linarith)
    [7,9,13,19,23,33,45,65,95,133,195,285,399,595,855,1265,1881,2805,
     4199,6279,9405,13923,20349,30107,45045,66861,96577,138567,207207,
     302841,451605,676039,969969,1448655,2078505,2909907,4345965,6084351,
     8580495,10140585,14549535,19684665,25741485,37182145,47805615,66927861]
    5 (by decide +kernel) (by norm_num; linarith)

private theorem divisor {Y n : ℕ} (hi : 1 ≤ n) (hy : n ≤ Y) (ho : Odd n) :
    n ∣ oddLcm Y :=
  dvd_lcm (s := (Icc 1 Y).filter Odd) (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hy⟩,ho⟩)

private theorem mono {Y Z : ℕ} (h : Y ≤ Z) : oddLcm Y ∣ oddLcm Z := by
  refine lcm_dvd fun n hn => ?_
  obtain ⟨hi,ho⟩ := mem_filter.mp hn
  exact divisor (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans h) ho

theorem large {Y : ℕ} (hy : 23 ≤ Y) : 25 * (Y + 1) ≤ oddLcm Y := by
  have hp := (oddLcm_valid Y).1
  by_cases h : Y ≤ 64
  · have h0 := Nat.le_of_dvd hp (mono hy)
    rw [start] at h0
    omega
  let n := 2 * ((Y - 3) / 2) + 1
  have ho : Odd n := ⟨_, rfl⟩
  have ho' : Odd (n + 2) := ⟨(Y - 3)/2 + 1, by unfold n; omega⟩
  have hc : Nat.Coprime n (n+2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ho)
  have hn : 60 ≤ n ∧ Y ≤ n+3 ∧ n+2 ≤ Y := by unfold n; omega
  have hdiv := hc.mul_dvd_of_dvd_of_dvd (divisor (by omega) (show n ≤ Y by omega) ho)
    (divisor (by omega) hn.2.2 ho')
  exact le_trans (by nlinarith [hn.1,hn.2.1]) (Nat.le_of_dvd hp hdiv)

private theorem step (Y : ℕ) : ∃ r : ℕ, 0 < r ∧ r ≤ Y + 1 ∧
    oddLcm (Y+1) = oddLcm Y * r := by
  obtain ⟨r,hr⟩ := mono (show Y ≤ Y+1 by omega)
  have hd : oddLcm (Y+1) ∣ oddLcm Y * (Y+1) := by
    refine lcm_dvd fun n hn => ?_
    obtain ⟨hi,ho⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hi
    change n ∣ _
    rcases eq_or_lt_of_le hn2 with he | he
    · rw [he]
      exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (divisor hn1 (by omega) ho) _
  have hp := (oddLcm_valid (Y+1)).1
  have hle := Nat.le_of_dvd (Nat.mul_pos (oddLcm_valid Y).1 (Nat.succ_pos Y)) hd
  rw [hr] at hp hle
  exact ⟨r,Nat.pos_of_ne_zero (by rintro rfl; simp at hp),
    Nat.le_of_mul_le_mul_left hle (oddLcm_valid Y).1,hr⟩

/-- Every multiplicative interval [x, 3x/2] in the stated range
meets the odd grid. The two scaled ranges overlap by the bound in large. -/
theorem dense {Y : ℕ} (hy : 23 ≤ Y) {x : ℝ} (hx : 5 ≤ x)
    (hu : x ≤ (Rounded.oddLcm Y : ℝ)/5) :
    ∃ u : ℕ, u ∣ Rounded.oddLcm Y ∧ x ≤ u ∧ (u : ℝ) ≤ 3*x/2 := by
  induction Y, hy using Nat.le_induction generalizing x with
  | base => exact base hx hu
  | succ Y hy ih =>
    obtain ⟨r,hr,hle,hq⟩ := step Y
    rw [hq, Nat.cast_mul] at hu
    rw [hq]
    by_cases h : x ≤ (oddLcm Y : ℝ)/5
    · obtain ⟨u,hd,hx',hu'⟩ := ih hx h
      exact ⟨u,dvd_mul_of_dvd_left hd _,hx',hu'⟩
    have h0 : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    have h1 : 25 * (r : ℝ) ≤ oddLcm Y := by
      exact_mod_cast (Nat.mul_le_mul_left 25 hle).trans (large hy)
    have hlo : 5 ≤ x / r := by rw [le_div_iff₀ h0]; linarith
    have hhi : x / r ≤ (oddLcm Y : ℝ)/5 := by rw [div_le_iff₀ h0]; linarith
    obtain ⟨u,hd,hx',hu'⟩ := ih hlo hhi
    refine ⟨u*r, Nat.mul_dvd_mul hd (dvd_refl r), ?_, ?_⟩
    · rw [Nat.cast_mul]
      exact (div_le_iff₀ h0).mp hx'
    · rw [Nat.cast_mul]
      apply (le_div_iff₀ h0).mp
      calc
        _ ≤ 3 * (x / r) / 2 := hu'
        _ = _ := by ring

end Paper287.OddDense
