import Paper287.Descent

/-! The prime list in Step 3. Exact integer exponents avoid any
rounding convention for the logarithmic cutoffs. -/

namespace Paper287.Schedule

open Finset Paper287.Rounded Paper287.Descent

/-- Include first powers independently of the higher-power cutoff. -/
def cap (M p : ℕ) : ℕ := max 1 ((Nat.log p (M^11) - 6) / 12)

/-- The primes in (lo,hi] are visited in descending order. -/
def blocks (lo hi : ℕ) (f : ℕ → ℕ) : List ℕ :=
  (((List.range (hi+1)).reverse).filter fun p => decide (lo < p ∧ p.Prime)).flatMap
    fun p => List.replicate (f p) p

def large (X Z : ℕ) := blocks Z X (fun _ => 1)
def middle (M Z Y : ℕ) := blocks Y Z (cap M)
def excess (M Y : ℕ) := blocks 2 Y (fun p => cap M p - Nat.log p Y)
def twos (M : ℕ) := List.replicate (cap M 2) 2

def schedule (M X Y Z : ℕ) :=
  large X Z ++ (middle M Z Y ++ (excess M Y ++ twos M))

variable {p n g M X Y Z : ℕ}

theorem block_power {lo hi : ℕ} (f : ℕ → ℕ) (hp : p.Prime)
    (hl : lo < p) (hh : p ≤ hi) : p ^ f p ∣ (blocks lo hi f).prod := by
  suffices ∀ l : List ℕ, p ∈ l →
      p ^ f p ∣ (l.flatMap (fun t => List.replicate (f t) t)).prod by
    exact this _ (List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr (by omega)),
      decide_eq_true ⟨hl,hp⟩⟩)
  intro l
  induction l with
  | nil => simp
  | cons t ts ih =>
    intro hz
    rw [List.flatMap_cons,List.prod_append,List.prod_replicate]
    rcases List.mem_cons.mp hz with rfl|hm
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hm) _

theorem small_power (hp : p.Prime) (ho : 2 < p) (hy : p ≤ Y) :
    p ^ cap M p ∣ (excess M Y).prod * oddLcm Y := by
  have a := block_power (fun r => cap M r - Nat.log r Y) hp ho hy
  have b : p ^ Nat.log p Y ∣ oddLcm Y := by
    refine dvd_lcm (f := id) (b := p ^ Nat.log p Y) (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero), Nat.pow_log_le_self p (by omega)⟩,
      (hp.odd_of_ne_two (by omega)).pow⟩)
  exact dvd_trans (Nat.pow_dvd_pow p (show cap M p ≤ cap M p - Nat.log p Y + Nat.log p Y by omega))
    (by rw [pow_add]; exact mul_dvd_mul a b)

theorem cap_bound (he : ExactSite M X n) (hp : p.Prime) (h : p ^ g ∣ n) :
    g ≤ cap M p := by
  by_cases hg : 2 ≤ g
  · have hh := Nat.le_log_of_pow_le hp.one_lt (he.2 p g hp hg h)
    unfold cap
    omega
  · exact le_max_of_le_left (by omega)

/-- Every exact site in the interval divides the initial grid for the
four-stage schedule. No assumption on the current deletion set occurs. -/
theorem universal (hsq : M < (Z+1)^2)
    (hn : 0 < n) (hm : n ≤ M) (he : ExactSite M X n) :
    n ∣ (schedule M X Y Z).prod * oddLcm Y := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p g hp hg
  by_cases hz : g = 0
  · simp [hz]
  have px := he.1 p hp (dvd_trans (dvd_pow_self p hz) hg)
  have le := cap_bound he hp hg
  simp only [schedule, List.prod_append]
  by_cases big : Z < p
  · have hg1 : g = 1 := by
      by_contra ne
      have aux := Nat.le_of_dvd hn (dvd_trans (Nat.pow_dvd_pow p (show 2 ≤ g by omega)) hg)
      have h2 : (Z+1)^2 ≤ p^2 := by gcongr; omega
      omega
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    rw [hg1]
    exact block_power (fun _ => 1) hp big px
  by_cases mid : Y < p
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    exact dvd_trans (Nat.pow_dvd_pow p le) (block_power (cap M) hp mid (by omega))
  by_cases ho : p = 2
  · subst p
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    rw [twos,List.prod_replicate]
    exact Nat.pow_dvd_pow _ le
  · apply dvd_trans (Nat.pow_dvd_pow p le)
    apply dvd_trans (small_power (Y := Y) hp (by have := hp.two_le; omega) (by omega))
    exact mul_dvd_mul (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) (dvd_refl _)

/-- Integer cutoff for the large-prime range. -/
noncomputable def paperZ (M : ℕ) := ⌊(M : ℝ) ^ (7 / 12 : ℝ)⌋₊

theorem cutoff (M : ℕ) : M < (paperZ M + 1)^2 := by
  by_cases h : M = 0
  · subst M; exact Nat.pow_pos (Nat.succ_pos _)
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have h1 : Real.sqrt M < (paperZ M : ℝ) + 1 := by
    rw [Real.sqrt_eq_rpow]
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hm
      (show (1 : ℝ)/2 ≤ 7/12 by norm_num)) (Nat.lt_floor_add_one _)
  have h2 := (Real.sqrt_lt' (by positivity : (0:ℝ) < (paperZ M : ℝ) + 1)).mp h1
  exact_mod_cast h2

theorem initial {L : ℕ} {B D : Finset ℕ} (hD : D ⊆ Ioc L M) :
    Grid ((schedule M X Y (paperZ M)).prod * oddLcm Y) (Transfer.residual L M X Y B D) := by
  refine residual_grid (dvd_mul_left _ _) (fun n hn he => ?_) hD
  obtain ⟨lo, hi⟩ := mem_Ioc.mp hn
  exact universal (cutoff M) (by omega) hi he

end Paper287.Schedule
