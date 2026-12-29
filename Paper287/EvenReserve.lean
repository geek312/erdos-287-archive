import Paper287.Isolation
import Paper287.Pools
import Paper287.Schedule

/-!
# Even reserve for the last steps of denominator clearing

An even site is retained for each positive binary exponent up to the
cutoff. Odd cofactors distinguish all these sites, so the size bound
excludes any additional, uncontrolled denominators.
-/

noncomputable section
namespace Paper287.EvenReserve

open Finset Filter Paper287.Rounded Paper287.Schedule

variable {L M X Y : ℕ} {V : Finset ℕ}

structure Valid (L M Y : ℕ) (V : Finset ℕ) : Prop where
  sites : ∀ n ∈ V, n ∈ Ioo (L+1) M ∧ Even n
  binary : ∀ i, 1 ≤ i → i ≤ cap M 2 → ∃ u, u ∣ oddLcm Y ∧ 2^i * u ∈ V
  size : V.card ≤ cap M 2

private theorem bound_exponent {u i g : ℕ} (hu : u ∣ oddLcm Y)
    (hd : 2^g ∣ 2^i * u) : g ≤ i := by
  have h : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => Pools.odd_grid Y (dvd_trans h hu))
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((h.pow_left g).dvd_of_dvd_mul_right hd)

theorem Valid.repr (hv : Valid L M Y V) {n : ℕ} (hn : n ∈ V) :
    ∃ i u : ℕ, 1 ≤ i ∧ i ≤ cap M 2 ∧ u ∣ oddLcm Y ∧ n = 2^i*u := by
  choose! u hu using hv.binary
  let I := Icc 1 (cap M 2)
  let f := fun i => 2^i * u i
  have h (i) (hi : i ∈ I) : u i ∣ oddLcm Y ∧ f i ∈ V :=
    hu i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have mono (i j) (hj : j ∈ I) (e : f i = f j) : i ≤ j := by
    apply bound_exponent (h j hj).1
    change 2^i ∣ f j
    rw [← e]
    exact dvd_mul_right _ _
  have inj : Set.InjOn f (I : Set ℕ) :=
    fun i hi j hj e => le_antisymm (mono i j hj e) (mono j i hi e.symm)
  have e : I.image f = V := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun i hi => (h i hi).2))
    rw [card_image_of_injOn inj]
    simpa [I,Nat.card_Icc] using hv.size
  obtain ⟨i,hi,ei⟩ := mem_image.mp (e.symm ▸ hn : n ∈ I.image f)
  exact ⟨i,u i,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,(h i hi).1,ei.symm⟩

private theorem power_cutoff (hm : 0 < M) {g : ℕ} (hg : 2 ≤ g) (hc : g ≤ cap M 2) :
    2^(12*g+6) ≤ M^11 := by
  unfold cap at hc
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 12*g+6 ≤ Nat.log 2 (M^11) by omega)).trans
    (Nat.pow_log_le_self 2 (by positivity))

theorem exact_sites (hv : Valid L M Y V) (hy : 2 ≤ Y) (hx : Y ≤ X) (hm : Y^2 ≤ M) :
    ∀ n ∈ V, ExactSite M X n := by
  intro n hn
  obtain ⟨i,u,_,hi,hu,rfl⟩ := hv.repr hn
  have hgrid := Isolation.exact_grid (by omega : 0 < Y) hx hm hu
  constructor
  · intro p hp hd
    by_cases h : p = 2
    · omega
    have co := (Nat.coprime_primes hp Nat.prime_two).mpr h
    exact hgrid.1 p hp ((co.pow_right i).dvd_of_dvd_mul_left hd)
  · intro p g hp hg hd
    by_cases h : p = 2
    · subst p
      have hM : 0 < M := (pow_pos (by omega : 0 < Y) _).trans_le hm
      exact power_cutoff hM hg ((bound_exponent hu hd).trans hi)
    have co := (Nat.coprime_primes hp Nat.prime_two).mpr h
    exact hgrid.2 p g hp hg ((co.pow g i).dvd_of_dvd_mul_left hd)

private theorem square_le (n : ℕ) : n^2 ≤ 2 * 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : 3 ≤ n
    · rw [pow_succ (2 : ℕ)]
      nlinarith
    · interval_cases n <;> norm_num

/-- A coarse power bound suffices since the target is wider than M^(-1/2). -/
theorem cap_sq (hm : 2 ≤ M) : (cap M 2)^2 ≤ 2 * M := by
  have h : 2^(cap M 2) ≤ M := by
    by_cases h : 2 ≤ cap M 2
    · apply (Nat.pow_le_pow_iff_left (by decide : (11:ℕ) ≠ 0)).mp
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show cap M 2 * 11 ≤ 12 * cap M 2 + 6 by omega)).trans
        (power_cutoff (by omega) h le_rfl)
    · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show cap M 2 ≤ 1 by omega)).trans (by simpa)
  exact (square_le _).trans (Nat.mul_le_mul_left _ h)

theorem mass_bound {ρ : ℝ} (hρ : 1 < ρ) (hv : Valid (lower ρ M) M Y V) :
    (M : ℝ) * (Layers.mass V : ℝ) ≤ (cap M 2 : ℝ) * ρ := by
  have hp : 0 < ρ := by linarith
  unfold Layers.mass
  push_cast
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ V, ρ := by
      apply sum_le_sum
      intro n hn
      have h := (mem_Ioo.mp (hv.sites n hn).1).1
      have hn' : lower ρ M < n := by omega
      have hh := (Nat.floor_lt (by positivity : 0 ≤ (M : ℝ)/ρ)).mp hn'
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n)), mul_comm]
      exact ((div_lt_iff₀ hp).mp hh).le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.size) hp.le

theorem cheap {ρ : ℝ} (hρ : 1 < ρ) (V : ℕ → Finset ℕ) (H : ℕ → ℚ)
    (hv : ∀ᶠ M in atTop, Valid (lower ρ M) M (paperY M) (V M))
    (hp : ∀ᶠ M in atTop, 0 ≤ H M)
    (wide : Tendsto (fun M : ℕ => (M:ℝ)*(H M : ℝ)^2) atTop atTop) :
    ∀ᶠ M in atTop, Layers.mass (V M) ≤ H M / 40 := by
  filter_upwards [hv, hp, wide.eventually (eventually_ge_atTop (2*(40*ρ)^2)),
    eventually_ge_atTop 2] with M h hH hwide hm
  have hm' : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp' : 0 ≤ (H M : ℝ) := by exact_mod_cast hH
  have hc : (cap M 2 : ℝ)^2 ≤ 2 * M := by exact_mod_cast cap_sq hm
  change 2*(40*ρ)^2 ≤ (M:ℝ)*(H M : ℝ)^2 at hwide
  have hle : (cap M 2 : ℝ) * (40*ρ) ≤ (M:ℝ) * H M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow (M:ℝ)]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg (40*ρ))).trans
      (by linarith only [mul_le_mul_of_nonneg_left hwide hm'.le])
  have goal : (Layers.mass (V M) : ℝ) ≤ (H M : ℝ) / 40 := by
    apply (mul_le_mul_iff_right₀ hm').mp
    linarith only [mass_bound hρ h, hle]
  exact_mod_cast goal

end Paper287.EvenReserve

end
