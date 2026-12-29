import Paper287.Layers
import Paper287.Rounded

/-!
# Sparsity of the smooth reserve

A second-moment estimate for prime divisors from an arbitrary finite set
of primes. The last theorem specialises this to the primes in (Y, √M].
-/

namespace Paper287.SmoothSparse
open Finset Filter Topology Paper287.Layers

noncomputable section

def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

def count (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, hit p n

def avg (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹

variable {P R : Finset ℕ} {p q : ℕ}

private theorem sum_hit (M : ℕ) (hp : 0 < p) :
    (∑ n ∈ Ioc 0 M, hit p n) = ((M / p : ℕ) : ℝ) := by
  have h := card_sites 0 M hp
  rw [Nat.zero_div, Nat.sub_zero] at h
  simp only [hit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_inj.mpr h

private theorem first (M : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (M : ℝ) * avg P - P.card ≤ ∑ n ∈ Ioc 0 M, count P n := by
  unfold avg count
  rw [sum_comm, mul_sum, show (P.card : ℝ) = ∑ _p ∈ P, (1 : ℝ) by simp, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have h := (hP p hp).pos
  rw [sum_hit _ h, ← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ (by positivity), add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := M) h).le

private theorem pair (M : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ Ioc 0 M, hit p n * hit q n) ≤
      (M : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ + if p = q then (M : ℝ) * (p : ℝ)⁻¹ else 0 := by
  by_cases e : p = q
  · subst q
    rw [if_pos rfl]
    have h : ∀ n, hit p n * hit p n = hit p n := by
      intro n
      unfold hit
      split <;> simp
    simp_rw [h]
    rw [sum_hit _ hp.pos, ← div_eq_mul_inv]
    exact le_add_of_nonneg_of_le (by positivity) Nat.cast_div_le
  · rw [if_neg e, add_zero]
    have c := (Nat.coprime_primes hp hq).mpr e
    calc
      _ ≤ ∑ n ∈ Ioc 0 M, hit (p*q) n := by
        refine sum_le_sum fun n _ => ?_
        by_cases h : p ∣ n
        · by_cases k : q ∣ n
          · simp [hit,h,k,c.mul_dvd_of_dvd_of_dvd h k]
          · simp [hit,k]
            split <;> norm_num
        · simp [hit,h]
          split <;> norm_num
      _ ≤ _ := by
        rw [sum_hit _ (mul_pos hp.pos hq.pos), mul_assoc, ← mul_inv, ← Nat.cast_mul, ← div_eq_mul_inv]
        exact Nat.cast_div_le

private theorem second (M : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ n ∈ Ioc 0 M, (count P n)^2) ≤ (M : ℝ) * avg P * avg P + M * avg P := by
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Ioc 0 M, hit p n * hit q n := by
      simp only [count, sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ p ∈ P, ((M : ℝ) * (p : ℝ)⁻¹ * avg P + M * (p : ℝ)⁻¹) := by
      refine sum_le_sum fun p hp => ?_
      have h := sum_le_sum (s := P) (fun q hq => pair M (hP p hp) (hP q hq))
      rw [sum_add_distrib, sum_ite_eq, if_pos hp, ← mul_sum] at h
      exact h
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum]; rfl

/-- A finite second-moment sieve. The error in each floor is at most one. -/
theorem variance (M : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ n ∈ Ioc 0 M, (count P n - avg P)^2) ≤
      (M : ℝ) * avg P + 2 * avg P * P.card := by
  have ha : 0 ≤ avg P := by unfold avg; positivity
  have h₁ := mul_le_mul_of_nonneg_left (first M hP) ha
  have h₂ := second M hP
  simp_rw [show ∀ x : ℝ, (x - avg P)^2 = x^2 - (2 * avg P) * x + (avg P)^2 by
      intro x; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    Nat.card_Ioc, Nat.sub_zero]
  linarith only [h₁,h₂]

/-- The estimate applies to any subset avoiding all the primes in P. -/
theorem sifted (M : ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ M)
    (hR : R ⊆ Ioc 0 M) (hd : ∀ n ∈ R, ∀ p ∈ P, ¬ p ∣ n) (ha : 0 < avg P) :
    (R.card : ℝ) * avg P ≤ 3 * M := by
  have hc : (P.card : ℝ) ≤ M := by
    have h : P ⊆ Ioc 0 M := fun p hp => mem_Ioc.mpr ⟨(hP p hp).1.pos, (hP p hp).2⟩
    exact_mod_cast (show P.card ≤ M by simpa using card_le_card h)
  apply le_of_mul_le_mul_right _ ha
  calc
    _ = ∑ _n ∈ R, (avg P)^2 := by rw [sum_const,nsmul_eq_mul,mul_assoc,sq]
    _ = ∑ n ∈ R, (count P n - avg P)^2 := by
      refine sum_congr rfl fun n hn => ?_
      have hz : count P n = 0 := sum_eq_zero fun p hp => if_neg (hd n hn p hp)
      rw [hz,zero_sub,neg_sq]
    _ ≤ ∑ n ∈ Ioc 0 M, (count P n - avg P)^2 :=
      sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := (variance M (fun p hp => (hP p hp).1)).trans (by
      linarith only [mul_le_mul_of_nonneg_left hc ha.le])

theorem mass_bound {ρ : ℝ} {M : ℕ} (hρ : 1 < ρ) (hm : 0 < M)
    (hR : R ⊆ Ioc (Rounded.lower ρ M) M) :
    (mass R : ℝ) ≤ (R.card : ℝ) * (ρ / M) := by
  have hr : 0 < ρ := zero_lt_one.trans hρ
  unfold mass
  push_cast
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_Ioc.mp (hR hn)).1
  have h : (M : ℝ) / ρ < n := Nat.lt_of_floor_lt hn'
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) h
  rw [div_le_div_iff₀ hn0 (by positivity),one_mul,mul_comm ρ]
  exact ((div_lt_iff₀ hr).mp h).le

/-- For a fixed ratio, divisibility by the smooth grid forces negligible
reciprocal mass as soon as the intervening prime band has divergent weight. -/
theorem shrink {ρ : ℝ} (hρ : 1 < ρ) (R : ℕ → Finset ℕ)
    (hR : ∀ᶠ M in atTop, R M ⊆ Ioc (Rounded.lower ρ M) M)
    (hd : ∀ᶠ M in atTop, ∀ n ∈ R M, n ∣ Rounded.oddLcm (Rounded.paperY M))
    (ha : Tendsto (fun M : ℕ =>
      ∑ p ∈ (Ioc (Rounded.paperY M) (Nat.sqrt M)).filter Nat.Prime, (p : ℝ)⁻¹)
      atTop atTop) :
    Tendsto (fun M => (Layers.mass (R M) : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hr : 0 < ρ := zero_lt_one.trans hρ
  filter_upwards [hR, hd, eventually_gt_atTop 0,
    ha.eventually (eventually_gt_atTop (3 * ρ / ε))] with M hS hD hM hA
  let P := (Ioc (Rounded.paperY M) (Nat.sqrt M)).filter Nat.Prime
  change 3 * ρ / ε < avg P at hA
  have hp : 0 < avg P := lt_trans (by positivity) hA
  have hP : ∀ p ∈ P, p.Prime ∧ p ≤ M := by
    intro p h
    obtain ⟨hi,hpr⟩ := mem_filter.mp h
    exact ⟨hpr,(mem_Ioc.mp hi).2.trans (Nat.sqrt_le_self M)⟩
  have hI : R M ⊆ Ioc 0 M := hS.trans (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
  have hN : ∀ n ∈ R M, ∀ p ∈ P, ¬ p ∣ n := by
    intro n hn p hpm hpn
    obtain ⟨hi,hpr⟩ := mem_filter.mp hpm
    exact (Rounded.oddLcm_valid _).2 p hpr (mem_Ioc.mp hi).1 (hpn.trans (hD n hn))
  have h0 : 0 ≤ (mass (R M) : ℝ) := by unfold mass; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  refine (mass_bound hρ hM hS).trans_lt ?_
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    _ = ((R M).card * avg P) * (ρ / M) := by ring
    _ ≤ 3 * M * (ρ / M) :=
      mul_le_mul_of_nonneg_right (sifted M hP hI hN hp) (by positivity)
    _ = 3 * ρ := by field_simp
    _ < _ := by rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp hA

end
end Paper287.SmoothSparse
