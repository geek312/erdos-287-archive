import Erdos287PrimeTheory.Sieve.TenthCount

open Filter Finset
open scoped Topology Classical
namespace Erdos287PrimeTheory.Chen
noncomputable section

/-- The outstanding global upper estimate, at the normalization of the integral certificate. -/
def SwitchedAndDivisorUpper : Prop :=
  ∀ᶠ N : ℕ in atTop, (distinctLoss N:ℝ) + (tripleCount N:ℝ) ≤
    2*((∫ t in (1/10:ℝ)..(1/3), chenLoss t)+1/100)*
      (ErdosSeriesLimit.twinPrimeConstant*((N:ℝ)/(Real.log N)^2))

private theorem rough_rpow_iff (N r : ℕ) :
    (2*(N:ℝ))^(1/10:ℝ) ≤ r ↔ 2*N ≤ r^10 := by
  have hr : ((r:ℝ)^10)^(1/10:ℝ) = r := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg r)]
    norm_num
  calc
    _ ↔ (2*(N:ℝ))^(1/10:ℝ) ≤ ((r:ℝ)^10)^(1/10:ℝ) := by rw [hr]
    _ ↔ 2*(N:ℝ) ≤ (r:ℝ)^10 := Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num)
    _ ↔ _ := by exact_mod_cast Iff.rfl

theorem goodCount_literal (N : ℕ) :
    goodCount N = (((Ioc (N/2) N).filter fun q =>
      q.Prime ∧ (2*q-1).primeFactorsList.length ≤ 2 ∧
      ∀ r : ℕ, r.Prime → r ∣ 2*q-1 → (2*(N:ℝ))^(1/10:ℝ) ≤ r)).card := by
  unfold goodCount
  congr 1
  ext q
  simp only [roughPrimes,Finset.mem_filter,List.all_eq_true,decide_eq_true_eq,almost,companion]
  constructor
  · rintro ⟨⟨⟨hI,hq⟩,hr⟩,hcount⟩
    refine ⟨hI,hq,hcount,?_⟩
    intro r hp hd
    have hm : 2*q-1 ≠ 0 := by have := hq.two_le; omega
    exact (rough_rpow_iff N r).mpr (hr r ((Nat.mem_primeFactorsList_iff_dvd hm hp).mpr hd))
  · rintro ⟨hI,hq,hcount,hr⟩
    refine ⟨⟨⟨hI,hq⟩,?_⟩,hcount⟩
    intro r hmem
    have hp := Nat.prime_of_mem_primeFactorsList hmem
    have hm : 2*q-1 ≠ 0 := by have := hq.two_le; omega
    exact (rough_rpow_iff N r).mp (hr r hp ((Nat.mem_primeFactorsList_iff_dvd hm hp).mp hmem))

/-- Under the stated arithmetic upper bound the requested literal cardinality has
a positive rational lower coefficient, with u=10 and c=13/500. -/
theorem dyadic_chen_erdos287_of_combined_upper (h : SwitchedAndDivisorUpper) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (13/500:ℝ)*N/(Real.log N)^2 ≤
      ((((Ioc (N/2) N).filter fun q =>
        q.Prime ∧ (2*q-1).primeFactorsList.length ≤ 2 ∧
        ∀ r : ℕ, r.Prime → r ∣ 2*q-1 → (2*(N:ℝ))^(1/10:ℝ) ≤ r)).card : ℝ) := by
  apply eventually_atTop.mp
  filter_upwards [dyadic_chen_of_combined_upper h] with N hN
  rw [← goodCount_literal]
  have hU : 0 ≤ (N:ℝ)/(Real.log N)^2 := by positivity
  have hc : 13/500 ≤ (1/25:ℝ)*ErdosSeriesLimit.twinPrimeConstant := by
    linarith [RoughSieve.twin_constant_lower]
  calc
    _ = (13/500:ℝ)*((N:ℝ)/(Real.log N)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc hU).trans (by simpa only [mul_assoc] using hN)

end
end Erdos287PrimeTheory.Chen
