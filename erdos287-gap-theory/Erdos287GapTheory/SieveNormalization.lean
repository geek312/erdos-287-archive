import Erdos287GapTheory.SelbergMean
import Erdos287PrimeTheory.Vendor.Medium

namespace Erdos287GapTheory.AffineSieve
open Finset

theorem inv_density_le {P : ℕ} (hp : 0<P) :
    (residueDensity P)⁻¹ ≤ (1+Real.log P)^2 := by
  have ht : 0<(P.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hs : (∑ d ∈ P.divisors, (d.totient:ℝ)) = P := by exact_mod_cast Nat.sum_totient P
  have hs' : P.divisors ⊆ Icc 1 P := fun d hd => mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hp,
     Nat.le_of_dvd hp (Nat.mem_divisors.mp hd).1⟩
  calc
    (residueDensity P)⁻¹ = (P:ℝ)/P.totient := by simp [residueDensity]
    _ = ∑ d ∈ P.divisors, (d.totient:ℝ)/P.totient := by rw [← sum_div,hs]
    _ ≤ ∑ d ∈ P.divisors, (1:ℝ)/(P/d).totient := by
      apply sum_le_sum
      intro d hd
      have hdv := (Nat.mem_divisors.mp hd).1
      have hpos : 0<P/d := Nat.div_pos (Nat.le_of_dvd hp hdv) (Nat.pos_of_dvd_of_pos hdv hp)
      have hprod := Nat.totient_super_multiplicative d (P/d)
      rw [Nat.mul_div_cancel' hdv] at hprod
      apply (div_le_div_iff₀ ht (by exact_mod_cast Nat.totient_pos.mpr hpos)).mpr
      simpa only [one_mul] using (show (d.totient:ℝ)*(P/d).totient ≤ P.totient by exact_mod_cast hprod)
    _ = ∑ d ∈ P.divisors, (1:ℝ)/d.totient := Nat.sum_div_divisors P (fun d => (1:ℝ)/d.totient)
    _ ≤ ∑ d ∈ Icc 1 P, (1:ℝ)/d.totient :=
      sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => by positivity)
    _ ≤ (harmonic P:ℝ)^2 := OAI.LargePrimeGaps.sum_totient_reciprocal_le P
    _ ≤ (1+Real.log P)^2 := by
      have hh := harmonic_le_one_add_log P
      have hp' : (0:ℝ) ≤ (harmonic P:ℝ) := (Real.log_nonneg (by exact_mod_cast (Nat.succ_pos P) : (1:ℝ)≤(P+1:ℕ))).trans (log_add_one_le_harmonic P)
      nlinarith [sq_nonneg ((1+Real.log P)-(harmonic P:ℝ)),mul_nonneg hp' (sub_nonneg.mpr hh)]

noncomputable def sieveMass (P : ℕ) (y : ℝ) : ℝ :=
   ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => Squarefree n ∧ P.Coprime n), (n.totient:ℝ)⁻¹

/-- Uniform distribution-function estimate on normalized logarithmic coordinates. -/
theorem sieve_cdf {P : ℕ} (hp : 0<P) {R u : ℝ} (hR : 1<R) (hu : 0≤u) :
    |sieveMass P (R^u)/(residueDensity P*Real.log R)-u| ≤
      ((2+Real.log P)*Real.exp 4)*(1+Real.log P)^2/Real.log R := by
  have h0 := Real.log_pos hR
  have hr : 0<residueDensity P := div_pos (by exact_mod_cast Nat.totient_pos.mpr hp)
    (by exact_mod_cast hp)
  have hh := selberg_mertens hp (Real.one_le_rpow hR.le hu)
  change |sieveMass P (R^u)-residueDensity P*Real.log (R^u)| ≤ _ at hh
  rw [Real.log_rpow (by linarith : 0<R)] at hh
  have hid : sieveMass P (R^u)/(residueDensity P*Real.log R)-u =
      (sieveMass P (R^u)-residueDensity P*(u*Real.log R))/(residueDensity P*Real.log R) := by
    field_simp
  rw [hid,abs_div,abs_of_pos (mul_pos hr h0)]
  apply (div_le_div_of_nonneg_right hh (mul_pos hr h0).le).trans
  rw [← div_div,div_eq_mul_inv _ (residueDensity P)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inv_density_le hp) (by
      have hl := Real.log_nonneg (show (1:ℝ)≤P by exact_mod_cast hp)
      positivity)) h0.le

end Erdos287GapTheory.AffineSieve
