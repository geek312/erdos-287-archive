import Erdos287PrimeTheory.SwitchedLi

/-! Elementary uniform bounds on the rows of the dyadic switched sieve. -/
open Finset Filter Real OAI.LargePrimeGaps
open scoped Classical Topology
namespace Erdos287PrimeTheory.Chen
noncomputable section

abbrev windowX (N : ℕ) : ℝ := 2*(N:ℝ)
abbrev rowLo (N : ℕ) (a : ℕ × ℕ) : ℝ :=
  max (a.2:ℝ) ((N:ℝ)/((a.1:ℝ)*a.2))
abbrev rowHi (N : ℕ) (a : ℕ × ℕ) : ℝ :=
  windowX N/((a.1:ℝ)*a.2)

theorem row_endpoint_sizes {N : ℕ} {a : ℕ × ℕ} (ha : a ∈ switchRows N) :
    (windowX N)^(1/3:ℝ) ≤ rowLo N a ∧ rowLo N a ≤ rowHi N a ∧ rowHi N a ≤ windowX N := by
  obtain ⟨r,s⟩ := a
  obtain ⟨_,_,hr,_,hs,_,_,_,_,hp,_⟩ := mem_switchRows.mp ha
  have h₁ : (windowX N)^(1/3:ℝ) ≤ (s:ℝ) := by
    rw [one_div,Real.rpow_inv_le_iff_of_pos (by positivity : 0≤windowX N)
      (Nat.cast_nonneg s) (by norm_num),Real.rpow_ofNat]
    dsimp [windowX]; exact_mod_cast hp
  have hpos : (1:ℝ) ≤ (r:ℝ)*s := by exact_mod_cast Nat.mul_pos hr.pos hs.pos
  exact ⟨h₁.trans (le_max_left ..),(clippedLiRow_endpoints ha).2,
    div_le_self (by positivity) hpos⟩

/-- Each eligible product is a different positive integer at most 2N. -/
theorem reciprocal_row_products (N : ℕ) :
    (∑ a ∈ switchRows N, 1/((a.1:ℝ)*a.2)) ≤ (harmonic (2*N):ℝ) := by
  let f (a : ℕ × ℕ) := a.1*a.2
  have incl : (switchRows N).image f ⊆ Icc 1 (2*N) := by
    intro n hn
    obtain ⟨⟨r,s⟩,ha,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,hr,_,hs,_,_,_,_,_,h⟩ := mem_switchRows.mp ha
    have hle : s ≤ s^2 := by nlinarith [hs.two_le]
    exact mem_Icc.mpr ⟨Nat.mul_pos hr.pos hs.pos,(Nat.mul_le_mul_left r hle).trans h.le⟩
  calc
    _ = ∑ n ∈ (switchRows N).image f, 1/(n:ℝ) := by
      rw [sum_image (switch_row_product_injective N)]
      simp
    _ ≤ ∑ n ∈ Icc 1 (2*N), 1/(n:ℝ) :=
      sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)
    _ = _ := by simp [harmonic_eq_sum_Icc,one_div]

theorem sum_rowHi (N : ℕ) :
    (∑ a ∈ switchRows N, rowHi N a) ≤ windowX N*(harmonic (2*N):ℝ) := by
  simpa [rowHi,div_eq_mul_inv,Finset.mul_sum] using
    mul_le_mul_of_nonneg_left (reciprocal_row_products N) (show 0≤windowX N by positivity)

/-- Uniformly in the mask, the removed primes cost at most two logarithms of the modulus. -/
theorem prime_mask_card {m : ℕ} (hm : 0 < m) (S : Finset ℕ) (hp : ∀ v ∈ S, v.Prime) :
    (((S.filter (fun v => ¬v.Coprime m)).card:ℕ):ℝ) ≤ 2*Real.log (m:ℝ) := by
  have incl : S.filter (fun v => ¬v.Coprime m) ⊆ m.primeFactors := by
    intro p h
    obtain ⟨hs,hc⟩ := mem_filter.mp h
    have hprime := hp p hs
    exact Nat.mem_primeFactors.mpr ⟨hprime,not_not.mp (fun hn => hc (hprime.coprime_iff_not_dvd.mpr hn)),hm.ne'⟩
  have pw : 2^m.primeFactors.card ≤ m := calc
    _ = ∏ _p ∈ m.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod' (fun p h => (Nat.mem_primeFactors.mp h).1.two_le)
    _ ≤ _ := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have pl : (2:ℝ)^m.primeFactors.card ≤ m := by exact_mod_cast pw
  have logpw := Real.log_le_log (by positivity) pl
  rw [Real.log_pow] at logpw
  have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcard : (((S.filter (fun v => ¬v.Coprime m)).card:ℕ):ℝ) ≤ m.primeFactors.card := by
    exact_mod_cast card_le_card incl
  nlinarith only [hcard,logpw,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m.primeFactors.card)]

/-- The logarithmic loss for removing the prime divisors of the cofactor is
smaller than one unweighted row error at any fixed logarithmic exponent. -/
theorem eventually_mask_cost (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, X^(1/3:ℝ) ≤ u → 2*Real.log X ≤ u/(Real.log X)^A := by
  have tiny := (isLittleO_log_rpow_rpow_atTop ((A+1:ℕ):ℝ) (by norm_num : (0:ℝ)<1/3)).bound
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [tiny,eventually_gt_atTop (1:ℝ)] with X h hX
  intro u hu
  have L := Real.log_pos hX
  have h' : (Real.log X)^(A+1) ≤ (1/2:ℝ)*X^(1/3:ℝ) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg L.le _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤X) _)] using h
  rw [pow_succ] at h'
  apply (le_div_iff₀ (pow_pos L A)).mpr
  nlinarith only [h',hu]

end
end Erdos287PrimeTheory.Chen
