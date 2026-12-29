import Erdos287GapTheory.Combinatorics.Arithmetic
import Erdos287GapTheory.Combinatorics.Intervals

/-!
# Short reciprocal chains with maximum at most 157

At each upper endpoint `U`, the table in `small_denominator_gap` supplies two
consecutive omitted denominators.  Both omissions follow from the prime-power
localization lemma `Erdos287GapTheory.forbiddenPower`.  Every cofactor range in
the table has size at most three.  The terminal interval has harmonic mass less
than one, so a chain with gaps at most two must lie strictly below the pair.
-/

namespace Erdos287PrimeTheory
open Erdos287GapTheory Finset

/-- For a zero-sum obstruction one inverts only those cofactors actually
occurring at the top prime-power layer.  The guaranteed congruence is modulo
the prime, independently of the positive layer exponent. -/
theorem prime_power_localization {S : Finset ℕ} {p v L : ℕ}
    (hp : p.Prime) (hv : 0 < v) (hpos : ∀ n ∈ S, n ≠ 0)
    (hsum : ∑ n ∈ S, (n : ℚ)⁻¹ = 1)
    (hL : ∀ n ∈ S, p ^ v ∣ n → n / p ^ v ∣ L) :
    p ∣ ∑ n ∈ S.filter (fun n => p ^ v ∣ n), L / (n / p ^ v) :=
  topLayer hp hv hpos hsum hL

/-- On six or fewer cofactor positions the common multiplier can be fixed at
60. The selected positions prime to `p` satisfy the displayed congruence. -/
theorem top_six_cofactors {S : Finset ℕ} {U p v : ℕ} (hp : p.Prime)
    (hv : 0 < v) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ U)
    (hm : U / p^v ≤ 6) (hsum : ∑ n ∈ S, (n : ℚ)⁻¹ = 1) :
    p ∣ ∑ n ∈ S.filter (fun n => p^v ∣ n ∧ ¬ p ∣ n / p^v), 60 / (n / p^v) := by
  have hcof {n : ℕ} (hn : n ∈ S) (hd : p^v ∣ n) : n / p^v ∣ 60 := by
    have hpos : 0 < n / p^v :=
      Nat.div_pos (Nat.le_of_dvd (bounds n hn).1 hd) (pow_pos hp.pos v)
    have hup := (Nat.div_le_div_right (c:=p^v) (bounds n hn).2).trans hm
    generalize n / p^v = j at hpos hup ⊢
    interval_cases j <;> decide
  by_cases h60 : p ∣ 60
  · apply Finset.dvd_sum
    intro n hn
    obtain ⟨hn,hd,hunit⟩ := mem_filter.mp hn
    exact (hp.dvd_mul.mp (by simpa [Nat.div_mul_cancel (hcof hn hd)] using h60 :
      p ∣ 60 / (n / p^v) * (n / p^v))).resolve_right hunit
  · have heq : S.filter (fun n => p^v ∣ n ∧ ¬ p ∣ n / p^v) =
        S.filter (fun n => p^v ∣ n) := by
      ext n
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,fun hd => h60 (hd.trans (hcof h.1 h.2))⟩⟩
    rw [heq]
    exact prime_power_localization hp hv (fun n hn => (bounds n hn).1.ne') hsum (fun _ => hcof)

/-- The congruence cannot be strengthened uniformly to the full power.
Here the two terms at the highest 3-adic layer are 27 and 54. -/
theorem top_power_modulus_counterexample :
    let S : Finset ℕ := {2, 3, 9, 27, 54}
    (∑ n ∈ S, (n : ℚ)⁻¹) = 1 ∧
    ¬ (3:ℕ)^3 ∣ ∑ n ∈ S.filter (fun n => 3^3 ∣ n), 60 / (n / 3^3) := by
  decide +kernel

/-- An omitted consecutive pair separates the entire chain when its gaps are
at most two. The hypothesis on the harmonic mass rules out the upper side. -/
theorem terminal_harmonic_deficit {k U t : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hs : StrictMono n) (h1 : (∑ i, 1 / (n i : ℚ)) = 1)
    (hU : n ⟨k-1, by omega⟩ ≤ U) (hg : max_gap k n ≤ 2)
    (ht : t ∉ denominators n) (ht1 : t+1 ∉ denominators n)
    (hmass : (∑ j ∈ Icc (t+2) U, (j:ℚ)⁻¹) < 1) :
    n ⟨k-1, by omega⟩ < t := by
  by_contra! hlast
  have hne : n ⟨k-1, by omega⟩ ≠ t := fun h => ht (mem_denominators.mpr ⟨_,h⟩)
  by_cases hlow : n ⟨0, by omega⟩ ≤ t
  · have := three_le_max_gap_of_consecutive_omissions hk n hlow (by omega) ht ht1
    omega
  · have hfirst : n ⟨0, by omega⟩ ≠ t+1 := fun h => ht1 (mem_denominators.mpr ⟨_,h⟩)
    have hsub : denominators n ⊆ Icc (t+2) U := by
      intro j hj
      obtain ⟨lo,hi⟩ := denominators_bounds (by omega) hs hj
      exact mem_Icc.mpr ⟨by omega, hi.trans hU⟩
    have H := sum_le_sum_of_subset_of_nonneg (f:=fun j : ℕ => (j:ℚ)⁻¹)
      hsub (by intros; positivity)
    rw [sum_denominators_reciprocals_rat hs,h1] at H
    linarith

/-- Six pairs of prime-power obstructions suffice for the full small interval. -/
theorem small_denominator_gap {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hs : StrictMono n) (hf : 1 < n ⟨0, by omega⟩)
    (h1 : (∑ i, 1/(n i:ℚ)) = 1) (hM : n ⟨k-1, by omega⟩ ≤ 157) :
    3 ≤ Erdos287GapTheory.max_gap k n := by
  by_contra! h
  have hg : max_gap k n ≤ 2 := by omega
  have total := (sum_denominators_reciprocals_rat hs).trans h1
  have omitted {U p v z : ℕ} (hp : p.Prime) (hv : 0 < v)
      (hm : n ⟨k-1, by omega⟩ ≤ U) (hb : B (U / p^v) < p) (hz : p^v ∣ z) :
      z ∉ denominators n := by
    apply fun hmem => forbiddenPower hp hv (U:=U) (S:=denominators n) ?_ total hb z hmem hz
    intro j hj
    obtain ⟨low,hi⟩ := denominators_bounds (by omega) hs hj
    exact ⟨by omega, hi.trans hm⟩
  have descend {U t p v q w : ℕ} (hm : n ⟨k-1, by omega⟩ ≤ U)
      (certificate : p.Prime ∧ 0 < v ∧ B (U / p^v) < p ∧ p^v ∣ t ∧
          q.Prime ∧ 0 < w ∧ B (U / q^w) < q ∧ q^w ∣ t+1 ∧ U < 2*t+3) :
      n ⟨k-1, by omega⟩ ≤ t-1 := by
    obtain ⟨hp,hv,hb,hz,hq,hw,hc,hz1,hlen⟩ := certificate
    have mass : (∑ j ∈ Icc (t+2) U, (j:ℚ)⁻¹) < 1 := by
      calc
        _ ≤ ∑ _j ∈ Icc (t+2) U, ((t:ℚ)+2)⁻¹ := by
          apply sum_le_sum
          intro j hj
          apply inv_anti₀ (by positivity)
          exact_mod_cast (mem_Icc.mp hj).1
        _ = ((U+1-(t+2):ℕ):ℚ) / ((t:ℚ)+2) := by
          simp [Nat.card_Icc, div_eq_mul_inv]
        _ < 1 := by
          apply (div_lt_one (by positivity)).mpr
          exact_mod_cast (show U+1-(t+2) < t+2 by omega)
    have W := terminal_harmonic_deficit hk n hs h1 hm hg
      (omitted hp hv hm hb hz) (omitted hq hw hm hc hz1) mass
    omega
  have u80 := descend (t:=81) (p:=3) (v:=4) (q:=41) (w:=1) hM (by decide)
  have u45 := descend (t:=46) (p:=23) (v:=1) (q:=47) (w:=1) u80 (by decide)
  have u24 := descend (t:=25) (p:=5) (v:=2) (q:=13) (w:=1) u45 (by decide)
  have u15 := descend (t:=16) (p:=2) (v:=4) (q:=17) (w:=1) u24 (by decide)
  have u6 := descend (t:=7) (p:=7) (v:=1) (q:=2) (w:=3) u15 (by decide)
  have u3 := descend (t:=4) (p:=2) (v:=2) (q:=5) (w:=1) u6 (by decide)
  have hsub : denominators n ⊆ Icc 2 3 := by
    intro j hj
    obtain ⟨lo,hi⟩ := denominators_bounds (by omega) hs hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have H := sum_le_sum_of_subset_of_nonneg (f:=fun j : ℕ => (j:ℚ)⁻¹)
    hsub (by intros; positivity)
  rw [total] at H
  exact (not_le_of_gt (by decide +kernel : (∑ j ∈ Icc 2 3, ((j:ℕ):ℚ)⁻¹) < 1)) H

end Erdos287PrimeTheory
