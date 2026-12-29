import Mathlib

/-! A strong prefix Chen estimate yields a lower bound on infinitely many
dyadic blocks with the roughness threshold evaluated at the upper endpoint. -/

open Filter Finset
open scoped Topology Classical
namespace Erdos287PrimeTheory.Chen

/-- The least prime factor condition is `minFac (2*q-1) > N^(3/11)`. -/
def strongGood (N q : ℕ) : Prop :=
  q.Prime ∧ (2*q-1).primeFactorsList.length ≤ 2 ∧ N^3 < (2*q-1).minFac^11

noncomputable section

def strongPrefix (N : ℕ) : Finset ℕ := (Ioc 0 N).filter (strongGood N)

def strongBlock (N : ℕ) : Finset ℕ := (Ioc (N/2) N).filter (strongGood N)

private theorem prefix_step (N : ℕ) :
    (strongPrefix (2*N)).card ≤ (strongPrefix N).card + (strongBlock (2*N)).card := by
  apply (Finset.card_le_card ?_).trans (Finset.card_union_le (strongPrefix N) (strongBlock (2*N)))
  intro q hq
  obtain ⟨hq, hgood⟩ := Finset.mem_filter.mp hq
  have hq' := Finset.mem_Ioc.mp hq
  apply Finset.mem_union.mpr
  by_cases h : q ≤ N
  · left
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq'.1,h⟩, hgood.1,hgood.2.1,
      (Nat.pow_le_pow_left (show N ≤ 2*N by omega) 3).trans_lt hgood.2.2⟩
  · right
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hq'.2⟩,hgood⟩

private def scale (k : ℕ) : ℝ := (2:ℝ)^k/(k:ℝ)^2

private theorem scale_step (k : ℕ) (hk : 7 ≤ k) : scale k ≤ (2/3)*scale (k+1) := by
  have hk' : (7:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have h : ((k:ℝ)+1)^2 ≤ (4/3)*(k:ℝ)^2 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ k-7 by linarith) (show (0:ℝ) ≤ k+1 by positivity)]
  unfold scale
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  rw [pow_succ (2:ℝ) k]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ 2^k by positivity)
    (show 0 ≤ (4/3)*(k:ℝ)^2-((k:ℝ)+1)^2 by linarith)]

private theorem scale_log (k : ℕ) (c : ℝ) :
    c*((2^k:ℕ):ℝ)/Real.log ((2^k:ℕ):ℝ)^2 = (c/(Real.log 2)^2)*scale k := by
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_pow, scale]
  ring

/-- A conditional arithmetic application. From the prefix hypothesis with constant
`c>0`, infinitely many powers of two have block count at least
`(c/4) N / log(N)^2`, with each companion satisfying `Ω ≤ 2` and
`minFac > N^(3/11)`. This does not assert a lower bound for every block. -/
theorem frequently_dyadic_chen_of_prefix {c : ℝ} (hc : 0 < c)
    (H : ∀ᶠ N : ℕ in atTop,
      c*(N:ℝ)/(Real.log N)^2 ≤ ((strongPrefix N).card:ℝ)) :
    ∃ᶠ k : ℕ in atTop, (c/4)*((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^2 ≤
      ((strongBlock (2^k)).card:ℝ) := by
  let A (k : ℕ) : ℝ := (strongPrefix (2^k)).card
  let B (k : ℕ) : ℝ := (strongBlock (2^k)).card
  let d := c/(Real.log 2)^2
  have hd : 0 < d := div_pos hc (sq_pos_of_pos (Real.log_pos (by norm_num)))
  have he : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hA : ∀ᶠ k : ℕ in atTop, d*scale k ≤ A k := (he.eventually H).mono (by
    intro k hk
    simpa only [scale_log] using hk)
  have hstep (k : ℕ) : A (k+1) ≤ A k + B (k+1) := by
    dsimp [A,B]
    exact_mod_cast (by simpa only [pow_succ',Nat.mul_comm 2] using prefix_step (2^k) :
      (strongPrefix (2^(k+1))).card ≤ (strongPrefix (2^k)).card + (strongBlock (2^(k+1))).card)
  by_contra hbad
  have hbad' := not_frequently.mp hbad
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hbad'.and (eventually_ge_atTop (7:ℕ)))
  have hB (k : ℕ) (hk : K ≤ k) : B k < d/4 * scale k := by
    have h := lt_of_not_ge (hK k hk).1
    rw [scale_log] at h
    calc
      B k < ((c/4)/(Real.log 2)^2)*scale k := h
      _ = _ := by dsimp [d]; ring
  have hbound (k : ℕ) (hk : K ≤ k) : A k ≤ A K + 3*d/4 * scale k := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h : 0 ≤ scale K := by unfold scale; positivity
      linarith [mul_nonneg hd.le h]
    | succ n hn ih =>
      have hx := mul_le_mul_of_nonneg_left (scale_step n (hK n hn).2)
        (show 0 ≤ 3*d/4 by positivity)
      linarith [hstep n,hB (n+1) (by omega)]
  have hzero := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).const_mul (A K)
  rw [mul_zero] at hzero
  have hevt := hzero.eventually (eventually_lt_nhds (show (0:ℝ) < d/4 by positivity))
  obtain ⟨k,hk,hAk,hs⟩ := ((eventually_ge_atTop K).and (hA.and hevt)).exists
  have hbound' := hbound k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by have := (hK k hk).2; omega)
  change A K * ((k:ℝ)^2/(2:ℝ)^k) < d/4 at hs
  have hprod : scale k * ((k:ℝ)^2 / (2:ℝ)^k) = 1 := by
    unfold scale
    field_simp
  have hx := mul_le_mul_of_nonneg_right (show d/4*scale k ≤ A K by linarith)
    (show 0 ≤ (k:ℝ)^2/(2:ℝ)^k by positivity)
  rw [mul_assoc,hprod,mul_one] at hx
  exact (not_lt_of_ge hx) hs

end
end Erdos287PrimeTheory.Chen

#print axioms Erdos287PrimeTheory.Chen.frequently_dyadic_chen_of_prefix
