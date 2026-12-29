import Paper287.Quarter

/-! Power-length specialization of Theorem 1.5(ii). -/

namespace Paper287
open Filter Finset
noncomputable section

def lengthAt (s : ℝ) (M : ℕ) := ⌈(M : ℝ)^s⌉₊

def thresholdAt (s c : ℝ) (M : ℕ) := ⌈c * (M : ℝ)^s / Real.log M⌉₊

/-- The sole analytic input here concerns prime counts at one scale. -/
def PrimeInput (s c : ℝ) : Prop :=
  Sublinear fun M => (badStarts M (lengthAt s M) (thresholdAt s c M)).card

private theorem length_control {s a : ℝ} (hs : 0 < s) (ha : s < a)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, (lengthAt s M : ℝ) ≤ δ * (M : ℝ)^a := by
  have large := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [large.eventually (eventually_ge_atTop (2/δ)),eventually_ge_atTop 1]
    with M hM h1
  change 2/δ ≤ (M : ℝ)^(a-s) at hM
  have one : (1 : ℝ) ≤ M := by exact_mod_cast h1
  have pos : (0 : ℝ) < M := by linarith
  rw [Real.rpow_sub pos, div_le_div_iff₀ hd (by positivity)] at hM
  have big := Real.one_le_rpow one hs.le
  unfold lengthAt
  linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (M : ℝ)^s by positivity)]

theorem PrimeInput.supply {s c : ℝ} (p : PrimeInput s c)
    (hs : 0 < s) (hs' : s < 1) (hc : 0 < c) :
    ShortSupply (lengthAt s) (thresholdAt s c) (2/c) := by
  refine ⟨by positivity,?_,?_,p⟩
  · filter_upwards [eventually_ge_atTop 2] with M m
    have one : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
    have pos : (0 : ℝ) < M := by linarith
    have lg := Real.log_pos one
    have ht : c * (M : ℝ)^s / Real.log M ≤ (thresholdAt s c M : ℝ) := Nat.le_ceil _
    have hh : (M : ℝ)^s ≤ (lengthAt s M : ℝ) := Nat.le_ceil _
    refine ⟨(Nat.cast_pos (α := ℝ)).mp <| lt_of_lt_of_le (by positivity) hh,
      (Nat.cast_pos (α := ℝ)).mp <| lt_of_lt_of_le (by positivity) ht, ?_⟩
    have big := Real.one_le_rpow one.le hs.le
    have bound : (lengthAt s M : ℝ) ≤ 2*(M : ℝ)^s := by
      unfold lengthAt
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (M : ℝ)^s by positivity)]
    refine bound.trans ?_
    rw [show 2 * (M : ℝ)^s = c * (M : ℝ)^s / Real.log M *
        (2/c * Real.log M) by field_simp]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  · intro δ hd
    simpa only [Real.rpow_one] using length_control hs hs' hd

/-- Both main estimates with H = ceil(M^(1/20+ε)) and arbitrary coefficient
below one quarter, from the one-scale count at a strictly smaller exponent. -/
theorem walls_power {s c ε : ℝ} (p : PrimeInput s c)
    (hs : 0 < s) (hs' : s < 1) (hc : 0 < c) (gap : s < 1/20 + ε)
    (A : ℕ → Finset ℕ)
    (r : Sublinear (fun M => Real.log M * (exceptions M (A M)).card))
    {a : ℝ} (ha : a < 1/4) :
    ∀ᶠ M : ℕ in atTop, ∀ L, Cover L M (A M) → 2*L < M →
      let H := (lengthAt (1/20+ε) M : ℝ)
      a * M ≤ H * (highWalls M (A M)).card ∧
      (∑ n ∈ Ioc L M, (1 : ℝ) / n) + 1 / (M : ℝ) + a/H ≤
        2 * (∑ n ∈ A M, (1 : ℝ) / n) := by
  filter_upwards [quarter_asymptotic (p.supply hs hs' hc) A r ha,
    length_control hs gap zero_lt_one] with M h len
  rw [one_mul] at len
  exact fun L cv lo => h L cv lo _ (len.trans (Nat.le_ceil _))

/-- Explicit constant 1/32 in the power-saving conclusion. -/
theorem ratio_power {s c ε : ℝ} (p : PrimeInput s c)
    (hs : 0 < s) (hs' : s < 1) (hc : 0 < c) (gap : s < 1/20 + ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (L : ℕ) (A : Finset ℕ), 0 < L → Cover L M A →
      (∑ n ∈ A, (1 : ℚ) / n) = 1 →
        (M : ℝ) / L ≤ Real.exp 2 * (1 - (1/32) * (M : ℝ)^(-(1/20+ε))) := by
  filter_upwards [exceptional_ratio (p.supply hs hs' hc), length_control hs gap zero_lt_one]
    with M h len
  intro L A l cv mass
  rw [one_mul] at len
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ M), ← div_eq_mul_inv, div_div]
  exact h L A l cv mass _ len

end
end Paper287
