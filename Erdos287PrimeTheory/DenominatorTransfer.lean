import Erdos287_Prime_Certificate
import Erdos287GapTheory.Combinatorics.Arithmetic
import Erdos287GapTheory.Combinatorics.Intervals

/-! Finite prime-pair certificates as obstructions to Egyptian fractions with
successive gaps at most two. The bound on arity uses a fixed certified pair
and an independent estimate on the first denominator. -/
namespace Erdos287PrimeTheory
open Finset Erdos287GapTheory Erdos287Certificate

private theorem gap_of_pair {k K q : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hs : StrictMono n) (hf : 1 < n ⟨0, by omega⟩)
    (h1 : ∑ i, 1/(n i : ℚ) = 1) (good : Good q)
    (small : B K < q) (quot : n ⟨k-1, by omega⟩ / q ≤ K)
    (left : n ⟨0, by omega⟩ ≤ 2*q-1) (right : 2*q ≤ n ⟨k-1, by omega⟩) :
    3 ≤ max_gap k n := by
  have hq := good.1.two_le
  have bounds (a : ℕ) (ha : a ∈ denominators n) :
      0 < a ∧ a ≤ n ⟨k-1, by omega⟩ := by
    have h := denominators_bounds (by omega) hs ha
    exact ⟨by omega,h.2⟩
  have total := (sum_denominators_reciprocals_rat hs).trans h1
  have hcomp : q ≤ 2*q-1 := by omega
  have hquot := Nat.div_le_div_left hcomp (a := n ⟨k-1, by omega⟩) good.1.pos
  apply three_le_max_gap_of_consecutive_omissions hk n left (by omega)
  · intro h
    exact forbiddenPrime_of_quotient_le good.2 bounds total (hquot.trans quot)
      (small.trans_le hcomp) _ h (dvd_refl _)
  · intro h
    apply forbiddenPrime_of_quotient_le good.1 bounds total quot small _ h
    exact ⟨2, by omega⟩

/-- The finite window certificate supplies an omitted pair for each maximum in
the interval. The floor at odd maxima preserves the upper endpoint. -/
theorem gap_of_certified_maximum {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hs : StrictMono n) (hf : 1 < n ⟨0, by omega⟩)
    (h1 : ∑ i, 1/(n i : ℚ) = 1)
    (lo : 158 ≤ n ⟨k-1,by omega⟩) (hi : n ⟨k-1,by omega⟩ ≤ 2*10^200+1) :
    3 ≤ max_gap k n := by
  let M := n ⟨k-1,by omega⟩
  change 158 ≤ M at lo
  change M ≤ _ at hi
  obtain ⟨q,hq,leq,ltq⟩ := (window_iff (M/2)).mp
    (finite_coverage (M/2) (by omega) (by omega))
  have qpos := hq.1.pos
  have first := first_denominator_le_div_exp_add_one hk hs hf
    ((sum_reciprocals_rat_iff_real n).mp h1)
  change (n ⟨0,by omega⟩ : ℝ) ≤ (M:ℝ)/Real.exp 1+1 at first
  have e : (5/2:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have Mpos : (0:ℝ) ≤ M := by positivity
  have f := div_le_div_of_nonneg_left Mpos (by norm_num : (0:ℝ)<5/2) e.le
  have left : n ⟨0,by omega⟩ ≤ M/2 := by
    have r : 2*(n ⟨0,by omega⟩ : ℝ) ≤ M := by
      have hb : (158:ℝ) ≤ M := by exact_mod_cast lo
      linarith
    have h : 2*n ⟨0,by omega⟩ ≤ M := by exact_mod_cast r
    omega
  apply gap_of_pair (K:=3) hk n hs hf h1 hq
  · have : B 3 = 11 := by decide
    omega
  · change M / q ≤ 3
    have := (Nat.div_lt_iff_lt_mul qpos).mpr (show M < 4*q by omega)
    omega
  · omega
  · change 2*q ≤ M
    omega

private theorem index_lower {k : ℕ} (hk : 0 < k) {n : Fin k → ℕ}
    (hs : StrictMono n) (i : Fin k) : n ⟨0,hk⟩ + i.val ≤ n i := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => simp
  | succ i ih =>
    have step := hs (show (⟨i,by omega⟩ : Fin k) < ⟨i+1,hi⟩ from by exact Nat.lt_succ_self i)
    have prev := ih (by omega)
    change n ⟨0,hk⟩ + (i+1) ≤ n ⟨i+1,hi⟩
    change n ⟨0,hk⟩ + i ≤ n ⟨i,by omega⟩ at prev
    omega

/-- A sequence of k distinct denominators of reciprocal sum one satisfies
exp(1)(a-1) ≤ a+k-1, where a is its least denominator. -/
theorem arity_harmonic_bound {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hs : StrictMono n) (hf : 1 < n ⟨0,by omega⟩)
    (h1 : ∑ i, 1/(n i : ℚ) = 1) :
    Real.exp 1 * ((n ⟨0,by omega⟩ : ℝ)-1) ≤ n ⟨0,by omega⟩ + (k:ℝ)-1 := by
  let a := n ⟨0,by omega⟩
  let t : Fin k → ℕ := fun i => a+i.val
  have inj : StrictMono t := fun i j hij => Nat.add_lt_add_left hij a
  have sub : denominators t ⊆ Icc a (a+k-1) := by
    intro x hx
    obtain ⟨i,rfl⟩ := mem_denominators.mp hx
    change a+i.val ∈ _
    exact mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
  have ha : 1<a := hf
  have sumle : 1 ≤ ∑ x ∈ Icc a (a+k-1), (x:ℝ)⁻¹ := calc
    (1:ℝ) = ∑ i, 1/(n i:ℝ) := ((sum_reciprocals_rat_iff_real n).mp h1).symm
    _ ≤ ∑ i, 1/(t i:ℝ) := by
      apply sum_le_sum
      intro i _
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0<t i by change 0<a+i.val; omega)
      · exact_mod_cast index_lower (by omega) hs i
    _ = ∑ x ∈ denominators t, (x:ℝ)⁻¹ := (sum_denominators_reciprocals_real inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
  have hlog := sumle.trans (sum_reciprocals_Icc_le_log_div ha (by omega))
  have hap : (0:ℝ)<(a:ℝ)-1 := by exact_mod_cast (show (1:ℝ)<a by exact_mod_cast ha) |> sub_pos.mpr
  have hb : (0:ℝ)<((a+k-1 : ℕ):ℝ) := by exact_mod_cast (show 0<a+k-1 by omega)
  have h := (le_div_iff₀ hap).mp ((Real.le_log_iff_exp_le (div_pos hb hap)).mp hlog)
  change Real.exp 1 * ((a:ℝ)-1) ≤ (a:ℝ)+(k:ℝ)-1
  simpa [Nat.cast_sub (show 1 ≤ a+k by omega)] using h

private theorem last_le_of_small_gaps {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hg : max_gap k n ≤ 2) :
    n ⟨k-1,by omega⟩ ≤ n ⟨0,by omega⟩ + 2*(k-1) := by
  have h (i : ℕ) (hi : i < k) : n ⟨i,hi⟩ ≤ n ⟨0,by omega⟩+2*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := (max_gap_le_iff n).mp hg ⟨i,by omega⟩
      change n ⟨i+1,hi⟩ - n ⟨i,by omega⟩ ≤ 2 at step
      have prev := ih (by omega)
      omega
  exact h _ (by omega)

private def anchor : Row := Row.big 20715291 639 5 5

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem anchor_good : Good anchor.q :=
  anchor.sound (by decide +kernel)

/-- The last Proth row also obstructs large maxima when only the arity is bounded.
Its companion lies above every possible first denominator in this range. -/
theorem gap_of_certified_arity_large_maximum {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hs : StrictMono n) (hf : 1 < n ⟨0,by omega⟩)
    (h1 : ∑ i, 1/(n i : ℚ) = 1) (hsize : k ≤ 2*10^200)
    (hlarge : 2*10^200+1 < n ⟨k-1,by omega⟩) : 3 ≤ max_gap k n := by
  by_contra! bad
  have harmonic := arity_harmonic_bound hk n hs hf h1
  let a := n ⟨0,by omega⟩
  change Real.exp 1 * ((a:ℝ)-1) ≤ (a:ℝ)+(k:ℝ)-1 at harmonic
  have ha : (1:ℝ) < a := by exact_mod_cast hf
  have num := mul_le_mul_of_nonneg_right
    (show (5/2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) (sub_nonneg.mpr ha.le)
  have hfirstR : 3*(a:ℝ) ≤ 2*(k:ℝ)+3 := by linarith
  have hfirst : 3*a ≤ 2*k+3 := by exact_mod_cast hfirstR
  have last := last_le_of_small_gaps hk n (by omega)
  change n ⟨k-1,by omega⟩ ≤ a+2*(k-1) at last
  have anchorLow : 9*10^199 < anchor.q := by decide +kernel
  have anchorHigh : anchor.q < 10^200 := by decide +kernel
  have quo : n ⟨k-1,by omega⟩ / anchor.q ≤ 6 := by
    have h := (Nat.div_lt_iff_lt_mul anchor_good.1.pos).mpr
      (show n ⟨k-1,by omega⟩ < 7*anchor.q by omega)
    omega
  have g := gap_of_pair (K:=6) hk n hs hf h1 anchor_good
    (by
      have hb : B 6 = 147 := by decide
      omega) quo
    (show a ≤ 2*anchor.q-1 by omega) (by omega)
  omega

end Erdos287PrimeTheory