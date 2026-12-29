import Erdos287.Scheme7Decision

/-!
# The eleven-group criterion with a pair constant near 11/3

Scheme 7 uses a stronger pair estimate (3.58), which is not supplied by
a level only just above 6/11. Here we keep the same geometry and cutoff
but use a larger first moment. The finite summation arguments are adapted
from Scheme6UnconditionalFinitenessReduction. Analytic estimates on the
individual sites and their distinct pairs are explicit hypotheses.
-/

namespace Erdos287.Scheme8
open Finset Scheme5 Scheme7
variable {m : ℕ}

def hit (F : ElevenArray m) (n : ℕ) (g : Fin 11) (i : Fin m) : ℕ :=
  if Nat.Prime (F.slope g i * n + 1) then 1 else 0

private theorem hits_eq (F : ElevenArray m) (n : ℕ) (g : Fin 11) :
    F.counts n g = ∑ i, hit F n g i := by
  simp [ElevenArray.counts, hit]

private theorem pair_hits_eq (F : ElevenArray m) (n : ℕ) (g : Fin 11) :
    F.counts n g * (F.counts n g - 1) =
    ∑ i, ∑ j, if i = j then 0 else hit F n g i * hit F n g j := by
  apply Nat.add_right_cancel (m := F.counts n g)
  rw [show F.counts n g * (F.counts n g - 1) + F.counts n g =
      F.counts n g * F.counts n g by
    cases F.counts n g with
    | zero => decide
    | succ t => simp only [Nat.succ_sub_one]; ring]
  rw [hits_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  have diag : hit F n g i = ∑ j : Fin m, if i = j then hit F n g i else 0 := by simp
  conv_rhs => rhs; rw [diag]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : i = j
  · subst j
    simp [hit]
  · simp [h]

/-- With W the mass, every individual marked prime has weight at least
α W. Every ordered pair of distinct marks in a group has weight at most
β α² W. The normalized first moment is required to reach μ. -/
def LocalizedMoments (F : ElevenArray m) (T : Finset ℕ)
    (w : ℕ → ℝ) (μ β α : ℝ) : Prop :=
  let W := ∑ n ∈ T, w n
  0 < W ∧ μ ≤ 11 * m * α ∧
  (∀ g i, α * W ≤ ∑ n ∈ T, w n * (hit F n g i : ℝ)) ∧
  (∀ g i j, i ≠ j →
      (∑ n ∈ T, w n * (hit F n g i : ℝ) * (hit F n g j : ℝ)) ≤ β * α^2 * W)

/-- Summing the off-diagonal estimate loses at most the factor m²
in each group. We do not need to exploit the extra saving (m-1)/m. -/
theorem controlled_of_localized {F : ElevenArray m}
    {T : Finset ℕ} {w : ℕ → ℝ} {μ β α : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β)
    (h : LocalizedMoments F T w μ β α) :
    ControlledMoments μ β T w (F.counts) := by
  let W := ∑ n ∈ T, w n
  let J := ∑ n ∈ T, w n * ((∑ g, F.counts n g : ℕ) : ℝ)
  let L := ∑ n ∈ T, w n *
    ((∑ g, F.counts n g * (F.counts n g - 1) : ℕ) : ℝ)
  obtain ⟨hw,hmean,hfirst,hpair⟩ := h
  change 0 < W at hw
  have first : 11 * (m : ℝ) * α * W ≤ J := by
    calc
      _ = ∑ _g : Fin 11, ∑ _i : Fin m, α * W := by simp; ring
      _ ≤ ∑ g, ∑ i, ∑ n ∈ T, w n * (hit F n g i : ℝ) :=
        sum_le_sum (fun g _ => sum_le_sum (fun i _ => hfirst g i))
      _ = J := by
        unfold J
        simp_rw [hits_eq, Nat.cast_sum, Finset.mul_sum]
        rw [Finset.sum_comm (s := T)]
        exact sum_congr rfl (fun _ _ => Finset.sum_comm)
  have pairs : L ≤ 11 * (m : ℝ)^2 * (β * α^2 * W) := by
    calc
      L = ∑ g, ∑ i, ∑ j, ∑ n ∈ T,
          w n * ((if i = j then 0 else hit F n g i * hit F n g j : ℕ) : ℝ) := by
        unfold L
        simp_rw [pair_hits_eq, Nat.cast_sum, Finset.mul_sum]
        rw [Finset.sum_comm (s := T)]
        refine sum_congr rfl ?_
        intro g _
        rw [Finset.sum_comm (s := T)]
        exact sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ ∑ _g : Fin 11, ∑ _i : Fin m, ∑ _j : Fin m, β * α^2 * W := by
        refine sum_le_sum fun g _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · simp only [hij, if_true, Nat.cast_zero, mul_zero, sum_const_zero]
          positivity
        · simpa only [if_neg hij, Nat.cast_mul, ← mul_assoc] using hpair g i j hij
      _ = _ := by simp; ring
  change 0 < W ∧ μ * W ≤ J ∧ (11 : ℕ) * W * L ≤ β * J ^ 2
  have low := mul_le_mul_of_nonneg_right hmean hw.le
  refine ⟨hw, low.trans first, ?_⟩
  rw [Nat.cast_ofNat]
  calc
    _ ≤ 11 * W * (11 * (m : ℝ)^2 * (β * α^2 * W)) :=
      mul_le_mul_of_nonneg_left pairs (by positivity)
    _ = β * (11 * (m : ℝ) * α * W)^2 := by ring
    _ ≤ β * J ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((mul_pos hμ hw).le.trans low) first _) hβ
/-- The scalar kernel test has strict room after all normalizations. -/
theorem kernel_margins {L : ℝ} (large : 76200000000 ≤ L) :
    let loss := (46/125 : ℝ)^20
    let b := (54549/100000 : ℝ)
    76000 < (1-loss)*L^2/(1000000*(L+11/10)) ∧
    (2/b)/(1-loss)^2 < 366644/100000 ∧
    3/75000 + 3*(366648/100000 : ℝ)/11 < 1 := by
  dsimp
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [lt_div_iff₀ (by linarith)]
  have h := mul_le_mul_of_nonneg_left large (show 0 ≤ L by linarith)
  rw [← sq] at h
  have loss : (46/125 : ℝ)^20 ≤ 1/100000000 := by norm_num
  have h' := mul_le_mul_of_nonneg_right loss (sq_nonneg L)
  linarith only [large, h, h']

/-- The logarithmic width of the product test at m = 2^110000000000.
It is written additively to avoid evaluating the dimension. -/
theorem kernel_log_width :
    (76200000000 : ℝ) ≤ 110000000000 * Real.log 2 + Real.log (11/14) := by
  have lt : Real.log (1/2) ≤ Real.log (11/14) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at lt
  linarith [Real.log_two_gt_d9]

/-- Quantified estimates supplied by the analytic argument. H is the model
weight mass and p the ratio J/I, before normalizing by the actual mass.
The pair bound includes both the sieve constant and the signed errors. -/
def SiteEstimates (F : ElevenArray m) (N : ℕ) (w : ℕ → ℝ) (H p : ℝ) : Prop :=
  let T := elevenWindow N
  let W := ∑ n ∈ T, w n
  0 < H ∧ 0 < p ∧ 76000 ≤ 11 * (m : ℝ) * p ∧
  999999/1000000 * H ≤ W ∧ W ≤ 1000001/1000000 * H ∧
  (∀ g i, 999999/1000000 * p * H ≤ ∑ n ∈ T, w n * (hit F n g i : ℝ)) ∧
  (∀ g i j, i ≠ j →
    (∑ n ∈ T, w n * (hit F n g i : ℝ) * (hit F n g j : ℝ)) ≤
      1000001/1000000 * (366644/100000) * p^2 * H)

theorem localized_of_site_estimates {F : ElevenArray m} {N : ℕ}
    {w : ℕ → ℝ} {H p : ℝ} (h : SiteEstimates F N w H p) :
    LocalizedMoments F (elevenWindow N) w 75000 (366648/100000)
        (999997/1000000 * p) := by
  obtain ⟨hH,hp,large,lo,hi,single,pair⟩ := h
  refine ⟨lt_of_lt_of_le (by positivity) lo, ?_, ?_, ?_⟩
  · linarith only [large]
  · intro g i
    refine le_trans ?_ (single g i)
    have hx := mul_le_mul_of_nonneg_left hi hp.le
    linarith only [hx, mul_pos hp hH]
  · intro g i j ne
    refine (pair g i j ne).trans ?_
    have hx := mul_le_mul_of_nonneg_left lo (sq_nonneg p)
    linarith only [hx, mul_pos (pow_pos hp 2) hH]

/-- This implication excludes a window for any weight satisfying the site bounds. -/
theorem window_of_sites {F : ElevenArray m} {N M : ℕ}
    {w : ℕ → ℝ} {H p : ℝ} (hw : ∀ n ∈ elevenWindow N, 0 ≤ w n)
    (h : SiteEstimates F N w H p) (ht : BThreshold (3*F.U) < N)
    (hlo : 101*(F.U*N) ≤ 100*M) (hhi : 1000*M ≤ 1014*(F.U*N)) :
    ¬ ExceptionalMax M := by
  have hc := controlled_of_localized (by norm_num) (by norm_num) (localized_of_site_estimates h)
  exact F.not_exceptionalMax_of_moments ht hw
    (moment_surplus_of_controlled (by decide) (by norm_num) (by norm_num) hc) hlo hhi

def SieveSupply (F : ElevenArray m) (N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∃ (w : ℕ → ℝ) (H p : ℝ),
    (∀ n ∈ elevenWindow N, 0 ≤ w n) ∧ SiteEstimates F N w H p


/-- The bound is conditional on an explicit starting point for the moments. -/
theorem exclude_large (F : ElevenArray m)
    {N₀ : ℕ} (supply : SieveSupply F N₀)
    {M : ℕ} (large : M11 F N₀ ≤ M) : ¬ ExceptionalMax M := by
  let N := 100 * M / (101 * F.U)
  have up := F.scale_pos
  have pos : 0 < 101 * F.U := by omega
  have low : max N₀ (max (BThreshold (3 * F.U) + 1) 253) ≤ N := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    unfold M11 at large
    omega
  obtain ⟨w, H, p, hw, hc⟩ := supply N (by omega)
  apply window_of_sites hw hc (by omega)
  · rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  · have rem : 100 * M < (N + 1) * (101 * F.U) :=
      (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self N)
    have size : 253 * F.U ≤ F.U * N := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left F.U (by omega)
    rw [Nat.mul_comm (N+1), Nat.mul_assoc 101, Nat.mul_add F.U, Nat.mul_one] at rem
    omega

/-- The same cutoff bounds both the maximum denominator and the number of
denominators in an exceptional representation. -/
theorem finite_of_sieve_supply (F : ElevenArray m)
    {N₀ : ℕ} (supply : SieveSupply F N₀) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have bound {M : ℕ} (hex : ExceptionalMax M) : M < M11 F N₀ :=
    lt_of_not_ge (fun h => exclude_large F supply h hex)
  constructor
  · exact (Set.finite_Iio (M11 F N₀)).subset (fun _ h => bound h)
  · apply (Set.finite_Iio (M11 F N₀)).subset
    rintro _ ⟨A,hA,rfl⟩
    have incl : A ⊆ Finset.Icc 1 (A.max' hA.nonempty) := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hA.two_le a ha), A.le_max' a ha⟩
    have hcard : A.card ≤ A.max' hA.nonempty := by simpa using Finset.card_le_card incl
    exact lt_of_le_of_lt hcard (bound ⟨A,hA,rfl⟩)

/-- The finite Boolean test from Scheme 7 works at the new moment targets. -/
theorem decide_below_cutoff (F : ElevenArray m) {N₀ : ℕ} (h : SieveSupply F N₀) :
    noExceptionalBelow (M11 F N₀) = true ↔ ∀ M, ¬ ExceptionalMax M := by
  rw [noExceptionalBelow_iff]
  constructor
  · intro clean M
    exact (lt_or_ge M (M11 F N₀)).elim (clean M) (exclude_large F h)
  · exact fun clean M _ => clean M

theorem finite_of_uniform_sites (h :
    ∃ m : ℕ, 0 < m ∧ ∀ F : ElevenArray m, ∃ N₀ : ℕ, SieveSupply F N₀) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨m, _, est⟩ := h
  obtain ⟨F, _⟩ := exists_eleven_array m
  obtain ⟨N₀, supply⟩ := est F
  exact finite_of_sieve_supply F supply

end Erdos287.Scheme8
