import Erdos287.Scheme3EnvelopeAndPrimePowers
import Erdos287.GroupedGraph

/-!
# Grouped constellations for Erdős 287

The analytic input below is a strict weighted moment inequality on each
sufficiently large short interval. No distribution conjecture is used in the
finite reduction. The same constants work for (G,d) = (11,3) and (26,7).
-/

namespace Erdos287.Scheme5

/-- A relative error of one part in 10000 in the inter-group spacings.
Only pairs at valid cyclic distances enter the argument. The common multiple
of the sites is normalized to `U * (d * Δ)`. -/
structure GroupedConstellation (G d m : ℕ) where
  site : Fin G → Fin m → ℕ
  Δ : ℕ
  U : ℕ
  D : ℕ
  step_pos : 0 < Δ
  scale_pos : 0 < U
  bound_pos : 0 < D
  site_bound : ∀ g i, 0 < site g i ∧ site g i ≤ D
  site_dvd : ∀ g i, site g i ∣ U * (d * Δ)
  spacing : ∀ g h : Fin G, g.val < h.val → ValidDiff G d g h →
    ∀ i j : Fin m,
      let q := site h j - site g i
      q ∣ site g i ∧
      9999 * ((h.val - g.val) * Δ) ≤ 10000 * q ∧
      10000 * q ≤ 10001 * ((h.val - g.val) * Δ)

/-- A margin strictly below 7/19 is needed for 26 groups. -/
theorem min_bound_36790 {A : Finset ℕ} (hA : IsExceptionalSet A) :
    100000 * (A.min' hA.nonempty - 1) < 36790 * A.max' hA.nonempty := by
  have ha := hA.two_le _ (A.min'_mem hA.nonempty)
  have lo : (1 : ℝ) ≤ A.min' hA.nonempty := by
    exact_mod_cast (show 1 ≤ A.min' hA.nonempty by omega)
  have mult := mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le (sub_nonneg.mpr lo)
  have strict := (Scheme3.min_transcendental_sandwich hA).2
  have key : (100000 : ℝ) * ((A.min' hA.nonempty : ℝ) - 1) <
      36790 * (A.max' hA.nonempty : ℝ) := by
    linarith only [mult, strict, lo]
  exact_mod_cast (show (100000 : ℝ) * ((A.min' hA.nonempty - 1 : ℕ) : ℝ) <
      36790 * (A.max' hA.nonempty : ℝ) by
    rw [Nat.cast_sub (by omega : 1 ≤ A.min' hA.nonempty), Nat.cast_one]
    exact key)

private theorem slope_bounds {q s U z y : ℕ} (hz : 0 < z) (hy : z ≤ y)
    (hy' : 7 * y ≤ 19 * z) (hlo : 9999 * y ≤ 10000 * q)
    (hhi : 10000 * q ≤ 10001 * y) (hs : q * s = U * z) :
    3683 * U ≤ 10000 * s ∧ 9999 * s ≤ 10000 * U := by
  have lo := Nat.mul_le_mul_right s hlo
  have hi := Nat.mul_le_mul_right s hhi
  rw [Nat.mul_assoc, Nat.mul_assoc 10000, hs] at lo
  rw [Nat.mul_assoc, hs, Nat.mul_assoc 10001] at hi
  have hy₁ := Nat.mul_le_mul_right s hy
  have hy₂ := Nat.mul_le_mul_right s hy'
  rw [Nat.mul_assoc, Nat.mul_assoc 19] at hy₂
  rw [Nat.mul_comm U z] at lo hi
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hz
    rw [Nat.mul_left_comm, Nat.mul_left_comm z 10000]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hz
    rw [Nat.mul_left_comm, Nat.mul_left_comm z 10000]
    omega

variable {G d m : ℕ}

def GroupedConstellation.slope (F : GroupedConstellation G d m) (g : Fin G) (i : Fin m) :=
  F.U * (d * F.Δ) / F.site g i

/-- Count the prime forms in one group at the index n. -/
def primeCounts (F : GroupedConstellation G d m) (n : ℕ) (g : Fin G) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => Nat.Prime (F.slope g i * n + 1))).card

private theorem pair_data (F : GroupedConstellation G d m) (hd : 0 < d)
    (hspan : 7 * (G - d) ≤ 19 * d) {g h : Fin G} (gh : g.val < h.val)
    (valid : ValidDiff G d g h) (i j : Fin m) :
    ∃ k s : ℕ, k ≤ F.D ∧ k * F.slope g i = s ∧ (k+1) * F.slope h j = s ∧
      3683 * F.U ≤ 10000 * s ∧ 9999 * s ≤ 10000 * F.U := by
  let q := F.site h j - F.site g i
  obtain ⟨hdiv,hlo,hhi⟩ := F.spacing g h gh valid i j
  have hΔ := F.step_pos
  have qp : 0 < q := by
    have := Nat.mul_pos (Nat.sub_pos_of_lt gh) hΔ
    dsimp [q]
    omega
  obtain ⟨k,hk⟩ := hdiv
  change F.site g i = q * k at hk
  have hk' : F.site h j = q * (k+1) := by
    rw [Nat.mul_succ, ← hk]
    dsimp [q] at qp ⊢
    omega
  have size : k ≤ F.D := by
    have hh := Nat.mul_le_mul_right k qp
    have := (F.site_bound g i).2
    omega
  let s := k * F.slope g i
  have hs : q * s = F.U * (d * F.Δ) := by
    dsimp only [s]
    rw [← Nat.mul_assoc, ← hk]
    exact Nat.mul_div_cancel' (F.site_dvd g i)
  have hs' : (k+1) * F.slope h j = s := by
    apply Nat.eq_of_mul_eq_mul_left qp
    rw [hs, ← Nat.mul_assoc, ← hk']
    exact Nat.mul_div_cancel' (F.site_dvd h j)
  refine ⟨k,s,size,rfl,hs',?_⟩
  unfold ValidDiff at valid
  rw [Nat.dist_eq_sub_of_le gh.le] at valid
  have ratio : 7 * (h.val - g.val) ≤ 19 * d := by omega
  have scale := Nat.mul_le_mul_right F.Δ ratio
  rw [Nat.mul_assoc, Nat.mul_assoc 19] at scale
  exact slope_bounds (Nat.mul_pos hd hΔ) (Nat.mul_le_mul_right F.Δ valid.1) scale hlo hhi hs

private theorem exclude_prime {A : Finset ℕ} (hA : IsExceptionalSet A)
    {U N n a : ℕ} (hU : 0 < U) (ht : BThreshold (2*U) < N)
    (hn : N ≤ n) (ha : 0 < a)
    (hM : 10000 * A.max' hA.nonempty ≤ 10008 * (U * N))
    (hp : Nat.Prime (a*n+1)) :
    ∀ x ∈ A, ¬ (a*n+1 ∣ x) := by
  have hn' : N ≤ a*n := hn.trans (by simpa using Nat.mul_le_mul_right n ha)
  apply prime_multiple_excluded hA hp (C := 2*U) (by omega) _ (by omega)
  have ub := Nat.mul_le_mul_left U hn'
  rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_add U]
  omega

private theorem prime_pair_window {U D N n k s M : ℕ}
    (hU : 0 < U) (hD : 0 < D) (hk : k ≤ D) (hN : 10000 * D ≤ N)
    (hs : 3683 * U ≤ 10000 * s) (hs' : 9999 * s ≤ 10000 * U)
    (hn : N ≤ n) (hshort : 10000 * n ≤ 10001 * N)
    (hlo : 10004 * (U*N) ≤ 10000 * M) (hhi : 10000 * M ≤ 10008 * (U*N)) :
    36790 * M ≤ 100000 * (s*n+k) ∧ s*n+k < M := by
  have size : N ≤ U*N := by simpa using Nat.mul_le_mul_right N hU
  have sN := Nat.mul_le_mul_right N hs
  have sN' := Nat.mul_le_mul_right N hs'
  rw [Nat.mul_assoc, Nat.mul_assoc 10000] at sN sN'
  have sn := Nat.mul_le_mul_left s hn
  have sn' := Nat.mul_le_mul_left s hshort
  rw [Nat.mul_left_comm, Nat.mul_left_comm s 10001] at sn'
  omega

/-- Any successful pair of sites on an edge rules out the whole common window. -/
theorem not_exceptionalMax_of_grouped_pair (F : GroupedConstellation G d m)
    (hd : 0 < d) (hspan : 7 * (G - d) ≤ 19 * d)
    {N n M : ℕ} (hN : 10000 * F.D ≤ N) (ht : BThreshold (2*F.U) < N)
    (hn : N ≤ n) (hshort : 10000 * n ≤ 10001 * N)
    {g h : Fin G} (gh : g.val < h.val) (valid : ValidDiff G d g h)
    {i j : Fin m} (hp : Nat.Prime (F.slope g i * n + 1))
    (hq : Nat.Prime (F.slope h j * n + 1))
    (hlo : 10004 * (F.U*N) ≤ 10000 * M) (hhi : 10000 * M ≤ 10008 * (F.U*N)) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,hA,rfl⟩
  obtain ⟨k,s,hk,hka,hkb,hs,hs'⟩ := pair_data F hd hspan gh valid i j
  obtain ⟨low,high⟩ :=
    prime_pair_window F.scale_pos F.bound_pos hk hN hs hs' hn hshort hlo hhi
  have slope_pos (u : Fin G) (v : Fin m) : 0 < F.slope u v :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos F.scale_pos (Nat.mul_pos hd F.step_pos))
      (F.site_dvd u v)) (F.site_bound u v).1
  have small := min_bound_36790 hA
  rcases hA.gap_le_two (s*n+k) (by omega) high with left | right
  · apply exclude_prime hA F.scale_pos ht hn (slope_pos g i) hhi hp _ left
    use k
    rw [← hka]
    ring
  · apply exclude_prime hA F.scale_pos ht hn (slope_pos h j) hhi hq _ right
    use k + 1
    rw [← hkb]
    ring

def sampleWindow (N : ℕ) : Finset ℕ := Finset.Icc N (10001 * N / 10000)

/-- Strict weighted second moment criterion localized at each large N.
Only the finite group counts appear here; analytic estimates are separate. -/
def GroupedMomentSupply (F : GroupedConstellation G d m) (N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ sampleWindow N, 0 ≤ w n) ∧
    MomentSurplus d (sampleWindow N) w (primeCounts F)

/-- Interval exclusion from the local moment criterion. -/
theorem not_exceptionalMax_of_grouped_moments (F : GroupedConstellation G d m)
    (hd : 0 < d) (hG : 2 * d ≤ G) (hspan : 7 * (G - d) ≤ 19 * d)
    {N M : ℕ} (hN : 10000 * F.D ≤ N) (ht : BThreshold (2 * F.U) < N)
    {w : ℕ → ℝ} (hw : ∀ n ∈ sampleWindow N, 0 ≤ w n)
    (hm : MomentSurplus d (sampleWindow N) w (primeCounts F))
    (hlo : 10004 * (F.U*N) ≤ 10000 * M) (hhi : 10000 * M ≤ 10008 * (F.U*N)) :
    ¬ ExceptionalMax M := by
  obtain ⟨n,hn,g,h,gh,valid,hp,hq⟩ := pair_of_moment_surplus hd hG hw hm
  obtain ⟨hloN,hhiN⟩ := Finset.mem_Icc.mp hn
  have hshort : 10000 * n ≤ 10001 * N := by omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hq
  exact not_exceptionalMax_of_grouped_pair F hd hspan hN ht hloN hshort gh valid
    (i := i) (j := j) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hlo hhi

/-- Beyond this explicit threshold all integer M are covered by the windows. -/
def groupedCutoff (F : GroupedConstellation G d m) (N₀ : ℕ) : ℕ :=
  (10004 * F.U) * (N₀ + 10000 * F.D + BThreshold (2 * F.U) + 1)

theorem not_exceptionalMax_ge_of_grouped_supply (F : GroupedConstellation G d m)
    (hd : 0 < d) (hG : 2 * d ≤ G) (hspan : 7 * (G - d) ≤ 19 * d)
    {N₀ : ℕ} (supply : GroupedMomentSupply F N₀)
    {M : ℕ} (large : groupedCutoff F N₀ ≤ M) :
    ¬ ExceptionalMax M := by
  let N := 10000 * M / (10004 * F.U)
  have up := F.scale_pos
  have H : N₀ + 10000 * F.D + BThreshold (2 * F.U) + 1 ≤ N := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 10004 * F.U)).mpr
    rw [Nat.mul_comm]
    exact large.trans (by omega)
  obtain ⟨w,hw,hm⟩ := supply N (by omega)
  refine not_exceptionalMax_of_grouped_moments F hd hG hspan
    (N := N) (by omega) (by omega) hw hm ?_ ?_
  · rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  · have rem : 10000 * M < (N + 1) * (10004 * F.U) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 10004 * F.U)).mp (Nat.lt_succ_self N)
    have hD := F.bound_pos
    have big : 10000 * F.U ≤ F.U * N := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left F.U (by omega)
    rw [Nat.mul_comm (N+1), Nat.mul_assoc 10004, Nat.mul_add F.U, Nat.mul_one] at rem
    omega

theorem finite_of_grouped_supply (F : GroupedConstellation G d m)
    (hd : 0 < d) (hG : 2 * d ≤ G) (hspan : 7 * (G - d) ≤ 19 * d)
    {N₀ : ℕ} (supply : GroupedMomentSupply F N₀) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have bound {M : ℕ} (hex : ExceptionalMax M) : M < groupedCutoff F N₀ :=
    lt_of_not_ge (fun h => not_exceptionalMax_ge_of_grouped_supply F hd hG hspan supply h hex)
  constructor
  · exact (Set.finite_Iio (groupedCutoff F N₀)).subset (fun _ h => bound h)
  · apply (Set.finite_Iio (groupedCutoff F N₀)).subset
    rintro _ ⟨A,hA,rfl⟩
    have incl : A ⊆ Finset.Icc 1 (A.max' hA.nonempty) := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hA.two_le a ha), A.le_max' a ha⟩
    have hcard : A.card ≤ A.max' hA.nonempty := by simpa using Finset.card_le_card incl
    exact lt_of_le_of_lt hcard (bound ⟨A,hA,rfl⟩)

theorem finite_of_grouped_moments_11 (F : GroupedConstellation 11 3 m)
    {N₀ : ℕ} (supply : GroupedMomentSupply F N₀) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite_of_grouped_supply F (by decide) (by decide) (by decide) supply

theorem finite_of_grouped_moments_26 (F : GroupedConstellation 26 7 m)
    {N₀ : ℕ} (supply : GroupedMomentSupply F N₀) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite_of_grouped_supply F (by decide) (by decide) (by decide) supply

end Erdos287.Scheme5
