import Erdos287.GroupedMoments

/-!
# A conditional finiteness reduction at 145 groups

The dispersive estimate is used **only through a hypothesis** on weighted
prime counts. No theorem on distribution of primes is postulated as an axiom.
The construction, interval arithmetic, and finite moment argument are unconditional.
-/

namespace Erdos287.Scheme6

open Finset Scheme5

/-- All inter-group errors are strictly below Δ/100000 in absolute value. -/
def TightSpacing {G d m : ℕ} (F : GroupedConstellation G d m) : Prop :=
  ∀ g h : Fin G, g.val < h.val → ∀ i j : Fin m,
    let q := F.site h j - F.site g i
    let y := (h.val - g.val) * F.Δ
    100000 * y < 100000 * q + F.Δ ∧ 100000 * q < 100000 * y + F.Δ

/-- Lexicographic ordering and divisibility even for unused pairs. -/
def OrderedSites {G d m : ℕ} (F : GroupedConstellation G d m) : Prop :=
  (∀ g, StrictMono (F.site g)) ∧
  (∀ g h : Fin G, g.val < h.val → ∀ i j, F.site g i < F.site h j) ∧
  (∀ g h i j, F.site g i < F.site h j → (F.site h j - F.site g i) ∣ F.site g i)

private def ix {G m : ℕ} (g : Fin G) (i : Fin m) := 100001 * (m * g.val) + i.val

private theorem ix_le {G m : ℕ} (g : Fin G) (i : Fin m) :
    ix g i ≤ 100001 * (m * G) := by
  have h := Nat.mul_le_mul_left m (show g.val + 1 ≤ G from g.isLt)
  rw [Nat.mul_succ] at h
  unfold ix
  omega

private theorem ix_lt {G m : ℕ} {g h : Fin G} (gh : g.val < h.val) (i j : Fin m) :
    ix g i < ix h j := by
  have h := Nat.mul_le_mul_left m (show g.val + 1 ≤ h.val from gh)
  rw [Nat.mul_succ] at h
  unfold ix
  omega

private theorem ix_spacing {G m : ℕ} {g h : Fin G} (gh : g.val < h.val) (i j : Fin m)
    {T q : ℕ} (h₁ : T * (ix h j - ix g i) ≤ q) (h₂ : q < T * (ix h j - ix g i + 1)) :
    let y := (h.val - g.val) * (100001 * (T * m))
    100000 * y < 100000 * q + 100001 * (T * m) ∧
    100000 * q < 100000 * y + 100001 * (T * m) := by
  dsimp only
  have iT := Nat.mul_le_mul_left T (show i.val + 1 ≤ m from i.isLt)
  have jT := Nat.mul_le_mul_left T (show j.val + 1 ≤ m from j.isLt)
  rw [Nat.mul_succ] at iT jT h₂
  have ij := ix_lt gh i j
  have e : ix h j - ix g i + i.val = 100001 * (m * (h.val - g.val)) + j.val := by
    have hmul := Nat.mul_le_mul_left m gh.le
    rw [Nat.mul_sub]
    unfold ix at *
    omega
  have scaled := congrArg (T * ·) e
  rw [Nat.mul_add, Nat.mul_add T, Nat.mul_left_comm T 100001] at scaled
  rw [show (h.val - g.val) * (100001 * (T * m)) =
    100001 * (T * (m * (h.val - g.val))) by ring]
  omega

/-- All sites are distinct in lexicographic order. Every positive difference
divides the lower endpoint, including the unused pairs. -/
theorem exists_tight_constellation (G d m : ℕ) (hm : 0 < m) :
    ∃ F : GroupedConstellation G d m, TightSpacing F ∧ OrderedSites F := by
  let B := 100001 * (m*G)
  obtain ⟨x,T,hT,mono,pos,pairs⟩ := exists_divisible_progression B
  have bounds (g : Fin G) (i : Fin m) :
      0 < x (ix g i) ∧ x (ix g i) ≤ x B :=
    ⟨pos.trans_le (mono.monotone (Nat.zero_le _)), mono.monotone (ix_le g i)⟩
  let F : GroupedConstellation G d m := {
    site := fun g i => x (ix g i)
    Δ := 100001 * (T*m)
    U := Nat.factorial (x B)
    D := x B
    step_pos := Nat.mul_pos (by decide) (Nat.mul_pos hT hm)
    scale_pos := Nat.factorial_pos _
    bound_pos := pos.trans_le (mono.monotone (Nat.zero_le _))
    site_bound := bounds
    site_dvd := fun g i => dvd_mul_of_dvd_left
      (Nat.dvd_factorial (bounds g i).1 (bounds g i).2) _
    spacing := by
      intro g h gh _ i j
      obtain ⟨div,lo,hi⟩ := pairs _ _ (ix_lt gh i j) (ix_le h j)
      have H := ix_spacing gh i j lo hi
      dsimp only at H
      have base : 100001 * (T*m) ≤ (h.val - g.val) * (100001 * (T*m)) := by
        simpa using Nat.mul_le_mul_right (100001 * (T*m)) (show 1 ≤ h.val - g.val by omega)
      exact ⟨div, by omega, by omega⟩
  }
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro g h gh i j
    obtain ⟨_,lo,hi⟩ := pairs _ _ (ix_lt gh i j) (ix_le h j)
    exact ix_spacing gh i j lo hi
  · intro g i j ij
    exact mono (show ix g i < ix g j from Nat.add_lt_add_left ij _)
  · intro g h gh i j
    exact mono (ix_lt gh i j)
  · intro g h i j lt
    have ij : ix g i < ix h j := mono.lt_iff_lt.mp lt
    exact (pairs _ _ ij (ix_le h j)).1


theorem exp_window :
    (106 : ℝ)/39 < Real.exp 1 ∧
    1 / Real.exp 1 < (367880 : ℝ)/1000000 ∧
    (367880 : ℝ)/1000000 < 39/(106 + 1/100000) ∧
    (100008 : ℝ)/100000 * (367880/1000000) < 39/(106 + 1/100000) ∧
    39 * (1 + (1 : ℝ)/100000)/(39 - 1/100000) < 100004/100000 := by
  refine ⟨by linarith only [Real.exp_one_gt_d9], ?_, by norm_num, by norm_num, by norm_num⟩
  rw [div_lt_iff₀ (Real.exp_pos _)]
  linarith only [Real.exp_one_gt_d9]

theorem min_bound_367880 {A : Finset ℕ} (hA : IsExceptionalSet A) :
    1000000 * (A.min' hA.nonempty - 1) < 367880 * A.max' hA.nonempty := by
  have ha := hA.two_le _ (A.min'_mem hA.nonempty)
  have lo : (1 : ℝ) ≤ A.min' hA.nonempty := by
    exact_mod_cast (show 1 ≤ A.min' hA.nonempty by omega)
  have mult := mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le (sub_nonneg.mpr lo)
  have strict := (Scheme3.min_transcendental_sandwich hA).2
  have key : (1000000 : ℝ) * ((A.min' hA.nonempty : ℝ) - 1) <
      367880 * (A.max' hA.nonempty : ℝ) := by
    linarith only [mult, strict, lo]
  exact_mod_cast (show (1000000 : ℝ) * ((A.min' hA.nonempty - 1 : ℕ) : ℝ) <
      367880 * (A.max' hA.nonempty : ℝ) by
    rw [Nat.cast_sub (by omega : 1 ≤ A.min' hA.nonempty), Nat.cast_one]
    exact key)

variable {m : ℕ}

private theorem slope_bounds {q s U Δ y : ℕ} (hΔ : 0 < Δ)
    (hy : 39 * Δ ≤ y) (hy' : y ≤ 106 * Δ)
    (hlo : 100000 * y < 100000 * q + Δ)
    (hhi : 100000 * q < 100000 * y + Δ)
    (hs : q * s = U * (39 * Δ)) :
    36792 * U ≤ 100000 * s ∧ 100000 * s ≤ 100001 * U := by
  have lo := Nat.mul_le_mul_right s (show 3899999 * Δ ≤ 100000 * q by omega)
  have hi := Nat.mul_le_mul_right s (show 100000 * q ≤ 10600001 * Δ by omega)
  rw [Nat.mul_assoc, Nat.mul_assoc 100000, hs, Nat.mul_left_comm U, Nat.mul_comm U Δ] at lo
  rw [Nat.mul_assoc, hs, Nat.mul_left_comm U, Nat.mul_comm U Δ, Nat.mul_assoc 10600001] at hi
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hΔ
    rw [Nat.mul_left_comm, Nat.mul_left_comm Δ 100000]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hΔ
    rw [Nat.mul_left_comm, Nat.mul_left_comm Δ 100001]
    omega

private theorem pair_data (F : GroupedConstellation 145 39 m)
    (tight : TightSpacing F) {g h : Fin 145} (gh : g.val < h.val)
    (valid : ValidDiff 145 39 g h) (i j : Fin m) :
    ∃ k s : ℕ, k ≤ F.D ∧ k * F.slope g i = s ∧ (k+1) * F.slope h j = s ∧
      36792 * F.U ≤ 100000 * s ∧ 100000 * s ≤ 100001 * F.U := by
  let q := F.site h j - F.site g i
  obtain ⟨hdiv,hlo,_⟩ := F.spacing g h gh valid i j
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
  have hs : q * s = F.U * (39 * F.Δ) := by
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
  obtain ⟨low,high⟩ := tight g h gh i j
  exact slope_bounds hΔ (Nat.mul_le_mul_right F.Δ valid.1)
    (Nat.mul_le_mul_right F.Δ valid.2) low high hs


private theorem exclude_prime {A : Finset ℕ} (hA : IsExceptionalSet A)
    {U N n a : ℕ} (hU : 0 < U) (ht : BThreshold (2*U) < N)
    (hn : N ≤ n) (ha : 0 < a)
    (hM : 100000 * A.max' hA.nonempty ≤ 100008 * (U * N))
    (hp : Nat.Prime (a*n+1)) :
    ∀ x ∈ A, ¬ (a*n+1 ∣ x) := by
  have hn' : N ≤ a*n := hn.trans (by simpa using Nat.mul_le_mul_right n ha)
  apply prime_multiple_excluded hA hp (C := 2*U) (by omega) _ (by omega)
  have ub := Nat.mul_le_mul_left U hn'
  rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_add U]
  omega

private theorem prime_pair_window {U D N n k s M : ℕ}
    (hU : 0 < U) (hD : 0 < D) (hk : k ≤ D) (hN : 100000 * D ≤ N)
    (hs : 36792 * U ≤ 100000 * s) (hs' : 100000 * s ≤ 100001 * U)
    (hn : N ≤ n) (hshort : 100000 * n ≤ 100001 * N)
    (hlo : 100004 * (U*N) ≤ 100000 * M) (hhi : 100000 * M ≤ 100008 * (U*N)) :
    367880 * M ≤ 1000000 * (s*n+k) ∧ s*n+k < M := by
  have size : N ≤ U*N := by simpa using Nat.mul_le_mul_right N hU
  have sN := Nat.mul_le_mul_right N hs
  have sN' := Nat.mul_le_mul_right N hs'
  rw [Nat.mul_assoc, Nat.mul_assoc 100000] at sN
  rw [Nat.mul_assoc, Nat.mul_assoc 100001] at sN'
  have sn := Nat.mul_le_mul_left s hn
  have sn' := Nat.mul_le_mul_left s hshort
  rw [Nat.mul_left_comm, Nat.mul_left_comm s 100001] at sn'
  omega

/-- Every joined pair of prime forms excludes the common rational window. -/
theorem not_exceptionalMax_of_pair (F : GroupedConstellation 145 39 m)
    (tight : TightSpacing F)
    {N n M : ℕ} (hN : 100000 * F.D ≤ N) (ht : BThreshold (2*F.U) < N)
    (hn : N ≤ n) (hshort : 100000 * n ≤ 100001 * N)
    {g h : Fin 145} (gh : g.val < h.val) (valid : ValidDiff 145 39 g h)
    {i j : Fin m} (hp : Nat.Prime (F.slope g i * n + 1))
    (hq : Nat.Prime (F.slope h j * n + 1))
    (hlo : 100004 * (F.U*N) ≤ 100000 * M) (hhi : 100000 * M ≤ 100008 * (F.U*N)) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,hA,rfl⟩
  obtain ⟨k,s,hk,hka,hkb,hs,hs'⟩ := pair_data F tight gh valid i j
  obtain ⟨low,high⟩ :=
    prime_pair_window F.scale_pos F.bound_pos hk hN hs hs' hn hshort hlo hhi
  have slope_pos (u : Fin 145) (v : Fin m) : 0 < F.slope u v :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos F.scale_pos (Nat.mul_pos (by decide) F.step_pos))
      (F.site_dvd u v)) (F.site_bound u v).1
  have small := min_bound_367880 hA
  rcases hA.gap_le_two (s*n+k) (by omega) high with left | right
  · apply exclude_prime hA F.scale_pos ht hn (slope_pos g i) hhi hp _ left
    use k
    rw [← hka]
    ring
  · apply exclude_prime hA F.scale_pos ht hn (slope_pos h j) hhi hq _ right
    use k + 1
    rw [← hkb]
    ring

/-- Exactly the integers in (N, 1.00001 N]. -/
def window (N : ℕ) : Finset ℕ := Finset.Ioc N (100001 * N / 100000)

theorem not_exceptionalMax_of_moments (F : GroupedConstellation 145 39 m)
    (tight : TightSpacing F)
    {N M : ℕ} (hN : 100000 * F.D ≤ N) (ht : BThreshold (2 * F.U) < N)
    {w : ℕ → ℝ} (hw : ∀ n ∈ window N, 0 ≤ w n)
    (hm : MomentSurplus 39 (window N) w (primeCounts F))
    (hlo : 100004 * (F.U*N) ≤ 100000 * M) (hhi : 100000 * M ≤ 100008 * (F.U*N)) :
    ¬ ExceptionalMax M := by
  obtain ⟨n,hn,g,h,gh,valid,hp,hq⟩ :=
    pair_of_moment_surplus (by decide) (by decide) hw hm
  obtain ⟨hloN,hhiN⟩ := Finset.mem_Ioc.mp hn
  have hshort : 100000 * n ≤ 100001 * N := by omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hq
  exact not_exceptionalMax_of_pair F tight hN ht hloN.le hshort gh valid
    (i := i) (j := j) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hlo hhi

def cutoff (F : GroupedConstellation 145 39 m) (N₀ : ℕ) : ℕ :=
  (100004 * F.U) * (N₀ + 100000 * F.D + BThreshold (2 * F.U) + 1) / 100000 + 1

/-- All sufficiently large maxima are covered, with a numerical bound
depending only on the array and the starting point of the moment estimates. -/
theorem not_exceptionalMax_ge_of_moments (F : GroupedConstellation 145 39 m)
    (tight : TightSpacing F) {N₀ : ℕ}
    (supply : ∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ window N, 0 ≤ w n) ∧
      MomentSurplus 39 (window N) w (primeCounts F))
    {M : ℕ} (large : cutoff F N₀ ≤ M) :
    ¬ ExceptionalMax M := by
  let N := 100000 * M / (100004 * F.U)
  have up := F.scale_pos
  have H : N₀ + 100000 * F.D + BThreshold (2 * F.U) + 1 ≤ N := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 100004 * F.U)).mpr
    rw [Nat.mul_comm]
    unfold cutoff at large
    omega
  obtain ⟨w,hw,hm⟩ := supply N (by omega)
  refine not_exceptionalMax_of_moments F tight (N := N) (by omega) (by omega) hw hm ?_ ?_
  · rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  · have rem : 100000 * M < (N + 1) * (100004 * F.U) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 100004 * F.U)).mp (Nat.lt_succ_self N)
    have hD := F.bound_pos
    have big : 100000 * F.U ≤ F.U * N := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left F.U (by omega)
    rw [Nat.mul_comm (N+1), Nat.mul_assoc 100004, Nat.mul_add F.U, Nat.mul_one] at rem
    omega

theorem finite_of_moments (F : GroupedConstellation 145 39 m)
    (tight : TightSpacing F) {N₀ : ℕ}
    (supply : ∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ window N, 0 ≤ w n) ∧
      MomentSurplus 39 (window N) w (primeCounts F)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have bound {M : ℕ} (hex : ExceptionalMax M) : M < cutoff F N₀ :=
    lt_of_not_ge (fun h => not_exceptionalMax_ge_of_moments F tight supply h hex)
  constructor
  · exact (Set.finite_Iio (cutoff F N₀)).subset (fun _ h => bound h)
  · apply (Set.finite_Iio (cutoff F N₀)).subset
    rintro _ ⟨A,hA,rfl⟩
    have incl : A ⊆ Finset.Icc 1 (A.max' hA.nonempty) := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hA.two_le a ha), A.le_max' a ha⟩
    have hcard : A.card ≤ A.max' hA.nonempty := by simpa using Finset.card_le_card incl
    exact lt_of_le_of_lt hcard (bound ⟨A,hA,rfl⟩)


/-! ## From individual prime moments to the quadratic test -/

def hit (F : GroupedConstellation 145 39 m) (n : ℕ) (g : Fin 145) (i : Fin m) : ℕ :=
  if Nat.Prime (F.slope g i * n + 1) then 1 else 0

private theorem hits_eq (F : GroupedConstellation 145 39 m) (n : ℕ) (g : Fin 145) :
    primeCounts F n g = ∑ i, hit F n g i := by
  simp [primeCounts, hit]

private theorem pair_hits_eq (F : GroupedConstellation 145 39 m) (n : ℕ) (g : Fin 145) :
    primeCounts F n g * (primeCounts F n g - 1) =
    ∑ i, ∑ j, if i = j then 0 else hit F n g i * hit F n g j := by
  apply Nat.add_right_cancel (m := primeCounts F n g)
  rw [show primeCounts F n g * (primeCounts F n g - 1) + primeCounts F n g =
      primeCounts F n g * primeCounts F n g by
    cases primeCounts F n g with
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
def LocalizedMoments (F : GroupedConstellation 145 39 m) (T : Finset ℕ)
    (w : ℕ → ℝ) (μ β α : ℝ) : Prop :=
  let W := ∑ n ∈ T, w n
  0 < W ∧ μ ≤ 145 * m * α ∧
  (∀ g i, α * W ≤ ∑ n ∈ T, w n * (hit F n g i : ℝ)) ∧
  (∀ g i j, i ≠ j →
      (∑ n ∈ T, w n * (hit F n g i : ℝ) * (hit F n g j : ℝ)) ≤ β * α^2 * W)

/-- Summing the off-diagonal estimate loses at most the factor m²
in each group. We do not need to exploit the extra saving (m-1)/m. -/
theorem controlled_of_localized {F : GroupedConstellation 145 39 m}
    {T : Finset ℕ} {w : ℕ → ℝ} {μ β α : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β)
    (h : LocalizedMoments F T w μ β α) :
    ControlledMoments μ β T w (primeCounts F) := by
  let W := ∑ n ∈ T, w n
  let J := ∑ n ∈ T, w n * ((∑ g, primeCounts F n g : ℕ) : ℝ)
  let L := ∑ n ∈ T, w n *
    ((∑ g, primeCounts F n g * (primeCounts F n g - 1) : ℕ) : ℝ)
  obtain ⟨hw,hmean,hfirst,hpair⟩ := h
  change 0 < W at hw
  have first : 145 * (m : ℝ) * α * W ≤ J := by
    calc
      _ = ∑ _g : Fin 145, ∑ _i : Fin m, α * W := by simp; ring
      _ ≤ ∑ g, ∑ i, ∑ n ∈ T, w n * (hit F n g i : ℝ) :=
        sum_le_sum (fun g _ => sum_le_sum (fun i _ => hfirst g i))
      _ = J := by
        unfold J
        simp_rw [hits_eq, Nat.cast_sum, Finset.mul_sum]
        rw [Finset.sum_comm (s := T)]
        exact sum_congr rfl (fun _ _ => Finset.sum_comm)
  have pairs : L ≤ 145 * (m : ℝ)^2 * (β * α^2 * W) := by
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
      _ ≤ ∑ _g : Fin 145, ∑ _i : Fin m, ∑ _j : Fin m, β * α^2 * W := by
        refine sum_le_sum fun g _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · simp only [hij, if_true, Nat.cast_zero, mul_zero, sum_const_zero]
          positivity
        · simpa only [if_neg hij, Nat.cast_mul, ← mul_assoc] using hpair g i j hij
      _ = _ := by simp; ring
  change 0 < W ∧ μ * W ≤ J ∧ (145 : ℕ) * W * L ≤ β * J ^ 2
  have low := mul_le_mul_of_nonneg_right hmean hw.le
  refine ⟨hw, low.trans first, ?_⟩
  rw [Nat.cast_ofNat]
  calc
    _ ≤ 145 * W * (145 * (m : ℝ)^2 * (β * α^2 * W)) :=
      mul_le_mul_of_nonneg_left pairs (by positivity)
    _ = β * (145 * (m : ℝ) * α * W)^2 := by ring
    _ ≤ β * J ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((mul_pos hμ hw).le.trans low) first _) hβ


/-! ## The analytic interface and the choice of constants -/

/-- Selberg square supported on auxiliary tuples whose product is ≤ N^δ.
The exponent constraint is cleared to integer powers. No roughness
condition on the auxiliary primes is imposed. -/
def SupportedSquare (F : GroupedConstellation 145 39 m) (N : ℕ)
    (δ : ℚ) (w : ℕ → ℝ) : Prop :=
  0 < δ ∧ ∃ (W : ℕ) (D : Finset (Fin 145 → Fin m → ℕ)) (coeff : (Fin 145 → Fin m → ℕ) → ℝ),
    0 < W ∧
    (∀ u ∈ D, (∀ g i, 0 < u g i) ∧
      (∏ g, ∏ i, u g i) ^ δ.den ≤ N ^ δ.num.natAbs) ∧
    ∀ n ∈ window N, w n =
      if W ∣ n then (∑ u ∈ D, if ∀ g i, u g i ∣ F.slope g i * n + 1 then coeff u else 0)^2
      else 0

theorem SupportedSquare.nonneg {F : GroupedConstellation 145 39 m}
    {N : ℕ} {δ : ℚ} {w : ℕ → ℝ} (sq : SupportedSquare F N δ w) :
    ∀ n ∈ window N, 0 ≤ w n := by
  obtain ⟨_,_,_,_,_,_,heq⟩ := sq
  intro n hn
  rw [heq n hn]
  split
  · exact sq_nonneg _
  · exact le_rfl

/-- One fixed pair of moment targets, with the dimension chosen before N.
The weight, its mass, and the common lower density may depend on N. -/
def MomentInput (δ : ℚ) (μ β : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ F : GroupedConstellation 145 39 m,
    TightSpacing F → OrderedSites F →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (w : ℕ → ℝ) (α : ℝ),
      SupportedSquare F N δ w ∧ LocalizedMoments F (window N) w μ β α

/-- The localized moment consequence of signed varying-root dispersion
together with the first-moment estimate and kernel asymptotics.
This proposition is a hypothesis, not a proof of the signed discrepancy bound.
The auxiliary support exponent is fixed before the dimension is chosen. -/
def SignedVaryingRootDispersion (b δ : ℚ) : Prop :=
  0 < δ ∧ ∀ μ β : ℝ, 0 < μ → 2 / (b : ℝ) < β → MomentInput δ μ β

theorem finite_of_moment_input {δ : ℚ} {μ β : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) (margin : 39 * 145 + 39 * β * μ < 145 * μ)
    (input : MomentInput δ μ β) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨m,hm,est⟩ := input
  obtain ⟨F,tight,ordered⟩ := exists_tight_constellation 145 39 m hm
  obtain ⟨N₀,bounds⟩ := est F tight ordered
  apply finite_of_moments F tight (N₀ := N₀)
  intro N hN
  obtain ⟨w,α,sq,h⟩ := bounds N hN
  refine ⟨w,sq.nonneg,moment_surplus_of_controlled (by decide) hμ ?_
    (controlled_of_localized hμ hβ h)⟩
  simpa using margin

/-- Any b above the strict threshold admits finite targets. -/
theorem exists_moment_targets {b : ℚ} (hb : 78/145 < b) :
    ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 2 / (b : ℝ) < β ∧ 39 * 145 + 39 * β * μ < 145 * μ := by
  have hb' : (78:ℝ)/145 < (b : ℝ) := by
    have h : ((78 / 145 : ℚ) : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hb
    norm_num at h
    exact h
  have pos : 0 < (b : ℝ) := by linarith
  have gap : 2 / (b : ℝ) < 145/39 := (div_lt_iff₀ pos).mpr (by linarith)
  let β := (2 / (b : ℝ) + 145/39) / 2
  have hβ : 2 / (b : ℝ) < β := by unfold β; linarith
  have hβ' : 0 < 145 - 39 * β := by unfold β; linarith
  let μ := 5656 / (145 - 39 * β)
  refine ⟨μ, β, by unfold μ; positivity, by unfold β; positivity, hβ, ?_⟩
  have h : (145 - 39 * β) * μ = 5656 := mul_div_cancel₀ _ hβ'.ne'
  linarith only [h]

theorem finite_of_signed_varying_root_dispersion {b δ : ℚ} (hb : 78/145 < b)
    (input : SignedVaryingRootDispersion b δ) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨μ,β,hμ,hβ,hbβ,margin⟩ := exists_moment_targets hb
  exact finite_of_moment_input hμ hβ margin (input.2 μ β hμ hbβ)

theorem midpoint_test :
    (7:ℚ)/13 - 78/145 = 1/1885 ∧
    (78:ℚ)/145 < 2029/3770 ∧ (2029:ℚ)/3770 < 7/13 ∧
    (2:ℝ)/(2029/3770) < 7433/2000 ∧
    (39:ℝ) * 145 + 39 * (7433/2000) * 200000 < 145 * 200000 := by
  norm_num

theorem finite_of_midpoint_moments {δ : ℚ} (input : MomentInput δ 200000 (7433/2000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite_of_moment_input (by norm_num) (by norm_num) midpoint_test.2.2.2.2 input

theorem finite_of_midpoint_dispersion {δ : ℚ}
    (input : SignedVaryingRootDispersion (2029/3770) δ) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  exact finite_of_midpoint_moments
    (input.2 _ _ (by norm_num) (by norm_num))

theorem finite_of_level_11_20 {δ : ℚ} (input : SignedVaryingRootDispersion (11/20) δ) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite_of_signed_varying_root_dispersion (by norm_num) input

/-- Variant for a single chosen array and a single pair of finite targets.
It also applies when the sieve weight is given by a different construction. -/
theorem finite_of_one_array (F : GroupedConstellation 145 39 m)
    (tight : TightSpacing F) {N₀ : ℕ}
    (input : ∀ N ≥ N₀, ∃ (w : ℕ → ℝ) (α : ℝ), (∀ n ∈ window N, 0 ≤ w n) ∧
       LocalizedMoments F (window N) w 200000 (7433/2000) α) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply finite_of_moments F tight (N₀ := N₀)
  intro N hN
  obtain ⟨w,α,hw,h⟩ := input N hN
  exact ⟨w,hw,moment_surplus_of_controlled (by decide) (by norm_num) (by norm_num)
    (controlled_of_localized (by norm_num) (by norm_num) h)⟩

end Erdos287.Scheme6
