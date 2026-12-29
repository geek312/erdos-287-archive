import Erdos287.GroupedConstruction

/-!
# Joined edges and the eleven-group exclusion window

For two sites in joined groups write their distance as q. Divisibility
produces the two consecutive exclusions k(an+1), (k+1)(bn+1) with
ka=(k+1)b=s. In particular k+1 ≤ s, so the upper endpoint can be
controlled without a separate threshold on the height of the array.
-/

namespace Erdos287.Scheme7

open Finset Scheme5

/-- Groups at distance at least d along both arcs of the cycle. -/
abbrev JoinedGroups := Scheme5.ValidDiff

/-- The spacing error is measured in units of Δ. Only ordered pairs
of joined groups have either a spacing or a divisibility condition. -/
structure IsEdgeOnlyClusteredConstellation (G d m : ℕ)
    (site : Fin G → Fin m → ℕ) (Δ : ℕ) (ε : ℝ) : Prop where
  eps_pos : 0 < ε
  step_pos : 0 < Δ
  site_pos : ∀ g i, 0 < site g i
  within : ∀ g, StrictMono (site g)
  between : ∀ g h : Fin G, g.val < h.val → ∀ i j, site g i < site h j
  edge : ∀ g h : Fin G, g.val < h.val → JoinedGroups G d g h → ∀ i j : Fin m,
      (site h j - site g i) ∣ site g i ∧
      |((site h j - site g i : ℕ) : ℝ) - ((h.val - g.val : ℕ) : ℝ) * Δ| < ε * Δ

/-- All prime forms have the same numerator in their slope. -/
structure ElevenArray (m : ℕ) where
  site : Fin 11 → Fin m → ℕ
  Δ : ℕ
  U : ℕ
  geometry : IsEdgeOnlyClusteredConstellation 11 3 m site Δ (1/1000)
  scale_pos : 0 < U
  site_dvd : ∀ g i, site g i ∣ U * (3 * Δ)

/-- The common sample interval (N,201N/200]. -/
def elevenWindow (N : ℕ) : Finset ℕ := Ioc N (201 * N / 200)

namespace ElevenArray

variable {m : ℕ}

def slope (F : ElevenArray m) (g : Fin 11) (i : Fin m) : ℕ :=
  F.U * (3 * F.Δ) / F.site g i

def counts (F : ElevenArray m) (n : ℕ) (g : Fin 11) : ℕ :=
  (univ.filter (fun i : Fin m => Nat.Prime (F.slope g i * n + 1))).card

theorem slope_pos (F : ElevenArray m) (g : Fin 11) (i : Fin m) : 0 < F.slope g i :=
  Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos F.scale_pos
    (Nat.mul_pos (by decide) F.geometry.step_pos)) (F.site_dvd g i)) (F.geometry.site_pos g i)

/-- The same normalization gives distinct slopes at any two distinct sites. -/
theorem slope_injective (F : ElevenArray m) :
    Function.Injective (fun z : Fin 11 × Fin m => F.slope z.1 z.2) := by
  rintro ⟨g,i⟩ ⟨h,j⟩ eq
  change F.slope g i = F.slope h j at eq
  have left : F.site g i * F.slope g i = F.U * (3 * F.Δ) :=
    Nat.mul_div_cancel' (F.site_dvd g i)
  have right : F.site h j * F.slope h j = F.U * (3 * F.Δ) :=
    Nat.mul_div_cancel' (F.site_dvd h j)
  rw [eq] at left
  have E := Nat.eq_of_mul_eq_mul_right (F.slope_pos h j) (left.trans right.symm)
  rcases lt_trichotomy g.val h.val with lt | same | gt
  · exact (ne_of_lt (F.geometry.between g h lt i j) E).elim
  · cases Fin.ext same
    rw [(F.geometry.within g).injective E]
  · exact (ne_of_lt (F.geometry.between h g gt j i) E.symm).elim

private theorem slope_bounds {q s U Δ y : ℕ} (hΔ : 0 < Δ)
    (hy : 3 * Δ ≤ y) (hy' : y ≤ 8 * Δ)
    (he : |(q : ℝ) - (y : ℝ)| < 1/1000 * Δ)
    (hs : q * s = U * (3 * Δ)) :
    3000 * U ≤ 8001 * s ∧ 2999 * s ≤ 3000 * U := by
  obtain ⟨el,eh⟩ := abs_lt.mp he
  have yl : 3 * (Δ : ℝ) ≤ y := by exact_mod_cast hy
  have yh : (y : ℝ) ≤ 8 * Δ := by exact_mod_cast hy'
  have ql : 2999 * Δ ≤ 1000 * q := by
    exact_mod_cast (show 2999 * (Δ : ℝ) ≤ 1000 * q by linarith only [el, yl])
  have qh : 1000 * q ≤ 8001 * Δ := by
    exact_mod_cast (show 1000 * (q : ℝ) ≤ 8001 * Δ by linarith only [eh, yh])
  have lo := Nat.mul_le_mul_right s ql
  have hi := Nat.mul_le_mul_right s qh
  rw [Nat.mul_assoc, Nat.mul_assoc 1000, hs, Nat.mul_left_comm U, Nat.mul_comm U Δ] at lo
  rw [Nat.mul_assoc, hs, Nat.mul_left_comm U, Nat.mul_comm U Δ, Nat.mul_assoc 8001] at hi
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hΔ
    rw [Nat.mul_left_comm, Nat.mul_left_comm Δ 8001]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hΔ
    rw [Nat.mul_left_comm, Nat.mul_left_comm Δ 3000]
    omega

private theorem pair_data (F : ElevenArray m)
    {g h : Fin 11} (gh : g.val < h.val) (valid : JoinedGroups 11 3 g h) (i j : Fin m) :
    ∃ k s : ℕ, k < s ∧ k * F.slope g i = s ∧ (k+1) * F.slope h j = s ∧
      3000 * F.U ≤ 8001 * s ∧ 2999 * s ≤ 3000 * F.U := by
  let q := F.site h j - F.site g i
  obtain ⟨div,he⟩ := F.geometry.edge g h gh valid i j
  have qp : 0 < q := Nat.sub_pos_of_lt (F.geometry.between g h gh i j)
  obtain ⟨k,hk⟩ := div
  change F.site g i = q * k at hk
  have hk' : F.site h j = q * (k+1) := by
    rw [Nat.mul_succ, ← hk]
    dsimp [q] at qp ⊢
    omega
  let s := k * F.slope g i
  have hs : q * s = F.U * (3 * F.Δ) := by
    dsimp only [s, slope]
    rw [← Nat.mul_assoc, ← hk]
    exact Nat.mul_div_cancel' (F.site_dvd g i)
  have hs' : (k+1) * F.slope h j = s := by
    apply Nat.eq_of_mul_eq_mul_left qp
    rw [hs, ← Nat.mul_assoc, ← hk']
    exact Nat.mul_div_cancel' (F.site_dvd h j)
  have size : k < s := by
    have := Nat.mul_le_mul_left (k+1) (F.slope_pos h j)
    rw [Nat.mul_one, hs'] at this
    omega
  refine ⟨k,s,size,rfl,hs',?_⟩
  unfold JoinedGroups ValidDiff at valid
  rw [Nat.dist_eq_sub_of_le gh.le] at valid
  apply slope_bounds F.geometry.step_pos (Nat.mul_le_mul_right F.Δ valid.1)
    (Nat.mul_le_mul_right F.Δ valid.2) _ hs
  simpa only [Nat.cast_mul] using he

private theorem threshold_le {U : ℕ} (hU : 0 < U) : U ≤ BThreshold (3 * U) := by
  obtain ⟨dvd,pos⟩ := dvd_lcmUpTo (j := U) (C := 3 * U) hU (by omega)
  have h₁ : 1 ∈ Icc 1 (3 * U) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  refine (Nat.le_of_dvd pos dvd).trans ?_
  simpa only [BThreshold, Nat.div_one] using single_le_sum (f := fun j => lcmUpTo (3 * U) / j)
    (fun _ _ => Nat.zero_le _) h₁

private theorem window_bounds {U N n k s M : ℕ}
    (hU : 0 < U) (hk : k < s) (ht : BThreshold (3 * U) < N)
    (hs : 3000 * U ≤ 8001 * s) (hs' : 2999 * s ≤ 3000 * U)
    (hn : N < n) (hshort : 200 * n ≤ 201 * N)
    (hlo : 101 * (U*N) ≤ 100 * M) (hhi : 1000 * M ≤ 1014 * (U*N)) :
    36790 * M ≤ 100000 * (s*n+k) ∧ s*n+k < M := by
  have sN := Nat.mul_le_mul_right N hs
  have sN' := Nat.mul_le_mul_right N hs'
  rw [Nat.mul_assoc, Nat.mul_assoc 8001] at sN
  rw [Nat.mul_assoc, Nat.mul_assoc 3000] at sN'
  have sn := Nat.mul_le_mul_left s hn.le
  constructor
  · omega
  · have ub : s * n + k < s * (n + 1) := by rw [Nat.mul_succ]; omega
    apply lt_of_lt_of_le ub
    by_cases large : 250 ≤ N
    · have sn' := Nat.mul_le_mul_left s (show 2000 * (n+1) ≤ 2018 * N by omega)
      rw [Nat.mul_left_comm, Nat.mul_left_comm s 2018] at sn'
      omega
    · have small := (threshold_le hU).trans_lt ht
      have sn' := Nat.mul_le_mul_left s (show 100 * (n+1) ≤ 101 * N by omega)
      rw [Nat.mul_left_comm, Nat.mul_left_comm s 101] at sn'
      have := Nat.mul_le_mul_right N (show s ≤ U by omega)
      omega

private theorem exclude_prime {A : Finset ℕ} (hA : IsExceptionalSet A)
    {U N n a : ℕ} (hU : 0 < U) (ht : BThreshold (3*U) < N)
    (hn : N < n) (ha : 0 < a)
    (hM : 1000 * A.max' hA.nonempty ≤ 1014 * (U * N))
    (hp : Nat.Prime (a*n+1)) :
    ∀ x ∈ A, ¬ (a*n+1 ∣ x) := by
  have hn' : N ≤ a*n := hn.le.trans (by simpa using Nat.mul_le_mul_right n ha)
  apply prime_multiple_excluded hA hp (C := 3*U) (by omega) _ (by omega)
  have ub := Nat.mul_le_mul_left U hn'
  rw [Nat.add_mul, Nat.mul_assoc 3, Nat.mul_add U]
  omega

/-- A single joined pair of prime values excludes every M in the common window. -/
theorem not_exceptionalMax_of_pair (F : ElevenArray m)
    {N n M : ℕ} (ht : BThreshold (3 * F.U) < N) (hn : n ∈ elevenWindow N)
    {g h : Fin 11} (gh : g.val < h.val) (valid : JoinedGroups 11 3 g h)
    {i j : Fin m} (hp : Nat.Prime (F.slope g i * n + 1))
    (hq : Nat.Prime (F.slope h j * n + 1))
    (hlo : 101 * (F.U*N) ≤ 100 * M) (hhi : 1000 * M ≤ 1014 * (F.U*N)) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,hA,rfl⟩
  obtain ⟨k,s,hk,hka,hkb,hs,hs'⟩ := pair_data F gh valid i j
  obtain ⟨hN,hshort⟩ := mem_Ioc.mp hn
  obtain ⟨low,high⟩ :=
    window_bounds F.scale_pos hk ht hs hs' hN (by omega) hlo hhi
  have small := min_bound_36790 hA
  rcases hA.gap_le_two (s*n+k) (by omega) high with left | right
  · apply exclude_prime hA F.scale_pos ht hN (F.slope_pos g i) hhi hp _ left
    use k
    rw [← hka]
    ring
  · apply exclude_prime hA F.scale_pos ht hN (F.slope_pos h j) hhi hq _ right
    use k + 1
    rw [← hkb]
    ring

private theorem of_counts (F : ElevenArray m)
    {N n M : ℕ} (ht : BThreshold (3 * F.U) < N) (hn : n ∈ elevenWindow N)
    {g h : Fin 11} (gh : g.val < h.val) (valid : JoinedGroups 11 3 g h)
    (hp : 0 < F.counts n g) (hq : 0 < F.counts n h)
    (hlo : 101 * (F.U*N) ≤ 100 * M) (hhi : 1000 * M ≤ 1014 * (F.U*N)) :
    ¬ ExceptionalMax M := by
  obtain ⟨i,hi⟩ := card_pos.mp hp
  obtain ⟨j,hj⟩ := card_pos.mp hq
  exact F.not_exceptionalMax_of_pair ht hn gh valid (i := i) (j := j)
    (mem_filter.mp hi).2 (mem_filter.mp hj).2 hlo hhi

/-- Four occupied groups cannot be independent in the eleven-cycle distance graph. -/
theorem not_exceptionalMax_of_four_groups (F : ElevenArray m)
    {N n M : ℕ} (ht : BThreshold (3 * F.U) < N) (hn : n ∈ elevenWindow N)
    (four : 4 ≤ (univ.filter fun g => 0 < F.counts n g).card)
    (hlo : 101 * (F.U*N) ≤ 100 * M) (hhi : 1000 * M ≤ 1014 * (F.U*N)) :
    ¬ ExceptionalMax M := by
  intro ex
  have hI : Independent 3 (univ.filter fun g => 0 < F.counts n g) := by
    intro g hg h hh valid
    have hp := (mem_filter.mp hg).2
    have hq := (mem_filter.mp hh).2
    by_cases lt : g.val < h.val
    · exact F.of_counts ht hn lt valid hp hq hlo hhi ex
    · have gt : h.val < g.val := by unfold ValidDiff Nat.dist at valid; omega
      exact F.of_counts ht hn gt (by simpa [JoinedGroups, ValidDiff, Nat.dist_comm h.val g.val]
        using valid) hq hp hlo hhi ex
  have H := cyclic_independence_bound (by decide) hI
  omega

/-- The same exclusion from the unnormalized weighted first and second moments. -/
theorem not_exceptionalMax_of_moments (F : ElevenArray m)
    {N M : ℕ} (ht : BThreshold (3 * F.U) < N)
    {w : ℕ → ℝ} (hw : ∀ n ∈ elevenWindow N, 0 ≤ w n)
    (hm : MomentSurplus 3 (elevenWindow N) w F.counts)
    (hlo : 101 * (F.U*N) ≤ 100 * M) (hhi : 1000 * M ≤ 1014 * (F.U*N)) :
    ¬ ExceptionalMax M := by
  obtain ⟨n,hn,g,h,gh,valid,hp,hq⟩ :=
    pair_of_moment_surplus (by decide) (by decide) hw hm
  exact F.of_counts ht hn gh valid hp hq hlo hhi

end ElevenArray
end Erdos287.Scheme7

