import Paper287.Pressure

/-!
# Fluctuations of hard-core deletions

For the finite tilt in Section 5, the sites are not independent. Conditioning on
the first site nevertheless gives a variance bound uniform over all tilts and
all choices of the frozen set. The argument uses decreasing reciprocal weights.
-/

noncomputable section
namespace Paper287.Variance

open Finset Real Filter Topology Paper287.Chains Paper287.Pressure

variable {S : Finset ℕ} {a : ℕ} (M : ℕ) (b : ℝ)

/-- The free sets in the two branches are S minus a and S minus both a and
its right neighbour. The second formula also applies when a+1 is frozen. -/
private theorem moment_step (ha : a ∈ S) (first : ∀ n ∈ S, a ≤ n) (f : ℝ → ℝ) :
    moment S M (fun D => f (mass D)) b =
      moment (S.erase a) M (fun D => f (mass D)) b +
      exp (-b * M * (1 / (a : ℝ))) *
        moment ((S.erase a).erase (a+1)) M (fun D => f (1 / (a : ℝ) + mass D)) b := by
  let T := (S.erase a).erase (a+1)
  have skip : (deletions S).filter (fun D => a ∉ D) = deletions (S.erase a) := by
    ext D
    rw [mem_filter, mem_deletions, mem_deletions]
    constructor
    · rintro ⟨⟨sub,iso⟩,no⟩
      exact ⟨fun n hn => mem_erase.mpr ⟨fun e => no (e ▸ hn),sub hn⟩,iso⟩
    · rintro ⟨sub,iso⟩
      exact ⟨⟨sub.trans (erase_subset _ _),iso⟩,fun h => notMem_erase _ _ (sub h)⟩
  have avoid (D : Finset ℕ) (h : D ∈ deletions T) : a ∉ D :=
    fun ha' => notMem_erase _ _ (mem_erase.mp ((mem_deletions.mp h).1 ha')).2
  unfold moment
  rw [← sum_filter_add_sum_filter_not (deletions S) (fun D => a ∈ D), skip, add_comm, mul_sum]
  congr 1
  symm
  refine sum_bij' (fun D _ => insert a D) (fun E _ => E.erase a) ?_ ?_ ?_ ?_ ?_
  · intro D hd
    obtain ⟨sub,iso⟩ := mem_deletions.mp hd
    have hds : D ⊆ S := (sub.trans (erase_subset _ _)).trans (erase_subset _ _)
    refine mem_filter.mpr ⟨mem_deletions.mpr ⟨insert_subset ha hds,?_⟩,mem_insert_self _ _⟩
    intro n hn hm
    rcases mem_insert.mp hn with rfl | h
    · rcases mem_insert.mp hm with e | h
      · omega
      · exact notMem_erase _ _ (sub h)
    rcases mem_insert.mp hm with e | h'
    · have := first n (hds h)
      omega
    exact iso n h h'
  · intro E he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    obtain ⟨sub,iso⟩ := mem_deletions.mp h
    refine mem_deletions.mpr ⟨?_, fun n hn hm =>
      iso n (mem_erase.mp hn).2 (mem_erase.mp hm).2⟩
    intro n hn
    obtain ⟨ne,hmem⟩ := mem_erase.mp hn
    exact mem_erase.mpr ⟨fun e => iso a h' (e ▸ hmem),mem_erase.mpr ⟨ne,sub hmem⟩⟩
  · exact fun D hd => erase_insert (avoid _ hd)
  · exact fun E he => insert_erase (mem_filter.mp he).2
  · intro D hd
    have add : mass (insert a D) = 1 / (a : ℝ) + mass D := sum_insert (avoid D hd)
    unfold weight
    simp only [add, mul_add, exp_add, mul_assoc]

private theorem partition_step (ha : a ∈ S) (first : ∀ n ∈ S, a ≤ n) :
    partition S M b = partition (S.erase a) M b +
      exp (-b * M * (1 / (a : ℝ))) * partition ((S.erase a).erase (a+1)) M b :=
  moment_step M b ha first (fun _ => 1)

private theorem normalized (T : Finset ℕ) :
    moment T M mass b = partition T M b * mean T M b := by
  unfold mean
  rw [mul_div_cancel₀ _ (partition_pos T M b).ne']

private theorem shift (T : Finset ℕ) (d : ℝ) :
    moment T M (fun D => d + mass D) b = partition T M b * (d + mean T M b) := by
  rw [mul_add, ← normalized]
  unfold partition moment
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem mean_step (ha : a ∈ S) (first : ∀ n ∈ S, a ≤ n) :
    partition S M b * mean S M b =
      partition (S.erase a) M b * mean (S.erase a) M b +
      (exp (-b * M * (1 / (a : ℝ))) * partition ((S.erase a).erase (a+1)) M b) *
        (1 / (a : ℝ) + mean ((S.erase a).erase (a+1)) M b) := by
  simpa only [normalized, shift, mul_assoc] using moment_step M b ha first (fun t => t)

/-- Inserting a new least site can only increase the expected mass, by at
most its reciprocal. The intervening neighbour can absorb part of this gain. -/
theorem mean_erase_bound (pos : 0 < a) (first : ∀ n ∈ S, a ≤ n) :
    0 ≤ mean S M b - mean (S.erase a) M b ∧
      mean S M b - mean (S.erase a) M b ≤ 1 / (a : ℝ) := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases ha : a ∈ S
    · have hmin : ∀ n ∈ S.erase a, a+1 ≤ n := by
        intro n hn
        obtain ⟨ne,h⟩ := mem_erase.mp hn
        have := first n h
        omega
      obtain ⟨hl,hu⟩ := ih _ (erase_ssubset ha) (Nat.succ_pos _) hmin
      let x := 1 / (a : ℝ)
      let u := mean (S.erase a) M b
      let v := mean ((S.erase a).erase (a+1)) M b
      have small : 1 / ((a+1 : ℕ) : ℝ) ≤ x :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr (by omega))
      have diff : u ≤ x + v ∧ x + v ≤ x + u := by
        change 0 ≤ u - v at hl
        change u - v ≤ _ at hu
        constructor <;> linarith
      let p := partition (S.erase a) M b
      let q := exp (-b * M * x) * partition ((S.erase a).erase (a+1)) M b
      have hp : 0 < p := partition_pos _ _ _
      have hq : 0 < q := mul_pos (exp_pos _) (partition_pos _ _ _)
      have hsplit : partition S M b = p + q := partition_step M b ha first
      have hav : partition S M b * mean S M b = p * u + q * (x + v) :=
        mean_step M b ha first
      change 0 ≤ mean S M b - u ∧ mean S M b - u ≤ x
      rw [sub_nonneg, sub_le_iff_le_add]
      constructor <;> apply (mul_le_mul_iff_right₀ (partition_pos S M b)).mp
      · rw [hav,hsplit]
        linarith only [mul_le_mul_of_nonneg_left diff.1 hq.le]
      · rw [hav,hsplit]
        have hx : 0 ≤ x := by unfold x; positivity
        linarith only [mul_le_mul_of_nonneg_left diff.2 hq.le, mul_nonneg hp.le hx]
    · rw [erase_eq_of_notMem ha, sub_self]
      exact ⟨le_rfl, by positivity⟩

/-- Shift the origin in a quadratic moment. -/
private theorem centered (T : Finset ℕ) (c : ℝ) :
    moment T M (fun D => (mass D - c)^2) b =
      partition T M b * (variance T M b + (mean T M b - c)^2) := by
  have expand :
      moment T M (fun D => (mass D - c)^2) b =
        moment T M (fun D => mass D ^ 2) b - (2*c) * moment T M mass b +
          c ^ 2 * partition T M b := by
    unfold partition moment
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [expand, variance_eq, normalized]
  have hz := (partition_pos T M b).ne'
  field_simp
  ring

private theorem quadratic_step (ha : a ∈ S) (first : ∀ n ∈ S, a ≤ n) (c : ℝ) :
    partition S M b * (variance S M b + (mean S M b - c)^2) =
      partition (S.erase a) M b * (variance (S.erase a) M b + (mean (S.erase a) M b - c)^2) +
      (exp (-b * M * (1 / (a : ℝ))) * partition ((S.erase a).erase (a+1)) M b) *
        (variance ((S.erase a).erase (a+1)) M b +
          (1 / (a : ℝ) + mean ((S.erase a).erase (a+1)) M b - c)^2) := by
  have aux (x t : ℝ) : 1 / (a : ℝ) + t - x = t - (x - 1 / (a : ℝ)) := by ring
  rw [aux, mul_assoc (exp _) (partition _ _ _) _, ← centered M b S c,
    ← centered M b (S.erase a) c, ← centered M b ((S.erase a).erase (a+1)) (c-1/(a : ℝ))]
  simpa only [aux] using moment_step M b ha first (fun t => (t - c)^2)

/-- Comparing both branches about the midpoint of their means costs at
most one quarter of the square of the first reciprocal. -/
theorem variance_step (ha : a ∈ S) (pos : 0 < a) (first : ∀ n ∈ S, a ≤ n) {K : ℝ}
    (h₀ : variance (S.erase a) M b ≤ K)
    (h₁ : variance ((S.erase a).erase (a+1)) M b ≤ K) :
    variance S M b ≤ K + (1 / (a : ℝ))^2 / 4 := by
  let T := S.erase a
  let U := T.erase (a+1)
  let x := 1 / (a : ℝ)
  let d := mean T M b
  let e := mean U M b
  let c := (d + x + e) / 2
  have hmin : ∀ n ∈ T, a+1 ≤ n := by
    intro n hn
    obtain ⟨ne,h⟩ := mem_erase.mp hn
    have := first n h
    omega
  obtain ⟨hl,hu⟩ := mean_erase_bound M b (Nat.succ_pos a) hmin
  have small : 1 / ((a+1 : ℕ) : ℝ) ≤ x :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr (by omega))
  have shift : 0 ≤ d - e ∧ d - e ≤ x := ⟨hl,hu.trans small⟩
  have dist : (x + e - d)^2 ≤ x^2 :=
    pow_le_pow_left₀ (by linarith [shift.2]) (by linarith [shift.1]) 2
  have hD : variance T M b + (d - c)^2 ≤ K + x^2 / 4 := by
    change variance T M b ≤ K at h₀
    unfold c
    linarith only [dist,h₀]
  have hE : variance U M b + (x + e - c)^2 ≤ K + x^2 / 4 := by
    change variance U M b ≤ K at h₁
    unfold c
    linarith only [dist,h₁]
  have hp := partition_pos S M b
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ ≤ partition S M b * (variance S M b + (mean S M b - c)^2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hp.le
    _ ≤ _ := by
      rw [quadratic_step M b ha first c, partition_step M b ha first, add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hD (partition_pos T M b).le)
        (mul_le_mul_of_nonneg_left hE
          (mul_nonneg (exp_pos _).le (partition_pos U M b).le))

/-- The independent-site variance bound still holds for these dependent
variables. This statement is uniform over the tilt and all positive free sites. -/
theorem variance_le_sum (pos : ∀ n ∈ S, 0 < n) :
    variance S M b ≤ ∑ n ∈ S, (1 / (n : ℝ))^2 / 4 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let i := S.min' hs
      have hi : i ∈ S := S.min'_mem hs
      have h₀ := erase_ssubset hi
      have h₁ := Finset.ssubset_of_subset_of_ssubset (erase_subset (i+1) _) h₀
      have sub : (S.erase i).erase (i+1) ⊆ S :=
        (erase_subset _ _).trans (erase_subset _ _)
      have bound₀ := ih _ h₀ (fun n hn => pos n ((erase_subset _ _) hn))
      have bound₁ := ih _ h₁ (fun n hn => pos n (sub hn))
      rw [← sum_erase_add _ _ hi]
      exact variance_step M b hi (pos i hi) (fun n hn => S.min'_le n hn) bound₀
        (bound₁.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          (fun _ _ _ => by positivity)))
    · rw [not_nonempty_iff_eq_empty.mp hs]
      have empty : deletions ∅ = {∅} := by
        ext D
        simp [mem_deletions]
        intro h
        simp [h]
      simp [variance, mean, moment, empty, mass]

/-- On any free subgraph of (L,M], the variance is bounded by the number
of allowed sites times one quarter of the largest squared reciprocal. -/
theorem variance_bound {L M : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioc L M) (b : ℝ) :
    variance S M b ≤ (M : ℝ) / (4 * ((L : ℝ) + 1)^2) := by
  have hc : S.card ≤ M := (card_le_card hs).trans (by rw [Nat.card_Ioc]; omega)
  have hl : 0 < (L : ℝ) + 1 := by positivity
  calc
    _ ≤ ∑ n ∈ S, (1 / (n : ℝ))^2 / 4 :=
      variance_le_sum M b (fun _ hn => Nat.lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (hs hn)).1)
    _ ≤ ∑ _ ∈ S, (1 / ((L : ℝ) + 1))^2 / 4 := by
      refine sum_le_sum fun n hn => div_le_div_of_nonneg_right ?_ (by norm_num)
      have h : (L : ℝ) + 1 ≤ n := by
        exact_mod_cast (show L+1 ≤ n from (mem_Ioc.mp (hs hn)).1)
      exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hl h) 2
    _ = (S.card : ℝ) / (4 * ((L : ℝ) + 1)^2) := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

/-- Scaled variance bound independent of the free sites and the tilt. -/
theorem scaled_bound {L M : ℕ} {S : Finset ℕ} {d : ℝ} (hm : 0 < M)
    (hd : 0 < d) (hl : d ≤ (L : ℝ) / M) (hs : S ⊆ Ioc L M) (b : ℝ) :
    (M : ℝ) * variance S M b ≤ 1 / (4 * d^2) := by
  have hm' : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  have lo : d * M ≤ (L : ℝ) + 1 :=
    ((le_div_iff₀ hm').mp hl).trans (le_add_of_nonneg_right zero_le_one)
  refine (mul_le_mul_of_nonneg_left (variance_bound hs b) hm'.le).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ (mul_pos hd hm').le lo 2]

/-- The quantitative hypothesis on variance in the entropy transfer, valid
simultaneously for all sets of free sites and for every choice of tilt. -/
theorem eventually_concentration {c : ℝ} (hc : 0 < c) (L : ℕ → ℕ)
    (hL : Tendsto (fun M => (L M : ℝ) / M) atTop (𝓝 c))
    (δ : ℕ → ℝ) (hδ : Tendsto (fun M : ℕ => (M : ℝ) * δ M ^ 2) atTop atTop) :
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Ioc (L M) M → ∀ b : ℝ,
      2 * variance S M b ≤ δ M ^ 2 := by
  filter_upwards [eventually_gt_atTop 0, hL.eventually_const_le (half_lt_self hc),
    hδ.eventually (eventually_ge_atTop (2 * (1 / (4 * (c / 2)^2))))]
    with M hm hl h S hs b
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hm : 0 < (M : ℝ))).mp
  linarith only [scaled_bound hm (half_pos hc) hl hs b, h]

/-- The precise H/80 window used in Section 5. -/
theorem eventually_H80 {c : ℝ} (hc : 0 < c) (L : ℕ → ℕ)
    (hL : Tendsto (fun M => (L M : ℝ) / M) atTop (𝓝 c))
    (H : ℕ → ℚ) (hH : Tendsto (fun M : ℕ => (M : ℝ) * (H M : ℝ) ^ 2) atTop atTop) :
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Ioc (L M) M → ∀ b : ℝ,
      2 * variance S M b ≤ ((H M : ℝ) / 80) ^ 2 := by
  apply eventually_concentration hc L hL (fun M => (H M : ℝ) / 80)
  simpa only [div_pow, ← mul_div_assoc] using hH.atTop_div_const (by norm_num : (0 : ℝ) < 80^2)

end Paper287.Variance

end
