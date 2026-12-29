import Erdos287.CascadeIncidence

/-!
# Large active primes and exclusion from shifted multiples

For a given maximum M, all exceptional representations share a computable
list of candidate primes in each cofactor range. With B(C) < P² there is
at most one prime ≥ P per numerator. Without that hypothesis there are
still at most C distinct prime divisors per numerator. This gives a
logarithmic-window bound without an asymptotic estimate for the lcm.

The last section tests arbitrary interior multiples j*q and includes
the interval [1057,1207] as a kernel-checked example.
-/

namespace Erdos287.Scheme4

open Finset

/-- A finite family independent of any choice of representation. -/
def cofactorNumerators (C L : ℕ) : Finset ℕ :=
  ((Icc L C).powerset.erase ∅).image (cofactorNumerator C)

/-- The exact quotient filter discards primes outside the requested fibre. -/
def activePrimeCandidates (M C L P : ℕ) : Finset ℕ :=
  (candidatePrimes C P (Icc L C)).filter (fun r => M / r = C)

theorem cofactorNumerators_bounds {C L n : ℕ} (hL : 1 ≤ L)
    (hn : n ∈ cofactorNumerators C L) : 0 < n ∧ n ≤ BThreshold C := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hn
  obtain ⟨ne, sub⟩ := mem_erase.mp hS
  exact cofactorNumerator_bounds (nonempty_iff_ne_empty.mpr ne)
    ((mem_powerset.mp sub).trans (Icc_subset_Icc hL le_rfl))

theorem cofactorNumerators_prime_unique {C L P n p q : ℕ} (hL : 1 ≤ L)
    (hB : BThreshold C < P^2) (hn : n ∈ cofactorNumerators C L)
    (hp : p.Prime) (hq : q.Prime) (hPp : P ≤ p) (hPq : P ≤ q)
    (hdp : p ∣ n) (hdq : q ∣ n) : p = q := by
  obtain ⟨pos, le⟩ := cofactorNumerators_bounds hL hn
  exact large_prime_divisor_unique pos le hp hq
    (hB.trans_le (Nat.pow_le_pow_left hPp 2)) (hB.trans_le (Nat.pow_le_pow_left hPq 2)) hdp hdq

theorem mem_activePrimeCandidates_iff {M C L P r : ℕ} (hL : 1 ≤ L) :
    r ∈ activePrimeCandidates M C L P ↔
      r.Prime ∧ P ≤ r ∧ M / r = C ∧ ∃ n ∈ cofactorNumerators C L, r ∣ n := by
  rw [activePrimeCandidates, mem_filter, mem_candidatePrimes_iff (Icc_subset_Icc hL le_rfl)]
  constructor
  · rintro ⟨⟨hr, hP, S, ne, sub, hd⟩, hC⟩
    exact ⟨hr, hP, hC, _, mem_image.mpr ⟨S,
      mem_erase.mpr ⟨ne.ne_empty, mem_powerset.mpr sub⟩, rfl⟩, hd⟩
  · rintro ⟨hr, hP, hC, n, hn, hd⟩
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hn
    obtain ⟨ne, sub⟩ := mem_erase.mp hS
    exact ⟨⟨hr, hP, S, nonempty_iff_ne_empty.mpr ne, mem_powerset.mp sub, hd⟩, hC⟩

/-- In fact the actual cofactor set witnesses divisibility. -/
theorem active_cofactorNumerator {A : Finset ℕ} {M C L r : ℕ} (hA : IsExceptionalSet A)
    (hM : A.max' hA.nonempty = M) (hr : r.Prime) (hC : M / r = C)
    (hmin : (L-1) * r < A.min' hA.nonempty) (hne : (cofactorSet A r).Nonempty) :
    cofactorNumerator C (cofactorSet A r) ∈ cofactorNumerators C L ∧
      r ∣ cofactorNumerator C (cofactorSet A r) := by
  have sub : cofactorSet A r ⊆ Icc 1 C := by
    rw [← hC, ← hM]
    exact cofactorSet_subset (fun a ha =>
      ⟨lt_of_lt_of_le (by decide) (hA.two_le a ha), A.le_max' _ ha⟩) hr.pos
  have low : cofactorSet A r ⊆ Icc L C := by
    intro j hj
    have h := Nat.lt_of_mul_lt_mul_right
      (hmin.trans_le (A.min'_le _ ((mem_cofactorSet hr.pos).mp hj)))
    exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp (sub hj)).2⟩
  exact ⟨mem_image.mpr ⟨_, mem_erase.mpr ⟨hne.ne_empty, mem_powerset.mpr low⟩, rfl⟩,
    prime_dvd_cofactorNumerator (fun a ha => lt_of_lt_of_le (by decide) (hA.two_le a ha))
      hA.sum_inv_eq_one hr sub⟩

theorem activePrimeCandidates_card_le {M C L P : ℕ}
    (hL : 1 ≤ L) (hB : BThreshold C < P^2) :
    (activePrimeCandidates M C L P).card ≤ 2^(C+1-L) - 1 := by
  rw [← Nat.card_Icc]
  exact (card_filter_le _ _).trans (candidatePrimes_card_le (Icc_subset_Icc hL le_rfl) hB)

/-- The union over all exceptional representations of maximum M.
A prime has its own existential witness. -/
noncomputable def activePrimesAtMax (M : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 M).filter fun r => r.Prime ∧ ∃ A : Finset ℕ, ∃ hA : IsExceptionalSet A,
    A.max' hA.nonempty = M ∧ (cofactorSet A r).Nonempty

theorem mem_activePrimesAtMax_iff {M r : ℕ} :
    r ∈ activePrimesAtMax M ↔ r.Prime ∧ ∃ A : Finset ℕ, ∃ hA : IsExceptionalSet A,
      A.max' hA.nonempty = M ∧ (cofactorSet A r).Nonempty := by
  classical
  rw [activePrimesAtMax, mem_filter, and_iff_right_of_imp]
  rintro ⟨hr,A,hA,hM,j,hj⟩
  have h := (mem_cofactorSet hr.pos).mp hj
  exact mem_Icc.mpr ⟨hr.pos, (Nat.le_of_dvd (lt_of_lt_of_le (by decide) (hA.two_le _ h))
    (dvd_mul_left r j)).trans ((A.le_max' _ h).trans_eq hM)⟩

private theorem lower_edge {A : Finset ℕ} {M C L r : ℕ} (hA : IsExceptionalSet A)
    (hM : A.max' hA.nonempty = M) (hC : M / r = C)
    (hlow : Real.exp 2 * (↑(L-1 : ℕ) : ℝ) ≤ C) :
    (L-1)*r < A.min' hA.nonempty := by
  have hmul := Nat.div_mul_le_self M r
  rw [hC] at hmul
  have hm : (C : ℝ) * r ≤ M := by exact_mod_cast hmul
  have h := (Scheme3.min_transcendental_sandwich hA).1
  rw [hM] at h
  have hh : Real.exp 2 * (↑((L-1)*r : ℕ) : ℝ) < Real.exp 2 * (A.min' hA.nonempty : ℝ) := by
    rw [Nat.cast_mul, ← mul_assoc]
    exact ((mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg r)).trans hm).trans_lt
      ((lt_add_one _).trans h)
  exact_mod_cast (lt_of_mul_lt_mul_left hh (Real.exp_pos _).le)

theorem activePrimesAtMax_subset {M C L P : ℕ} (hL : 1 ≤ L)
    (hlow : Real.exp 2 * (↑(L-1 : ℕ) : ℝ) ≤ C) :
    (activePrimesAtMax M).filter (fun r => P ≤ r ∧ M / r = C) ⊆
      activePrimeCandidates M C L P := by
  intro r hr
  obtain ⟨h, hP, hC⟩ := mem_filter.mp hr
  obtain ⟨hp, A, hA, hM, ne⟩ := mem_activePrimesAtMax_iff.mp h
  exact (mem_activePrimeCandidates_iff hL).mpr ⟨hp, hP, hC, _,
    active_cofactorNumerator hA hM hp hC (lower_edge hA hM hC hlow) ne⟩

/-- Simultaneous bound, including different representations for different primes. -/
theorem activePrimesAtMax_card_le {M C L P : ℕ} (hL : 1 ≤ L)
    (hlow : Real.exp 2 * (↑(L-1 : ℕ) : ℝ) ≤ C) (hB : BThreshold C < P^2) :
    ((activePrimesAtMax M).filter (fun r => P ≤ r ∧ M / r = C)).card ≤ 2^(C+1-L) - 1 :=
  (card_le_card (activePrimesAtMax_subset hL hlow)).trans (activePrimeCandidates_card_le hL hB)

/-! ## A bound requiring no prime number theorem -/

private theorem factorial_le_distinct_prod (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i) :
    s.card.factorial ≤ ∏ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · simp [he]
    let a := s.max' hn
    have ha : a ∈ s := s.max'_mem hn
    have hle : s.card ≤ a := by
      have sub : s ⊆ Icc 1 a := fun i hi => mem_Icc.mpr ⟨h _ hi, s.le_max' _ hi⟩
      simpa [Nat.card_Icc] using card_le_card sub
    have hsucc : (s.erase a).card + 1 = s.card := by
      rw [card_erase_of_mem ha, Nat.sub_add_cancel (card_pos.mpr hn)]
    have step := ih _ (erase_ssubset ha) (fun i hi => h i (mem_of_mem_erase hi))
    calc
      s.card.factorial = ((s.erase a).card + 1).factorial := by rw [hsucc]
      _ = s.card * (s.erase a).card.factorial := by rw [Nat.factorial_succ, hsucc]
      _ ≤ a * ∏ i ∈ s.erase a, i := Nat.mul_le_mul hle step
      _ = ∏ i ∈ s, i := mul_prod_erase s (fun i => i) ha

private theorem threshold_lt_factorial_succ (C : ℕ) : BThreshold C < (C+1).factorial := by
  have bound : lcmUpTo C ≤ C.factorial := by
    induction C with
    | zero => simp [lcmUpTo]
    | succ C ih =>
      have eq : lcmUpTo (C+1) = Nat.lcm (lcmUpTo C) (C+1) := by
        simp [lcmUpTo, List.range_succ]
      have pos : 0 < lcmUpTo C := by
        cases C with
        | zero => simp [lcmUpTo]
        | succ k => exact (dvd_lcmUpTo (j := 1) le_rfl (Nat.succ_pos k)).2
      rw [eq, Nat.factorial_succ, mul_comm]
      exact (Nat.lcm_le_mul pos (Nat.succ_pos _)).trans (Nat.mul_le_mul_right _ ih)
  calc
    BThreshold C ≤ ∑ _j ∈ Icc 1 C, C.factorial :=
      sum_le_sum fun _ _ => (Nat.div_le_self _ _).trans bound
    _ = C * C.factorial := by simp [Nat.card_Icc]
    _ < (C+1).factorial := by
      rw [Nat.factorial_succ]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.factorial_pos _)

/-- The product of t distinct positive integers is at least t!,
whereas the numerator is at most C·C! < (C+1)!. -/
theorem cofactorNumerator_primeFactors_card_le {C : ℕ} {S : Finset ℕ}
    (hne : S.Nonempty) (hS : S ⊆ Icc 1 C) :
    (cofactorNumerator C S).primeFactors.card ≤ C := by
  obtain ⟨pos, le⟩ := cofactorNumerator_bounds hne hS
  have h := factorial_le_distinct_prod (cofactorNumerator C S).primeFactors
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos)
  have strict := ((h.trans (Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd _))).trans le).trans_lt
    (threshold_lt_factorial_succ C)
  by_contra! bad
  exact strict.not_ge (Nat.factorial_le bad)

/-- This version loses a factor C, and needs no restriction on P. -/
theorem activePrimeCandidates_card_le_mul {M C L P : ℕ} (hL : 1 ≤ L) :
    (activePrimeCandidates M C L P).card ≤ 2^(C+1-L) * C := by
  refine (card_filter_le _ _).trans ?_
  unfold candidatePrimes
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _S ∈ (Icc L C).powerset.erase ∅, C := by
      refine sum_le_sum fun S hS => (card_filter_le _ _).trans ?_
      obtain ⟨ne, sub⟩ := mem_erase.mp hS
      exact cofactorNumerator_primeFactors_card_le (nonempty_iff_ne_empty.mpr ne)
        ((mem_powerset.mp sub).trans (Icc_subset_Icc hL le_rfl))
    _ ≤ 2^(C+1-L) * C := by
      rw [sum_const, smul_eq_mul, card_erase_of_mem (by simp), card_powerset, Nat.card_Icc]
      exact Nat.mul_le_mul_right C (Nat.sub_le _ _)

/-! ## All fibres in the logarithmic window -/

/-- The first permissible cofactor, rounded strictly upwards. -/
noncomputable def logWindowLower (C : ℕ) : ℕ := ⌊(C : ℝ) * Real.exp (-2)⌋₊ + 1

theorem logWindowLower_bound (C : ℕ) :
    Real.exp 2 * (↑(logWindowLower C - 1 : ℕ) : ℝ) ≤ C := by
  rw [logWindowLower, Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Real.exp_pos 2).le).trans ?_
  rw [Real.exp_neg, mul_left_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

/-- Every prime in this interval which is active in at least one representation. -/
noncomputable def logWindowPrimes (M : ℕ) (b : ℝ) : Finset ℕ :=
  (activePrimesAtMax M).filter (fun r => (M : ℝ) / (b * Real.log M) < r)

private theorem logWindow_quotient_bound {M r : ℕ} {b : ℝ} (hM : 2 ≤ M)
    (hb : 0 < b) (hlt : (M : ℝ) / (b * Real.log M) < r) :
    M / r ≤ ⌊b * Real.log M⌋₊ := by
  have pos : 0 < b * Real.log M := mul_pos hb
    (Real.log_pos (by exact_mod_cast (show 1 < M by omega)))
  have hmul : (↑(M/r) : ℝ) * r ≤ M := by exact_mod_cast Nat.div_mul_le_self M r
  have h := (div_lt_iff₀ pos).mp hlt
  rw [mul_comm] at h
  exact Nat.le_floor (lt_of_mul_lt_mul_right (hmul.trans_lt h) (Nat.cast_nonneg r)).le

theorem logWindowPrimes_subset {M : ℕ} {b : ℝ} (hM : 2 ≤ M) (hb : 0 < b) :
    logWindowPrimes M b ⊆ (Icc 1 ⌊b * Real.log M⌋₊).biUnion
      (fun C => activePrimeCandidates M C (logWindowLower C) 1) := by
  classical
  intro r hr
  obtain ⟨hact, hlt⟩ := mem_filter.mp hr
  have hp := (mem_activePrimesAtMax_iff.mp hact).1
  have hle : r ≤ M := (mem_Icc.mp (mem_filter.mp hact).1).2
  have hupper := logWindow_quotient_bound hM hb hlt
  exact mem_biUnion.mpr ⟨M/r, mem_Icc.mpr ⟨Nat.div_pos hle hp.pos, hupper⟩,
    activePrimesAtMax_subset (Nat.succ_pos _) (logWindowLower_bound (M/r))
      (mem_filter.mpr ⟨hact, hp.pos, rfl⟩)⟩

private theorem cofactor_choice_bound {M C : ℕ} {b : ℝ} (hM : 2 ≤ M)
    (hC : (C : ℝ) ≤ b * Real.log M) :
    (2 : ℝ) ^ (C + 1 - logWindowLower C) ≤
      2 * (M : ℝ) ^ (b * (1 - Real.exp (-2)) * Real.log 2) := by
  have ht : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hle : ⌊(C : ℝ) * Real.exp (-2)⌋₊ ≤ C := Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) ht)
  have hsize : (↑(C + 1 - logWindowLower C : ℕ) : ℝ) ≤
      1 + b * Real.log M * (1 - Real.exp (-2)) := by
    rw [logWindowLower, Nat.add_sub_add_right, Nat.cast_sub hle]
    have hfloor := Nat.lt_floor_add_one ((C : ℝ) * Real.exp (-2))
    have hscale := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr ht)
    linarith only [hfloor,hscale]
  have pos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [Real.rpow_def_of_pos pos]
  calc
    _ = Real.exp (↑(C + 1 - logWindowLower C : ℕ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp ((1 + b * Real.log M * (1 - Real.exp (-2))) * Real.log 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsize (Real.log_nonneg (by norm_num)))
    _ = 2 * Real.exp (Real.log M * (b * (1 - Real.exp (-2)) * Real.log 2)) := by
      rw [show (1 + b * Real.log M * (1 - Real.exp (-2))) * Real.log 2 =
        Real.log 2 + Real.log M * (b * (1 - Real.exp (-2)) * Real.log 2) by ring,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The exponent is b/b* with 1/b* = (1 - exp(-2)) log 2.
The explicit loss is quadratic in log M. No size assumption on B(C)
or asymptotic estimate for the lcm is used. -/
theorem logWindowPrimes_card_le {M : ℕ} {b : ℝ} (hM : 2 ≤ M) (hb : 0 < b) :
    ((logWindowPrimes M b).card : ℝ) ≤
      2 * (b * Real.log M)^2 * (M : ℝ) ^ (b * (1 - Real.exp (-2)) * Real.log 2) := by
  let T := b * Real.log M
  let H := (M : ℝ) ^ (b * (1 - Real.exp (-2)) * Real.log 2)
  let f := fun C => activePrimeCandidates M C (logWindowLower C) 1
  have hT : 0 ≤ T := mul_nonneg hb.le
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega)))
  have hf : (↑⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT
  have hH : 0 ≤ H := by unfold H; positivity
  have hnat : (logWindowPrimes M b).card ≤ ∑ C ∈ Icc 1 ⌊T⌋₊, (f C).card :=
    (card_le_card (logWindowPrimes_subset hM hb)).trans card_biUnion_le
  calc
    _ ≤ ∑ C ∈ Icc 1 ⌊T⌋₊, ((f C).card : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ _C ∈ Icc 1 ⌊T⌋₊, 2 * H * T := by
      refine sum_le_sum fun C hC => ?_
      have hle := (Nat.cast_le.mpr (mem_Icc.mp hC).2).trans hf
      have hcard : (f C).card ≤ 2^(C+1-logWindowLower C) * C :=
        activePrimeCandidates_card_le_mul (Nat.succ_pos _)
      have hreal : ((f C).card : ℝ) ≤ (2 : ℝ)^(C+1-logWindowLower C) * C := by
        exact_mod_cast hcard
      exact hreal.trans (mul_le_mul (cofactor_choice_bound hM hle) hle
        (Nat.cast_nonneg _) (by positivity))
    _ = ↑⌊T⌋₊ * (2 * H * T) := by simp [Nat.card_Icc]
    _ ≤ T * (2 * H * T) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by change T * (2 * H * T) = 2 * T^2 * H; ring

/-- A shifted prime can be charged to a large active divisor r of
q-1 or q+1. Each r receives at most two charges per cofactor.
The counting assumption is an input, with no distribution conjecture
used in this implication. -/
theorem not_exceptionalMax_of_logWindow_shift_count {M : ℕ} {b : ℝ} {D : Finset ℕ}
    (hM : 200 ≤ M) (hb : 0 < b)
    (hD : ∀ q ∈ D, q.Prime ∧ M < 2*q ∧ q < M ∧
      ∃ r : ℕ, r.Prime ∧ (M : ℝ) / (b * Real.log M) < r ∧ (r ∣ q-1 ∨ r ∣ q+1))
    (hcount : 4 * (b * Real.log M)^3 * (M : ℝ) ^ (b * (1 - Real.exp (-2)) * Real.log 2)
        < D.card) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,hA,hmax⟩
  have hM' : 2 ≤ M := by omega
  let T := b * Real.log M
  let H := (M : ℝ) ^ (b * (1 - Real.exp (-2)) * Real.log 2)
  let shifts := fun r : ℕ => (Icc 1 ⌊T⌋₊).biUnion fun j => ({j*r-1,j*r+1} : Finset ℕ)
  have sub : D ⊆ (logWindowPrimes M b).biUnion shifts := by
    intro q hq
    obtain ⟨hp,half,high,r,hr,hlarge,hd⟩ := hD q hq
    have hmin := Scheme2.five_mul_min_le_two_mul_max hA (hM.trans_eq hmax.symm)
    have hn := neighbors_of_excluded_multiple (j := 1) (C := 1) hA hp (hmax.trans_lt half)
      (by rw [show BThreshold 1 = 1 by decide]; exact hp.one_lt) (by omega) (by omega)
    simp only [one_mul] at hn
    obtain ⟨a,ha,hdiv,hshift⟩ : ∃ a ∈ A, r ∣ a ∧ (q = a-1 ∨ q = a+1) := by
      rcases hd with hd | hd
      · exact ⟨_,hn.1,hd,Or.inr (by omega)⟩
      · exact ⟨_,hn.2,hd,Or.inl (by omega)⟩
    have hmem : r ∈ logWindowPrimes M b := mem_filter.mpr ⟨mem_activePrimesAtMax_iff.mpr
      ⟨hr,A,hA,hmax,a/r,mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hdiv⟩,rfl⟩⟩,hlarge⟩
    have pos : 0 < a := lt_of_lt_of_le (by decide) (hA.two_le _ ha)
    have hlow := Nat.div_pos (Nat.le_of_dvd pos hdiv) hr.pos
    have hhigh := (Nat.div_le_div_right ((A.le_max' _ ha).trans_eq hmax)).trans
      (logWindow_quotient_bound hM' hb hlarge)
    refine mem_biUnion.mpr ⟨r,hmem,mem_biUnion.mpr ⟨a/r,mem_Icc.mpr ⟨hlow,hhigh⟩,?_⟩⟩
    simpa only [Nat.div_mul_cancel hdiv,mem_insert,mem_singleton] using hshift
  have per (r : ℕ) : (shifts r).card ≤ ⌊T⌋₊ * 2 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ Icc 1 ⌊T⌋₊, 2 := by
        refine sum_le_sum fun j _ => ?_
        exact (card_insert_le _ _).trans (by simp)
      _ = _ := by simp [Nat.card_Icc]
  have charge : D.card ≤ (logWindowPrimes M b).card * (⌊T⌋₊ * 2) := by
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := logWindowPrimes M b) (fun r _ => per r))
  have hT : 0 ≤ T := mul_nonneg hb.le
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega)))
  have hH : 0 ≤ H := by unfold H; positivity
  apply hcount.not_ge
  calc
    (D.card : ℝ) ≤ ↑(logWindowPrimes M b).card * (↑⌊T⌋₊ * 2) := by exact_mod_cast charge
    _ ≤ (2 * T^2 * H) * (T * 2) := mul_le_mul (logWindowPrimes_card_le hM' hb)
      (mul_le_mul_of_nonneg_right (Nat.floor_le hT) (by norm_num)) (by positivity) (by positivity)
    _ = _ := by change (2 * T^2 * H) * (T * 2) = 4 * T^3 * H; ring

/-! ## Exclusion by shifts of arbitrary interior multiples -/

/-- The two inequalities involving the minimum are required of each
hypothetical representation, so the conclusion concerns M alone. -/
theorem not_exceptionalMax_of_shifted_multiple {M C L q j r Q : ℕ}
    (hq : q.Prime) (hQ : M < (Q+1)*q) (hB : BThreshold Q < q) (hhigh : j*q < M)
    (hr : r.Prime) (hd : r ∣ j*q-1 ∨ r ∣ j*q+1) (hC : M/r = C)
    (hmin : ∀ A : Finset ℕ, ∀ hA : IsExceptionalSet A, A.max' hA.nonempty = M →
      A.min' hA.nonempty < j*q ∧ (L-1)*r < A.min' hA.nonempty)
    (bad : ∀ S ∈ (Icc L C).powerset.erase (∅ : Finset ℕ), ¬ r ∣ cofactorNumerator C S) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,hA,hM⟩
  obtain ⟨lt,lo⟩ := hmin A hA hM
  have hn := neighbors_of_excluded_multiple hA hq (hM.trans_lt hQ) hB lt
    (hhigh.trans_eq hM.symm)
  obtain ⟨a,ha,hdiv⟩ : ∃ a ∈ A, r ∣ a :=
    hd.elim (fun h => ⟨_,hn.1,h⟩) (fun h => ⟨_,hn.2,h⟩)
  have hne : (cofactorSet A r).Nonempty :=
    ⟨a/r, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,hdiv⟩, rfl⟩⟩
  obtain ⟨mem,dvd⟩ := active_cofactorNumerator hA hM hr hC lo hne
  obtain ⟨S,hS,heq⟩ := mem_image.mp mem
  exact bad S hS (heq.symm ▸ dvd)

/-- Numerical hypotheses using only the common maximum, with no
exceptional-set quantifier in the inputs. -/
theorem not_exceptionalMax_of_shifted_multiple_bounds {M C L q j r Q : ℕ}
    (hM : 200 ≤ M) (hq : q.Prime) (hQ : M < (Q+1)*q) (hB : BThreshold Q < q)
    (hlow : 2*M < 5*(j*q)) (hhigh : j*q < M)
    (hr : r.Prime) (hd : r ∣ j*q-1 ∨ r ∣ j*q+1) (hC : M/r = C)
    (hL : Real.exp 2 * (↑(L-1 : ℕ) : ℝ) ≤ C)
    (bad : ∀ S ∈ (Icc L C).powerset.erase (∅ : Finset ℕ), ¬ r ∣ cofactorNumerator C S) :
    ¬ ExceptionalMax M := by
  refine not_exceptionalMax_of_shifted_multiple hq hQ hB hhigh hr hd hC ?_ bad
  intro A hA hmax
  have h := Scheme2.five_mul_min_le_two_mul_max hA (hM.trans_eq hmax.symm)
  exact ⟨by omega, lower_edge hA hmax hC hL⟩

/-- The full threshold test fails here. All 127 nonempty subsets are
checked by kernel reduction. -/
theorem logWindow_test_151 :
    BThreshold 7 = 1089 ∧
      ∀ S ∈ (Icc 1 7).powerset.erase (∅ : Finset ℕ), ¬ 151 ∣ cofactorNumerator 7 S := by
  decide +kernel

theorem logWindow_excluded_interval :
    ∀ M ∈ Icc 1057 1207, ¬ ExceptionalMax M := by
  intro M h
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  exact not_exceptionalMax_of_shifted_multiple_bounds (C := 7) (L := 1) (Q := 1)
    (q := 907) (j := 1) (r := 151) (by omega) (by norm_num) (by omega)
    (by decide) (by omega) (by omega) (by norm_num) (by decide) (by omega) (by simp)
    logWindow_test_151.2

end Erdos287.Scheme4
