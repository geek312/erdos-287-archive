import Erdos287.Scheme7LogWindowChecker
import Erdos287GapTheory.Combinatorics.Intervals

/-! A row witness depends on an upper endpoint, not on the unknown representation.
The same edge data can therefore exclude a closed interval. -/

namespace Erdos287.Scheme9Paths
open Finset Scheme4

/-- The finite list of primes above M/t dividing at least one reduced numerator. -/
def entropyList (M t : ℕ) : Finset ℕ :=
  ((Icc 1 t).powerset.erase ∅).biUnion fun S =>
    ((∑ j ∈ S, (1 : ℚ) / j).num.natAbs.primeFactors).filter (M / t < ·)

private theorem no_prime_lcm {p t : ℕ} (hp : Nat.Prime p) (ht : t < p) :
    ¬ p ∣ lcmUpTo t := by
  induction t with
  | zero => exact hp.not_dvd_one
  | succ t ih =>
    unfold lcmUpTo
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hp.not_dvd_lcm (ih (by omega)) (fun h => ht.not_ge (Nat.le_of_dvd (by omega) h))

private theorem reduced_dvd {S : Finset ℕ} {t p : ℕ} (hp : Nat.Prime p)
    (ht : t < p) (sub : S ⊆ Icc 1 t) (ne : S.Nonempty)
    (hd : p ∣ cofactorNumerator t S) :
    p ∈ (∑ j ∈ S, (1 : ℚ) / j).num.natAbs.primeFactors := by
  let r : ℚ := ∑ j ∈ S, (1 : ℚ) / j
  have clear : (lcmUpTo t : ℚ) * r = cofactorNumerator t S := by
    unfold r cofactorNumerator
    rw [mul_sum,Nat.cast_sum]
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨l,u⟩ := mem_Icc.mp (sub hj)
    obtain ⟨dvd,_⟩ := dvd_lcmUpTo l u
    rw [Nat.cast_div dvd (by exact_mod_cast (show j ≠ 0 by omega)),mul_one_div]
  have eq : (lcmUpTo t : ℤ) * r.num = (cofactorNumerator t S : ℤ) * (r.den : ℤ) := by
    have e : (lcmUpTo t : ℚ) * r.num = (cofactorNumerator t S : ℚ) * r.den := by
      rw [← clear, mul_assoc, ← Rat.num_div_den r]
      simp
    exact_mod_cast e
  have ab := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at ab
  have hdiv : p ∣ lcmUpTo t * r.num.natAbs := ab.symm ▸ dvd_mul_of_dvd_left hd _
  have pos := (cofactorNumerator_bounds ne sub).1
  have pr : 0 < cofactorNumerator t S * r.den := Nat.mul_pos pos r.den_pos
  rw [← ab] at pr
  exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp hdiv).resolve_left (no_prime_lcm hp ht),
    fun h => by rw [h,mul_zero] at pr; omega⟩

/-- Any activated row whose prime exceeds M/t belongs to the same finite list. -/
theorem entropy_of_hit {A : Finset ℕ} {M t p n : ℕ}
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (sum : (∑ a ∈ A, (1 : ℚ) / a) = 1)
    (ht : 0 < t) (small : t^2 < M) (hp : p.Prime) (large : M/t < p)
    (hn : n ∈ A) (hd : p ∣ n) : p ∈ entropyList M t := by
  have lm := (Nat.div_lt_iff_lt_mul ht).mp large
  have pt : t < p := by
    by_contra! h
    rw [sq] at small
    exact small.not_ge (lm.le.trans (Nat.mul_le_mul_right _ h))
  have ml : M/p ≤ t :=
    ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [mul_comm])).le
  have sub : cofactorSet A p ⊆ Icc 1 t :=
    (cofactorSet_subset bounds hp.pos).trans (Icc_subset_Icc le_rfl ml)
  have ne : (cofactorSet A p).Nonempty :=
    ⟨n/p, mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,hd⟩,rfl⟩⟩
  have div := prime_dvd_cofactorNumerator (fun a ha => (bounds a ha).1) sum hp sub
  exact mem_biUnion.mpr ⟨_, mem_erase.mpr ⟨ne.ne_empty,mem_powerset.mpr sub⟩,
    mem_filter.mpr ⟨reduced_dvd hp pt sub ne div,large⟩⟩

private theorem high_edge {A : Finset ℕ} (h : IsExceptionalSet A) {m : ℕ}
    (lo : (A.max' h.nonempty : ℝ) / Real.exp 1 + 1 ≤ m) :
    A.min' h.nonempty ≤ m := by
  have a := (Scheme3.min_transcendental_sandwich h).2
  have z := (lt_div_iff₀' (Real.exp_pos 1)).mpr a
  exact_mod_cast (show (A.min' h.nonempty : ℝ) ≤ m by linarith)

theorem entropy_excludes {M t p q m : ℕ} (ht : 0 < t) (small : t^2 < M)
    (hp : p.Prime) (hq : q.Prime) (lp : M/t < p) (lq : M/t < q)
    (ep : p ∉ entropyList M t) (eq : q ∉ entropyList M t)
    (lo : (M : ℝ)/Real.exp 1 + 1 ≤ m) (hi : m < M)
    (divp : p ∣ m) (divq : q ∣ m+1) : ¬ ExceptionalMax M := by
  rintro ⟨A,h,rfl⟩
  have bounds : ∀ a ∈ A, 0 < a ∧ a ≤ A.max' h.nonempty :=
    fun a ha => ⟨lt_of_lt_of_le (by decide) (h.two_le _ ha), A.le_max' _ ha⟩
  rcases h.gap_le_two _ (high_edge h lo) hi with a | b
  · exact ep (entropy_of_hit bounds h.sum_inv_eq_one ht small hp lp a divp)
  · exact eq (entropy_of_hit bounds h.sum_inv_eq_one ht small hq lq b divq)

/-- No admissible row may contain both marked cofactors. With i = j this
is the endpoint test. The prime divisibility test is exact also when p ≤ M/p. -/
def RowForbids (U p i j : ℕ) : Prop :=
  ∀ S ∈ (Icc 1 (U/p)).powerset, i ∈ S → j ∈ S → ¬ p ∣ cofactorNumerator (U/p) S

instance (U p i j : ℕ) : Decidable (RowForbids U p i j) := by
  unfold RowForbids
  infer_instance

theorem row_excludes {A : Finset ℕ} {U p i j : ℕ}
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ U) (sum : (∑ a ∈ A, (1 : ℚ)/a) = 1)
    (hp : p.Prime) (forbid : RowForbids U p i j)
    (hit : i * p ∈ A) : j * p ∉ A := by
  intro hj
  have sub := cofactorSet_subset bounds hp.pos
  exact forbid _ (mem_powerset.mpr sub)
    ((mem_cofactorSet hp.pos).mpr hit) ((mem_cofactorSet hp.pos).mpr hj)
    (prime_dvd_cofactorNumerator (fun a ha => (bounds a ha).1) sum hp sub)

def Connects (m x y : ℕ) : Prop :=
  x = m ∧ y = m+1 ∨ y = m ∧ x = m+1

/-- If every listed edge has a hit, the marked first multiple is absent. -/
inductive BlockedPath (U : ℕ) : List ℕ → Finset ℕ → ℕ → Prop
  | terminal {p j : ℕ} (hp : p.Prime) (last : RowForbids U p j j) :
      BlockedPath U [p] ∅ (j*p)
  | prepend {ps E x m p i j} (hp : p.Prime) (incompat : RowForbids U p i j)
      (link : Connects m (i*p) x) (tail : BlockedPath U ps E x) :
      BlockedPath U (p::ps) (insert m E) (j*p)

/-- E records the lower endpoints of the edges. Primes can be reused across paths. -/
inductive IsPrimePropagationWitness (U : ℕ) : List ℕ → Finset ℕ → Prop
  | close {ps E x m p i} (hp : p.Prime) (first : RowForbids U p i i)
      (link : Connects m (i*p) x) (tail : BlockedPath U ps E x) :
      IsPrimePropagationWitness U (p::ps) (insert m E)

private theorem connected_hit {A : Finset ℕ} {m x y : ℕ} (link : Connects m x y)
    (hit : m ∈ A ∨ m+1 ∈ A) (no : y ∉ A) : x ∈ A := by
  rcases link with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hit.resolve_right no
  · exact hit.resolve_left no

theorem blocked_absent {A : Finset ℕ} {U : ℕ} {ps E x}
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ U) (sum : (∑ a ∈ A, (1 : ℚ)/a) = 1)
    (path : BlockedPath U ps E x)
    (cover : ∀ m ∈ E, m ∈ A ∨ m+1 ∈ A) : x ∉ A := by
  induction path with
  | terminal hp last => exact fun h => row_excludes bounds sum hp last h h
  | prepend hp incompat link tail ih =>
    exact row_excludes bounds sum hp incompat
      (connected_hit link (cover _ (mem_insert_self ..))
        (ih (fun m hm => cover m (mem_insert_of_mem hm))))

theorem uncovered_edge {A : Finset ℕ} {U : ℕ} {ps E}
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ U) (sum : (∑ a ∈ A, (1 : ℚ)/a) = 1)
    (path : IsPrimePropagationWitness U ps E) : ∃ m ∈ E, m ∉ A ∧ m+1 ∉ A := by
  by_contra! cover
  have cov : ∀ m ∈ E, m ∈ A ∨ m+1 ∈ A :=
    fun m hm => or_iff_not_imp_left.mpr (cover _ hm)
  cases path with
  | close hp first link tail =>
    have no := blocked_absent bounds sum tail (fun m hm => cov m (mem_insert_of_mem hm))
    have hit := connected_hit link (cov _ (mem_insert_self ..)) no
    exact row_excludes bounds sum hp first hit hit

theorem path_excludes_interval {L U M : ℕ} {ps E}
    (path : IsPrimePropagationWitness U ps E)
    (window : ∀ m ∈ E, (U : ℝ)/Real.exp 1 + 1 ≤ m ∧ m < L)
    (lo : L ≤ M) (hi : M ≤ U) : ¬ ExceptionalMax M := by
  rintro ⟨A,h,rfl⟩
  have b : ∀ a ∈ A, 0 < a ∧ a ≤ U :=
    fun a ha => ⟨lt_of_lt_of_le (by decide) (h.two_le _ ha), (A.le_max' _ ha).trans hi⟩
  obtain ⟨m,hm,absent,absent'⟩ := uncovered_edge b h.sum_inv_eq_one path
  obtain ⟨bot,top⟩ := window m hm
  have lower : (A.max' h.nonempty : ℝ) / Real.exp 1+1 ≤ m :=
    le_trans (add_le_add_left (div_le_div_of_nonneg_right
      (by exact_mod_cast hi) (Real.exp_pos _).le) _) bot
  exact absent' ((h.gap_le_two _ (high_edge h lower) (top.trans_le lo)).resolve_left absent)

def Z (A : Finset ℕ) (ha : A.Nonempty) : ℕ :=
  ((Ico (A.min' ha) (A.max' ha)).filter (fun m => m ∉ A ∧ m+1 ∉ A)).card

/-- Distinct uncovered edges can be charged to pairwise edge-disjoint paths. -/
theorem disjoint_paths_le_Z {A : Finset ℕ} (ha : A.Nonempty) {k : ℕ}
    (pos : ∀ a ∈ A, 0 < a) (sum : (∑ a ∈ A, (1 : ℚ)/a) = 1)
    (P : Fin k → List ℕ) (E : Fin k → Finset ℕ)
    (paths : ∀ i, IsPrimePropagationWitness (A.max' ha) (P i) (E i))
    (inside : ∀ i, E i ⊆ Ico (A.min' ha) (A.max' ha))
    (disjoint : ∀ i j, i ≠ j → Disjoint (E i) (E j)) : k ≤ Z A ha := by
  have hit := fun i => uncovered_edge (fun a h => ⟨pos _ h,A.le_max' _ h⟩) sum (paths i)
  choose f hf hg using hit
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (disjoint i j ne) (hf i) (eq.symm ▸ hf j)
  rw [← Fintype.card_fin k, ← Finset.card_univ, ← card_image_of_injective _ inj]
  exact card_le_card (fun m hm => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨inside i (hf i),hg i⟩)

set_option maxRecDepth 24000 in
theorem example_path : IsPrimePropagationWitness 609 [367,61,71,89] {366,426,355} := by
  apply IsPrimePropagationWitness.close (p:=367) (i:=1) (x:=6*61) (by decide)
    (by decide +kernel) (Or.inr ⟨rfl,rfl⟩)
  apply BlockedPath.prepend (p:=61) (i:=7) (j:=6) (x:=6*71) (by decide)
    (by decide +kernel) (Or.inr ⟨rfl,rfl⟩)
  apply BlockedPath.prepend (E:=∅) (p:=71) (i:=5) (j:=6) (x:=4*89) (by decide)
    (by decide +kernel) (Or.inl ⟨rfl,rfl⟩)
  exact BlockedPath.terminal (p:=89) (j:=4) (by decide) (by decide +kernel)

theorem example_427_609 {M : ℕ} (lo : 427 ≤ M) (hi : M ≤ 609) : ¬ ExceptionalMax M := by
  refine path_excludes_interval example_path ?_ lo hi
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  have low : 355 ≤ m := by omega
  have r : (355:ℝ) ≤ m := by exact_mod_cast low
  constructor
  · have z := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 609)
        (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]))
    norm_num at z
    linarith
  · omega


/-- An exhibit for an individually possible cofactor on every M in [L,U].
The inequalities use the stricter row M/8 < pj ≤ M. -/
def feasibleThroughout (L U p i : ℕ) : Prop :=
  ∃ S : Finset ℕ, i ∈ S ∧ S ⊆ Icc (U/(8*p)+1) (L/p) ∧
    p ∣ cofactorNumerator (U/p) S

theorem example_internal_rows :
    feasibleThroughout 568 609 61 6 ∧ feasibleThroughout 568 609 61 7 ∧
    feasibleThroughout 568 609 71 6 ∧ feasibleThroughout 568 609 71 5 := by
  refine ⟨⟨{3,4,5,6,8,9},?_⟩,⟨{3,4,7},?_⟩,⟨{2,3,6,7,8},?_⟩,⟨{3,5,7},?_⟩⟩ <;>
    decide +kernel

private theorem row_of_residual {U p i j : ℕ}
    (test : ∀ S ∈ (((Icc 1 (U/p)).erase i).erase j).powerset,
      ¬ p ∣ cofactorNumerator (U/p) (insert i (insert j S))) : RowForbids U p i j := by
  intro S hs hi hj
  have sub : (S.erase i).erase j ⊆ ((Icc 1 (U/p)).erase i).erase j :=
    erase_subset_erase _ (erase_subset_erase _ (mem_powerset.mp hs))
  have eq : insert i (insert j ((S.erase i).erase j)) = S := by
    ext k
    simp only [mem_insert,mem_erase]
    grind
  have h := test _ (mem_powerset.mpr sub)
  rwa [eq] at h

set_option maxRecDepth 48000 in
private theorem row7159 : RowForbids 100000 7159 12 6 := by
  apply row_of_residual
  decide +kernel

/-- Both incoming and outgoing sites are possible separately on this subinterval.
Their coexistence is ruled out even after enlarging to cofactors 1 through 13. -/
theorem high_internal_row :
    feasibleThroughout 93067 100000 7159 6 ∧
    feasibleThroughout 93067 100000 7159 12 ∧ RowForbids 100000 7159 12 6 := by
  refine ⟨⟨{2,4,5,6,8,9,10,13},?_⟩,⟨{2,3,5,8,9,10,12,13},?_⟩,row7159⟩ <;> decide +kernel

theorem high_path : IsPrimePropagationWitness 100000 [42953,7159,85909] {42953,85908} := by
  apply IsPrimePropagationWitness.close (m:=42953) (p:=42953) (i:=1) (x:=6*7159) (by norm_num)
    (by decide +kernel) (by norm_num [Connects])
  apply BlockedPath.prepend (m:=85908) (E:=∅) (p:=7159) (i:=12) (j:=6) (x:=1*85909) (by norm_num)
    row7159 (by norm_num [Connects])
  exact BlockedPath.terminal (p:=85909) (j:=1) (by norm_num) (by decide +kernel)

theorem example_85909_100000 {M : ℕ} (lo : 85909 ≤ M) (hi : M ≤ 100000) :
    ¬ ExceptionalMax M := by
  refine path_excludes_interval high_path ?_ lo hi
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  have r : (42953:ℝ) ≤ m := by exact_mod_cast (show 42953 ≤ m by omega)
  constructor
  · have z := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 100000)
        (by norm_num : (0:ℝ)<5/2) (show (5/2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
    norm_num at z
    linarith
  · omega

/-- The high-edge criterion makes the containment hypothesis on disjoint
paths independent of the particular representation A. -/
theorem disjoint_high_paths_le_Z {A : Finset ℕ} (ha : A.Nonempty) {k : ℕ}
    (pos : ∀ a ∈ A, 1 < a) (sum : (∑ a ∈ A, (1 : ℚ)/a) = 1)
    (P : Fin k → List ℕ) (E : Fin k → Finset ℕ)
    (paths : ∀ i, IsPrimePropagationWitness (A.max' ha) (P i) (E i))
    (inside : ∀ i, ∀ m ∈ E i, (A.max' ha : ℝ)/Real.exp 1 + 1 ≤ m ∧ m < A.max' ha)
    (disjoint : ∀ i j, i ≠ j → Disjoint (E i) (E j)) : k ≤ Z A ha := by
  refine disjoint_paths_le_Z ha (fun a h => lt_trans zero_lt_one (pos a h))
    sum P E paths ?_ disjoint
  have sumR : (∑ n ∈ A, (n:ℝ)⁻¹) = 1 := by
    have h := congrArg (fun r : ℚ => (r:ℝ)) sum
    simpa [one_div] using h
  have low := Erdos287GapTheory.lower_endpoint_le_div_exp_add_one
    (pos _ (A.min'_mem ha)) (A.le_max' _ (A.min'_mem ha))
    (fun a h => ⟨A.min'_le _ h,A.le_max' _ h⟩) sumR
  intro i m hm
  obtain ⟨l,h⟩ := inside i m hm
  exact mem_Ico.mpr ⟨by exact_mod_cast low.trans l, h⟩
/-- A site with a prime factor strictly larger than M/t. Equivalently its
largest prime factor exceeds M/t, for 1 ≤ n ≤ M. -/
def LargeSite (M t n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ M/t < p ∧ p ∣ n

/-- D_t(M) counts left endpoints, not prime labels or ordered factorizations. -/
noncomputable def doubleSites (M t : ℕ) : Finset ℕ := by
  classical
  exact (Ico 1 M).filter (fun m => (M:ℝ)/Real.exp 1+1 ≤ m ∧
    LargeSite M t m ∧ LargeSite M t (m+1))

/-- Strict inequality in the definition of a large prime leaves at most t−1
possible positive cofactors on every exceptional row. -/
def listedSites (M t : ℕ) : Finset ℕ :=
  (entropyList M t ×ˢ Ico 1 t).image (fun z => z.2 * z.1)

private theorem listed_of_large_hit {A : Finset ℕ} {M t n : ℕ}
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (sum : (∑ a ∈ A, (1:ℚ)/a) = 1)
    (ht : 0 < t) (small : t^2 < M) (hit : n ∈ A) (site : LargeSite M t n) :
    n ∈ listedSites M t := by
  obtain ⟨p,hp,hl,hd⟩ := site
  have ent := entropy_of_hit bounds sum ht small hp hl hit hd
  obtain ⟨pos,le⟩ := bounds n hit
  have hq : n / p < t := by
    apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    rw [mul_comm]
    exact le.trans_lt ((Nat.div_lt_iff_lt_mul ht).mp hl)
  have hpos := Nat.div_pos (Nat.le_of_dvd pos hd) hp.pos
  exact mem_image.mpr ⟨(p,n/p),mem_product.mpr ⟨ent,mem_Ico.mpr ⟨hpos,hq⟩⟩,
    Nat.div_mul_cancel hd⟩

/-- Exact finite lower bound for the number of consecutive omissions in any
representation of one, without the gap condition. Each listed multiple
can contaminate at most the two pairs incident to that multiple. -/
theorem double_sites_le_Z_add_entropy {A : Finset ℕ} (ha : A.Nonempty) {M t : ℕ}
    (pos : ∀ a ∈ A, 1 < a) (sum : (∑ a ∈ A, (1:ℚ)/a) = 1)
    (maxeq : A.max' ha = M) (ht : 0 < t) (small : t^2 < M) :
    (doubleSites M t).card ≤ Z A ha + 2 * (t-1) * (entropyList M t).card := by
  classical
  subst M
  let M := A.max' ha
  let B := listedSites M t
  let H := (Ico (A.min' ha) M).filter fun m => m ∉ A ∧ m+1 ∉ A
  have b : ∀ a ∈ A, 0 < a ∧ a ≤ M :=
    fun a h => ⟨lt_trans zero_lt_one (pos a h), A.le_max' _ h⟩
  have sumR : (∑ n ∈ A, (n:ℝ)⁻¹) = 1 := by
    have h := congrArg (fun r : ℚ => (r:ℝ)) sum
    simpa [one_div] using h
  have low := Erdos287GapTheory.lower_endpoint_le_div_exp_add_one
    (pos _ (A.min'_mem ha)) (A.le_max' _ (A.min'_mem ha))
    (fun a h => ⟨A.min'_le _ h,A.le_max' _ h⟩) sumR
  have sub : doubleSites M t ⊆ H ∪ (B ∪ B.image (·-1)) := by
    intro m hm
    obtain ⟨band,cut,p,q⟩ := mem_filter.mp hm
    by_cases x : m ∈ A
    · exact mem_union_right _ (mem_union_left _ (listed_of_large_hit b sum ht small x p))
    by_cases y : m+1 ∈ A
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨m+1,listed_of_large_hit b sum ht small y q,by simp⟩))
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨by exact_mod_cast low.trans cut,(mem_Ico.mp band).2⟩,x,y⟩)
  have cb : B.card ≤ (entropyList M t).card * (t-1) := by
    unfold B listedSites
    exact card_image_le.trans (by rw [card_product,Nat.card_Ico])
  calc
    _ ≤ H.card + (B ∪ B.image (·-1)).card :=
      (card_le_card sub).trans (card_union_le _ _)
    _ ≤ H.card + (B.card + B.card) := Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _
    _ ≤ H.card + 2 * (t-1) * (entropyList M t).card := by
      rw [show 2 * (t-1) * (entropyList M t).card =
        (entropyList M t).card * (t-1) + (entropyList M t).card * (t-1) by ring]
      exact Nat.add_le_add_left (Nat.add_le_add cb cb) _

theorem excess_double_sites_excludes {M t : ℕ} (ht : 0 < t) (small : t^2 < M)
    (many : 2 * (t-1) * (entropyList M t).card < (doubleSites M t).card) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,h,rfl⟩
  have miss : Z A h.nonempty = 0 := by
    rw [Z,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro m hm
    obtain ⟨bound,x,y⟩ := mem_filter.mp hm
    obtain ⟨l,u⟩ := mem_Ico.mp bound
    exact y ((h.gap_le_two m l u).resolve_left x)
  have hh := double_sites_le_Z_add_entropy h.nonempty h.two_le h.sum_inv_eq_one rfl ht small
  rw [miss,zero_add] at hh
  exact many.not_ge hh

end Erdos287.Scheme9Paths
