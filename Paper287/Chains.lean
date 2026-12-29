import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Factorization of the finite hard-core partition function

Proposition 4.1(i). We enumerate omitted sites, split off the frozen omissions,
and identify the connected components of the remaining path by their first
sites. Weights are arbitrary elements of a commutative semiring.
-/

namespace Paper287.Chains
open Finset Matrix

variable {R : Type*} [CommSemiring R]

/-- Independent sets in the subgraph induced by the sites S. -/
def deletions (S : Finset ℕ) : Finset (Finset ℕ) :=
  S.powerset.filter (fun D => ∀ n ∈ D, n + 1 ∉ D)

theorem mem_deletions {D S : Finset ℕ} :
    D ∈ deletions S ↔ D ⊆ S ∧ ∀ n ∈ D, n + 1 ∉ D := by
  simp only [deletions, mem_filter, mem_powerset]

private theorem restrict {A D S T : Finset ℕ} (h : D ∈ deletions S)
    (ha : A ⊆ D) (ht : A ⊆ T) : A ∈ deletions T :=
  mem_deletions.mpr ⟨ht, fun n hn hn' => (mem_deletions.mp h).2 n (ha hn) (ha hn')⟩

def Z (u : ℕ → R) (S : Finset ℕ) : R :=
  ∑ D ∈ deletions S, ∏ n ∈ D, u n

@[simp] theorem Z_empty (u : ℕ → R) : Z u ∅ = 1 := by
  have he : deletions ∅ = {∅} := by
    ext D
    simp [mem_deletions]
    intro h
    simp [h]
  simp [Z, he]

/-- Either the first site is occupied or it is omitted and its neighbour forced. -/
theorem Z_step (u : ℕ → R) {a b : ℕ} (hab : a < b) :
    Z u (Ico a b) = Z u (Ico (a+1) b) + u a * Z u (Ico (a+2) b) := by
  have skip : (deletions (Ico a b)).filter (fun D => a ∉ D) =
      deletions (Ico (a+1) b) := by
    ext D
    rw [mem_filter, mem_deletions, mem_deletions]
    constructor
    · rintro ⟨⟨sub,iso⟩,no⟩
      refine ⟨fun n hn => ?_,iso⟩
      have ne : n ≠ a := fun e => no (e ▸ hn)
      have := mem_Ico.mp (sub hn)
      exact mem_Ico.mpr (by omega)
    · rintro ⟨sub,iso⟩
      refine ⟨⟨fun n hn => ?_,iso⟩, fun ha => ?_⟩
      · have := mem_Ico.mp (sub hn)
        exact mem_Ico.mpr (by omega)
      · have := mem_Ico.mp (sub ha)
        omega
  have avoid (D : Finset ℕ) (h : D ∈ deletions (Ico (a+2) b)) :
      ∀ n ∈ D, a+2 ≤ n := fun n hn => (mem_Ico.mp ((mem_deletions.mp h).1 hn)).1
  unfold Z
  rw [← sum_filter_add_sum_filter_not (deletions (Ico a b)) (fun D => a ∈ D),
      skip, add_comm, mul_sum]
  congr 1
  symm
  refine sum_bij' (fun D _ => insert a D) (fun E _ => E.erase a) ?_ ?_ ?_ ?_ ?_
  · intro D h
    obtain ⟨sub,iso⟩ := mem_deletions.mp h
    refine mem_filter.mpr ⟨mem_deletions.mpr ⟨?_,?_⟩, mem_insert_self _ _⟩
    · intro n hn
      rcases mem_insert.mp hn with rfl | hd
      · exact mem_Ico.mpr ⟨le_rfl,hab⟩
      have := mem_Ico.mp (sub hd)
      exact mem_Ico.mpr (by omega)
    · intro n hn hm
      rcases mem_insert.mp hn with rfl | hd
      · rcases mem_insert.mp hm with bad | hd'
        · omega
        · have := avoid _ h _ hd'
          omega
      rcases mem_insert.mp hm with bad | hd'
      · have := avoid _ h _ hd
        omega
      exact iso n hd hd'
  · intro E h
    obtain ⟨he,ha⟩ := mem_filter.mp h
    obtain ⟨sub,iso⟩ := mem_deletions.mp he
    apply restrict he (erase_subset _ _)
    intro n hn
    obtain ⟨ne,hm⟩ := mem_erase.mp hn
    have ne' : n ≠ a + 1 := fun e => iso a ha (e ▸ hm)
    have := mem_Ico.mp (sub hm)
    exact mem_Ico.mpr (by omega)
  · exact fun D h => erase_insert (fun hd => by have := avoid _ h _ hd; omega)
  · exact fun E h => insert_erase (mem_filter.mp h).2
  · exact fun D h => (prod_insert (f := u) (a := a)
      (show a ∉ D from fun hd => by have := avoid _ h _ hd; omega)).symm

/-- Factors are ordered by increasing denominator, with occupied state first. -/
def transfer (u : ℕ → R) (a k : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  ((List.range' a k).map fun n => !![1, u n; 1, 0]).prod

theorem transfer_vec (u : ℕ → R) (a k : ℕ) :
    transfer u a k *ᵥ ![1,1] = ![Z u (Ico a (a+k)), Z u (Ico (a+1) (a+k))] := by
  induction k generalizing a with
  | zero =>
    simp [transfer]
  | succ k ih =>
    have step : transfer u a (k+1) = !![1, u a; 1, 0] * transfer u (a+1) k := by
      simp only [transfer, List.range'_succ, List.map_cons, List.prod_cons]
    rw [step, ← mulVec_mulVec, ih, show a+1+k = a+(k+1) by omega,
        Z_step u (show a < a+(k+1) by omega)]
    simp only [cons_mulVec, cons_dotProduct_cons]
    simp

theorem transfer_interval (u : ℕ → R) {a b : ℕ} (hab : a ≤ b) :
    Z u (Ico a b) = ![1,0] ⬝ᵥ (transfer u a (b-a) *ᵥ ![1,1]) := by
  rw [transfer_vec, Nat.add_sub_of_le hab]
  simp

/-- No site in one set is equal or adjacent to a site in the other. -/
def Separated (S T : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, x + 1 < y ∨ y + 1 < x

private theorem Separated.disjoint {S T : Finset ℕ} (h : Separated S T) : Disjoint S T := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  have := h x hx x hx'
  omega

private theorem Separated.mono {S T D E : Finset ℕ} (h : Separated S T)
    (hd : D ⊆ S) (he : E ⊆ T) : Separated D E :=
  fun x hx y hy => h x (hd hx) y (he hy)

private theorem merge {S T D E : Finset ℕ} (h : Separated S T)
    (hd : D ∈ deletions S) (he : E ∈ deletions T) : D ∪ E ∈ deletions (S ∪ T) := by
  obtain ⟨ds,di⟩ := mem_deletions.mp hd
  obtain ⟨et,ei⟩ := mem_deletions.mp he
  refine mem_deletions.mpr ⟨union_subset_union ds et, ?_⟩
  intro n hn hm
  rcases mem_union.mp hn with hn | hn <;> rcases mem_union.mp hm with hm | hm
  · exact di n hn hm
  · have := h _ (ds hn) _ (et hm)
    omega
  · have := h _ (ds hm) _ (et hn)
    omega
  · exact ei n hn hm

theorem Z_union (u : ℕ → R) {S T : Finset ℕ} (h : Separated S T) :
    Z u (S ∪ T) = Z u S * Z u T := by
  unfold Z
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_bij' (fun x _ => x.1 ∪ x.2) (fun W _ => (W ∩ S, W ∩ T)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact merge h (mem_product.mp hx).1 (mem_product.mp hx).2
  · intro W hw
    exact mem_product.mpr
      ⟨restrict hw inter_subset_left inter_subset_right, restrict hw inter_subset_left inter_subset_right⟩
  · rintro ⟨D,E⟩ hx
    have ds : D ⊆ S := (mem_deletions.mp (mem_product.mp hx).1).1
    have et : E ⊆ T := (mem_deletions.mp (mem_product.mp hx).2).1
    have sep := disjoint_left.mp h.disjoint
    apply Prod.ext <;> ext n <;> simp only [mem_inter, mem_union]
    · exact ⟨fun h' => h'.1.resolve_right (fun a => sep h'.2 (et a)),fun a => ⟨Or.inl a,ds a⟩⟩
    · exact ⟨fun h' => h'.1.resolve_left (fun a => sep (ds a) h'.2),fun a => ⟨Or.inr a,et a⟩⟩
  · intro W hw
    ext n
    have sub := (mem_deletions.mp hw).1
    simp only [mem_union, mem_inter]
    refine ⟨fun h' => h'.elim And.left And.left, fun hn => ?_⟩
    exact (mem_union.mp (sub hn)).imp (fun hs => ⟨hn,hs⟩) (fun ht => ⟨hn,ht⟩)
  · intro x hx
    exact (prod_union (f := u) (h.mono (mem_deletions.mp (mem_product.mp hx).1).1
      (mem_deletions.mp (mem_product.mp hx).2).1).disjoint).symm

/-- Each maximal free interval has exactly one such start, including a possible zero. -/
def starts (S : Finset ℕ) : Finset ℕ := S.filter (fun a => ∀ n ∈ S, n + 1 ≠ a)

private theorem missing (S : Finset ℕ) (a : ℕ) : ∃ b, a ≤ b ∧ b ∉ S := by
  refine ⟨a + S.sup id + 1, by omega, fun hb => ?_⟩
  have : a + S.sup id + 1 ≤ S.sup id := le_sup (f := id) hb
  omega

/-- Exclusive right endpoint of the run beginning at a. -/
def stop (S : Finset ℕ) (a : ℕ) : ℕ := Nat.find (missing S a)

def run (S : Finset ℕ) (a : ℕ) : Finset ℕ := Ico a (stop S a)

private theorem stop_spec (S : Finset ℕ) (a : ℕ) :
    a ≤ stop S a ∧ stop S a ∉ S := Nat.find_spec (missing S a)

theorem run_subset (S : Finset ℕ) (a : ℕ) : run S a ⊆ S := by
  intro n hn
  obtain ⟨a₀,b₀⟩ := mem_Ico.mp hn
  exact by_contra fun h => Nat.find_min (missing S a) b₀ ⟨a₀,h⟩

private theorem start_lt_stop {S : Finset ℕ} {n : ℕ} (hn : n ∈ S) : n < stop S n :=
  lt_of_le_of_ne (stop_spec S n).1 (fun e => (stop_spec S n).2 (e ▸ hn))

private theorem stop_lt_start {S : Finset ℕ} {a b : ℕ} (hb : b ∈ starts S)
    (hab : a < b) : stop S a < b := by
  obtain ⟨hs,left⟩ := mem_filter.mp hb
  by_contra! bad
  have h : b - 1 ∈ run S a := mem_Ico.mpr (by omega)
  exact left _ (run_subset S a h) (by omega)

theorem runs_separated {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ starts S) (hb : b ∈ starts S) (hne : a ≠ b) :
    Separated (run S a) (run S b) := by
  intro x hx y hy
  have h₁ := mem_Ico.mp hx
  have h₂ := mem_Ico.mp hy
  rcases lt_or_gt_of_ne hne with h | h
  · have := stop_lt_start hb h
    omega
  · have := stop_lt_start ha h
    omega

theorem runs_cover (S : Finset ℕ) : (starts S).biUnion (run S) = S := by
  ext n
  rw [mem_biUnion]
  refine ⟨fun ⟨a,_,h⟩ => run_subset S a h,?_⟩
  induction n with
  | zero =>
    intro hn
    exact ⟨0, mem_filter.mpr ⟨hn,fun a _ => Nat.succ_ne_zero a⟩,
      mem_Ico.mpr ⟨le_rfl,start_lt_stop hn⟩⟩
  | succ n ih =>
    intro hn
    by_cases hp : n ∈ S
    · obtain ⟨a,ha,h⟩ := ih hp
      have hm := mem_Ico.mp h
      have ne : n + 1 ≠ stop S a := fun e => (stop_spec S a).2 (e ▸ hn)
      exact ⟨a,ha,mem_Ico.mpr (by omega)⟩
    · refine ⟨n+1, mem_filter.mpr ⟨hn,?_⟩,mem_Ico.mpr ⟨le_rfl,start_lt_stop hn⟩⟩
      intro m hm e
      exact hp ((Nat.succ.inj e) ▸ hm)

/-- The product uses the actual maximal runs, without assuming a partition as input. -/
theorem Z_runs (u : ℕ → R) (S : Finset ℕ) :
    Z u S = ∏ a ∈ starts S, ![1,0] ⬝ᵥ (transfer u a (stop S a - a) *ᵥ ![1,1]) := by
  have aux (T : Finset ℕ) (sub : T ⊆ starts S) :
      Z u (T.biUnion (run S)) =
        ∏ a ∈ T, ![1,0] ⬝ᵥ (transfer u a (stop S a - a) *ᵥ ![1,1]) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have hsub : T ⊆ starts S := fun _ h => sub (mem_insert_of_mem h)
      have head := sub (mem_insert_self a T)
      have sep : Separated (run S a) (T.biUnion (run S)) := by
        intro x hx y hy
        obtain ⟨b,hb,hy'⟩ := mem_biUnion.mp hy
        exact runs_separated head (hsub hb) (fun e => ha (e.symm ▸ hb)) x hx y hy'
      rw [biUnion_insert, Z_union u sep, ih hsub, prod_insert ha]
      exact congrArg (· * _) (transfer_interval u (stop_spec S a).1)
  simpa only [runs_cover] using aux (starts S) (Subset.rfl)

/-- Frozen sites F have prescribed omissions B. A indexes the occupied sites. -/
def admissible (I F B : Finset ℕ) : Finset (Finset ℕ) :=
  I.powerset.filter (fun A => (I \ A) ∩ F = B ∧ I \ A ∈ deletions I)

/-- In the paper's interval these are precisely the allowed endpoint and gap constraints. -/
theorem mem_admissible {L M : ℕ} {F B A : Finset ℕ} (hF : F ⊆ Ioc L M)
    (hB : B ⊆ F) (hf : L+1 ∈ F) (hg : M ∈ F) (hl : L+1 ∉ B) (hr : M ∉ B) :
    A ∈ admissible (Ioc L M) F B ↔
    A ⊆ Ioc L M ∧ Disjoint B A ∧ F \ B ⊆ A ∧ L+1 ∈ A ∧ M ∈ A ∧
      ∀ n, L+1 ≤ n → n < M → n ∈ A ∨ n+1 ∈ A := by
  rw [admissible, mem_filter, mem_powerset, mem_deletions]
  constructor
  · rintro ⟨ha,eq,_,iso⟩
    have kept : F \ B ⊆ A := by
      intro n hn
      obtain ⟨hn',hb⟩ := mem_sdiff.mp hn
      by_contra no
      apply hb
      rw [← eq]
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hF hn',no⟩,hn'⟩
    refine ⟨ha,disjoint_left.mpr ?_,kept,kept (mem_sdiff.mpr ⟨hf,hl⟩),
      kept (mem_sdiff.mpr ⟨hg,hr⟩),?_⟩
    · intro n hb
      rw [← eq] at hb
      exact (mem_sdiff.mp (mem_inter.mp hb).1).2
    · intro n hn hm
      by_cases h : n ∈ A
      · exact Or.inl h
      right
      by_contra no
      exact iso n (mem_sdiff.mpr ⟨mem_Ioc.mpr (by omega),h⟩)
        (mem_sdiff.mpr ⟨mem_Ioc.mpr (by omega),no⟩)
  · rintro ⟨ha,dis,kept,_,_,gap⟩
    refine ⟨ha,?_,sdiff_subset,?_⟩
    · ext n
      rw [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨_,no⟩,hf'⟩
        by_contra hb
        exact no (kept (mem_sdiff.mpr ⟨hf',hb⟩))
      · exact fun hb => ⟨⟨hF (hB hb),disjoint_left.mp dis hb⟩,hB hb⟩
    · intro n hn hm
      obtain ⟨hn',ha'⟩ := mem_sdiff.mp hn
      obtain ⟨hm',ha''⟩ := mem_sdiff.mp hm
      have := mem_Ioc.mp hn'
      have hm₀ := mem_Ioc.mp hm'
      exact ha'' ((gap n (by omega) (by omega)).resolve_left ha')

private theorem union_free {I F B D : Finset ℕ} (hB : B ⊆ F) (hd : D ⊆ I \ F) :
    (B ∪ D) ∩ F = B ∧ (B ∪ D) \ F = D := by
  constructor
  · ext n
    rw [mem_inter, mem_union]
    exact ⟨fun h => h.1.resolve_right (fun a => (mem_sdiff.mp (hd a)).2 h.2),
      fun h => ⟨Or.inl h,hB h⟩⟩
  · ext n
    rw [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_left (fun a => h.2 (hB a)),
      fun h => ⟨Or.inr h,(mem_sdiff.mp (hd h)).2⟩⟩

/-- Removing compulsory sites contributes their monomial. The inverse map
recovers free deletions from any allowed occupied set by discarding F. -/
theorem frozen_factor (u : ℕ → R) {I F B : Finset ℕ}
    (hF : F ⊆ I) (hB : B ⊆ F) (iso : ∀ n ∈ B, n+1 ∉ B)
    (sep : Separated B (I \ F)) :
    (∑ A ∈ admissible I F B, ∏ n ∈ I \ A, u n) =
      (∏ n ∈ B, u n) * Z u (I \ F) := by
  have sub (D : Finset ℕ) (hd : D ∈ deletions (I \ F)) : B ∪ D ⊆ I :=
    union_subset (Subset.trans hB hF) (Subset.trans (mem_deletions.mp hd).1 sdiff_subset)
  have hbb : B ∈ deletions B := mem_deletions.mpr ⟨Subset.rfl,iso⟩
  symm
  unfold Z
  rw [mul_sum]
  refine sum_bij' (fun D _ => I \ (B ∪ D)) (fun A _ => (I \ A) \ F) ?_ ?_ ?_ ?_ ?_
  · intro D hd
    rw [admissible, mem_filter, mem_powerset, Finset.sdiff_sdiff_eq_self (sub D hd)]
    exact ⟨sdiff_subset,(union_free hB (mem_deletions.mp hd).1).1,
      restrict (merge sep hbb hd) Subset.rfl (sub D hd)⟩
  · intro A ha
    have h := (mem_filter.mp ha).2.2
    apply restrict h sdiff_subset
    intro n hn
    obtain ⟨hn',hf⟩ := mem_sdiff.mp hn
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hn').1,hf⟩
  · intro D hd
    rw [Finset.sdiff_sdiff_eq_self (sub D hd)]
    exact (union_free hB (mem_deletions.mp hd).1).2
  · intro A ha
    obtain ⟨ha',eq,_⟩ := mem_filter.mp ha
    rw [← eq, union_comm, sdiff_union_inter, Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha')]
  · intro D hd
    rw [Finset.sdiff_sdiff_eq_self (sub D hd)]
    exact (prod_union (f := u) (sep.mono Subset.rfl (mem_deletions.mp hd).1).disjoint).symm

/-- Proposition 4.1(i). Neighbours of any mandatory omission in the interval
are frozen. The factor for a maximal free interval [a,b) uses b-a matrices.
The identity also holds when there are no free sites. -/
theorem chain_factorization (u : ℕ → R) {L M : ℕ} {F B : Finset ℕ}
    (hF : F ⊆ Ioc L M) (hB : B ⊆ F) (iso : ∀ n ∈ B, n+1 ∉ B)
    (neigh : ∀ n ∈ B, ∀ m ∈ Ioc L M, m+1 = n ∨ n+1 = m → m ∈ F) :
    let I := Ioc L M
    let S := I \ F
    (∑ A ∈ admissible I F B, ∏ n ∈ I \ A, u n) =
      (∏ n ∈ B, u n) *
        ∏ a ∈ starts S, ![1,0] ⬝ᵥ (transfer u a (stop S a - a) *ᵥ ![1,1]) := by
  intro I S
  have sep : Separated B (I \ F) := by
    intro n hn m hm
    obtain ⟨hi,hf⟩ := mem_sdiff.mp hm
    have ne : n ≠ m := fun e => hf (e ▸ hB hn)
    have no : ¬(m+1 = n ∨ n+1 = m) := fun h => hf (neigh _ hn m hi h)
    omega
  rw [frozen_factor u hF hB iso sep, Z_runs]

end Paper287.Chains
