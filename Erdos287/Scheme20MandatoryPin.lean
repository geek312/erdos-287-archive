import Erdos287.Scheme20HyperBlock
import Erdos287.Scheme19RowOwnership

/-!
# Scheme 20: Single-Row Mandatory Pinning (`SR1`) & Local Mass Budget

Lean 4 / Mathlib4 formalization prepared in Round 3 (Direction MT2) of the
Erdős Problem #287 research program (`Project522`).

Note on why `SR1` improves over `Scheme18Global.hyperReduce` on implicit
modular-DP representations:
In a finite option pool `a p`, a site `s` is locally mandatory (`MandatoryPin a p s`)
when every remaining option `U ∈ a p` contains `s` (equivalently, deleting options
that omit `s` leaves `a p` unchanged, and deleting options without `s`—i.e., banning
`s`—empties `a p`). An explicit implicit solver that only tracks unary bans and
forbidden sets misses these forced pins unless it explicitly tests row feasibility
under `ban s`. Combined with a forbidden set `Ban a p H`, mandatory pins trigger
new `UnitBan`s and `Must` obligations across incident OR-edges.

Contents:
1. `MandatoryPin`, `omitSite`, `requireSite`, and `SemanticMandatoryPin`,
   with exact characterizations (`mandatoryPin_iff_ban_empty`,
   `semanticMandatoryPin_iff`, `requireSite_iff_of_semanticPin`).
2. `mandatory_triggers_unitBan`, `mandatory_triggers_must`,
   `unitBan_triggers_mandatory_on_edge`: interaction with `Scheme18Global`.
3. `mandatoryReduce`: soundness (`mandatoryReduce_iff`), subset, monotonicity,
   idempotence, dominance over `hyperReduce` (`mandatoryReduce_le_hyperReduce`),
   finite fixed point (`mandatoryReduce_fixed_point`).
4. Compositions with `Scheme18Global.hyperReduce` and
   `Scheme20Block.blockReduce` (`hyper_mandatory_iff`,
   `hyper_mandatory_fixed_point`, `block_mandatory_iff`,
   `block_mandatory_fixed_point`).
5. Explicit pin/ban restriction (`pinBanRestrict`) and exact local/global
   reciprocal-mass lower bounds connected to `Scheme19Row.own_mass_unit`
   (`global_high_ban_budget_bound`).
-/

namespace Erdos287.Scheme20Pin

open Finset Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global Scheme19Row Scheme20Block
open scoped Classical
noncomputable section

set_option maxHeartbeats 850000

variable {E P S : Type*} [DecidableEq P] [DecidableEq S]
    {rows : E → Finset P} {site : E → P → S}
    {a b : P → Finset (Finset S)} {p q : P} {s t : S} {H : Finset S}

/-! ## Part 1: Mandatory Pin Definitions & Characterizations -/

/-- A site `s` is locally mandatory on row `p` if every remaining option in `a p` contains `s`. -/
def MandatoryPin (a : P → Finset (Finset S)) (p : P) (s : S) : Prop :=
  ∀ U ∈ a p, s ∈ U

/-- Delete from row `p` every option containing `s` (i.e., force `s` to be omitted on row `p`). -/
def omitSite (a : P → Finset (Finset S)) (p : P) (s : S) (r : P) : Finset (Finset S) :=
  if r = p then (a r).filter (fun U => s ∉ U) else a r

/-- Keep on row `p` only options containing `s` (i.e., force `s` to be retained on row `p`). -/
def requireSite (a : P → Finset (Finset S)) (p : P) (s : S) (r : P) : Finset (Finset S) :=
  if r = p then (a r).filter (fun U => s ∈ U) else a r

/-- A site `s` on row `p` is semantically mandatory in `(rows, site, a)` if banning `s`
(deleting all options containing `s` at row `p`) destroys realizability. -/
def SemanticMandatoryPin (rows : E → Finset P) (site : E → P → S)
    (a : P → Finset (Finset S)) (p : P) (s : S) : Prop :=
  ¬ Realizable rows site (omitSite a p s)

theorem omitSite_le (a : P → Finset (Finset S)) (p : P) (s : S) :
    omitSite a p s ≤ a := by
  intro r
  unfold omitSite
  split_ifs
  · exact filter_subset _ _
  · exact Subset.rfl

theorem requireSite_le (a : P → Finset (Finset S)) (p : P) (s : S) :
    requireSite a p s ≤ a := by
  intro r
  unfold requireSite
  split_ifs
  · exact filter_subset _ _
  · exact Subset.rfl

theorem omitSite_mono (p : P) (s : S) :
    Monotone (fun x : P → Finset (Finset S) => omitSite x p s) := by
  intro x y le r
  change omitSite x p s r ⊆ omitSite y p s r
  unfold omitSite
  split_ifs
  · exact filter_subset_filter _ (le r)
  · exact le r

omit [DecidableEq P] in
/-- Local mandatory pinning is equivalent to emptiness of the option pool after banning `s`. -/
theorem mandatoryPin_iff_ban_empty :
    MandatoryPin a p s ↔ (a p).filter (fun U => s ∉ U) = ∅ := by
  constructor
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro U hU
    exact (mem_filter.mp hU).2 (h U (mem_filter.mp hU).1)
  · intro h U hU
    by_contra hs
    have : U ∈ (a p).filter (fun V => s ∉ V) := mem_filter.mpr ⟨hU, hs⟩
    simp [h] at this

/-- Equivalently, `s` is locally mandatory iff `omitSite a p s p = ∅`. -/
theorem mandatoryPin_iff_omitSite_empty :
    MandatoryPin a p s ↔ omitSite a p s p = ∅ := by
  simpa [omitSite] using mandatoryPin_iff_ban_empty (a := a) (p := p) (s := s)

/-- Equivalently, `s` is locally mandatory iff `requireSite` leaves row `p` unchanged. -/
theorem mandatoryPin_iff_requireSite_eq :
    MandatoryPin a p s ↔ requireSite a p s p = a p := by
  unfold MandatoryPin requireSite
  simp only [↓reduceIte]
  exact filter_eq_self.symm

omit [DecidableEq P] [DecidableEq S] in
/-- `MandatoryPin` is antitone in the option pool: shrinking pools can only create new pins. -/
theorem mandatoryPin_anti (le : a ≤ b) (h : MandatoryPin b p s) :
    MandatoryPin a p s :=
  fun U hU => h U (le p hU)

/-- Every locally mandatory pin is semantically mandatory. -/
theorem mandatoryPin_implies_semantic (h : MandatoryPin a p s) :
    SemanticMandatoryPin rows site a p s := by
  rintro ⟨f, ok, _⟩
  have hf := ok p
  rw [mandatoryPin_iff_omitSite_empty.mp h] at hf
  simp at hf

/-- Exact characterization of `SemanticMandatoryPin`: banning `s` at row `p` destroys
realizability iff every global realization contains `s` at row `p`. -/
theorem semanticMandatoryPin_iff :
    SemanticMandatoryPin rows site a p s ↔
      ∀ f : P → Finset S, (∀ r, f r ∈ a r) → (∀ e, ∃ r ∈ rows e, site e r ∈ f r) → s ∈ f p := by
  constructor
  · intro h f ok hits
    by_contra hs
    apply h
    refine ⟨f, fun r => ?_, hits⟩
    unfold omitSite
    split_ifs with hr
    · subst hr; exact mem_filter.mpr ⟨ok r, hs⟩
    · exact ok r
  · intro h ⟨f, ok, hits⟩
    have ok_a : ∀ r, f r ∈ a r := fun r => omitSite_le a p s r (ok r)
    have hmem : s ∈ f p := h f ok_a hits
    have hfp := ok p
    unfold omitSite at hfp
    simp only [↓reduceIte, mem_filter] at hfp
    exact hfp.2 hmem

/-- Deleting options without a semantically mandatory site preserves `Realizable`. -/
theorem requireSite_iff_of_semanticPin (h : SemanticMandatoryPin rows site a p s) :
    Realizable rows site (requireSite a p s) ↔ Realizable rows site a := by
  constructor
  · rintro ⟨f, ok, hits⟩
    exact ⟨f, fun r => requireSite_le a p s r (ok r), hits⟩
  · rintro ⟨f, ok, hits⟩
    refine ⟨f, fun r => ?_, hits⟩
    unfold requireSite
    split_ifs with hr
    · subst hr
      exact mem_filter.mpr ⟨ok r, semanticMandatoryPin_iff.mp h f ok hits⟩
    · exact ok r

/-- `SemanticMandatoryPin` is antitone in the option pool. -/
theorem semanticMandatoryPin_anti (le : a ≤ b) (h : SemanticMandatoryPin rows site b p s) :
    SemanticMandatoryPin rows site a p s := by
  intro ⟨f, ok, hits⟩
  exact h ⟨f, fun r => omitSite_mono p s le r (ok r), hits⟩

/-! ## Part 2: Interaction with `Scheme18Global` (`Ban`, `UnitBan`, `Must`) -/

omit [DecidableEq P] in
/-- If a forbidden set `H` on row `p` has all sites except `t` locally mandatory,
then `t` is immediately a `UnitBan` on row `p`. -/
theorem mandatory_triggers_unitBan (bad : Ban a p H) (ht : t ∈ H)
    (pins : ∀ s ∈ H.erase t, MandatoryPin a p s) :
    UnitBan a p t ∧ ∀ U ∈ a p, t ∉ U := by
  have ub : UnitBan a p t := ⟨H, bad, ht, fun U hU s hs => pins s hs U hU⟩
  exact ⟨ub, unit_ban_iff.mp ub⟩

/-- Combining `mandatory_triggers_unitBan` with `hyper_unit_propagation`: on a binary edge
`rows e = {p, q}`, a forbidden set `H` on `p` whose other entries are locally mandatory
forces `site e q` across the edge in `hyperReduce`. -/
theorem mandatory_triggers_must {e : E} (pair : rows e = {p, q})
    (bad : Ban a p H) (target : site e p ∈ H)
    (pins : ∀ s ∈ H.erase (site e p), MandatoryPin a p s) :
    (∀ U ∈ a p, site e p ∉ U) ∧ Must rows site a q (site e q) ∧
      ∀ V ∈ hyperReduce rows site a q, site e q ∈ V :=
  hyper_unit_propagation pair bad target (fun U hU s hs => pins s hs U hU)

/-- Dual direction: on a binary edge `rows e = {p, q}`, a `UnitBan` on row `p` creates a
`MandatoryPin` on row `q` after one step of `hyperReduce`. -/
theorem unitBan_triggers_mandatory_on_edge {e : E} (pair : rows e = {p, q})
    (ub : UnitBan a p (site e p)) :
    MandatoryPin (hyperReduce rows site a) q (site e q) := by
  obtain ⟨H, bad, target, pins⟩ := ub
  exact (hyper_unit_propagation pair bad target pins).2.2

/-- Every `Must` obligation from `Scheme18Global.hyperReduce` is a `SemanticMandatoryPin`. -/
theorem must_implies_semanticPin (h : Must rows site a p s) :
    SemanticMandatoryPin rows site a p s :=
  semanticMandatoryPin_iff.mpr fun _ ok hits => must_sound ok hits h

/-- Explicit soundness of the pin-and-ban restriction operator (`SR1` pool update). -/
def pinBanRestrict (pins bans : P → Finset S) (a : P → Finset (Finset S))
    (p : P) : Finset (Finset S) :=
  (a p).filter (fun U => pins p ⊆ U ∧ Disjoint (bans p) U)

omit [DecidableEq P] in
theorem pinBanRestrict_le (pins bans : P → Finset S) (a : P → Finset (Finset S)) :
    pinBanRestrict pins bans a ≤ a :=
  fun _ => filter_subset _ _

theorem pinBanRestrict_iff {pins bans : P → Finset S}
    (hpins : ∀ p, ∀ s ∈ pins p, SemanticMandatoryPin rows site a p s)
    (hbans : ∀ p, ∀ s ∈ bans p, UnitBan a p s) :
    Realizable rows site (pinBanRestrict pins bans a) ↔ Realizable rows site a := by
  constructor
  · rintro ⟨f, ok, hits⟩
    exact ⟨f, fun r => pinBanRestrict_le pins bans a r (ok r), hits⟩
  · rintro ⟨f, ok, hits⟩
    refine ⟨f, fun r => mem_filter.mpr ⟨ok r, ?_, ?_⟩, hits⟩
    · intro s hs
      exact semanticMandatoryPin_iff.mp (hpins r s hs) f ok hits
    · refine disjoint_left.mpr fun s hs hfs => ?_
      exact unit_ban_iff.mp (hbans r s hs) (f r) (ok r) hfs

/-! ## Part 3: The `mandatoryReduce` Operator (`SR1` Closure) -/

/-- Exact semantic `SR1` reduction operator: retain on row `p` only options containing
every semantically mandatory site at row `p`. -/
def mandatoryReduce (rows : E → Finset P) (site : E → P → S)
    (a : P → Finset (Finset S)) (p : P) : Finset (Finset S) :=
  (a p).filter fun U => ∀ s, SemanticMandatoryPin rows site a p s → s ∈ U

theorem mandatoryReduce_subset (rows : E → Finset P) (site : E → P → S)
    (a : P → Finset (Finset S)) :
    mandatoryReduce rows site a ≤ a :=
  fun _ => filter_subset _ _

theorem mandatoryReduce_mono (rows : E → Finset P) (site : E → P → S) :
    Monotone (mandatoryReduce rows site) := by
  intro x y le p U hU
  obtain ⟨hUx, hall⟩ := mem_filter.mp hU
  exact mem_filter.mpr ⟨le p hUx, fun s hs => hall s (semanticMandatoryPin_anti le hs)⟩

/-- Exact soundness: `mandatoryReduce` preserves `Realizable`. -/
theorem mandatoryReduce_iff :
    Realizable rows site (mandatoryReduce rows site a) ↔ Realizable rows site a := by
  constructor
  · rintro ⟨f, ok, hits⟩
    exact ⟨f, fun r => mandatoryReduce_subset rows site a r (ok r), hits⟩
  · rintro ⟨f, ok, hits⟩
    refine ⟨f, fun r => mem_filter.mpr ⟨ok r, ?_⟩, hits⟩
    intro s hs
    exact semanticMandatoryPin_iff.mp hs f ok hits

/-- Every `hyperReduce` obligation is enforced by `mandatoryReduce`. -/
theorem mandatoryReduce_le_hyperReduce (rows : E → Finset P) (site : E → P → S)
    (a : P → Finset (Finset S)) :
    mandatoryReduce rows site a ≤ hyperReduce rows site a := by
  intro p U hU
  obtain ⟨hUa, hall⟩ := mem_filter.mp hU
  exact mem_filter.mpr ⟨hUa, fun s hm => hall s (must_implies_semanticPin hm)⟩

/-- `mandatoryReduce` preserves the set of semantically mandatory pins. -/
theorem semanticMandatoryPin_mandatoryReduce_iff :
    SemanticMandatoryPin rows site (mandatoryReduce rows site a) p s ↔
      SemanticMandatoryPin rows site a p s := by
  constructor
  · intro h ⟨f, ok, hits⟩
    have ok_a : ∀ r, f r ∈ a r := fun r => omitSite_le a p s r (ok r)
    have ok_m : ∀ r, f r ∈ mandatoryReduce rows site a r := fun r =>
      mem_filter.mpr ⟨ok_a r, fun t ht => semanticMandatoryPin_iff.mp ht f ok_a hits⟩
    have hnot : s ∉ f p := by
      have hp := ok p
      unfold omitSite at hp
      simp only [↓reduceIte, mem_filter] at hp
      exact hp.2
    apply h
    refine ⟨f, fun r => ?_, hits⟩
    unfold omitSite
    split_ifs with hr
    · subst hr; exact mem_filter.mpr ⟨ok_m r, hnot⟩
    · exact ok_m r
  · exact semanticMandatoryPin_anti (mandatoryReduce_subset rows site a)

/-- `mandatoryReduce` is idempotent in a single round. -/
theorem mandatoryReduce_idem (rows : E → Finset P) (site : E → P → S)
    (a : P → Finset (Finset S)) :
    mandatoryReduce rows site (mandatoryReduce rows site a) = mandatoryReduce rows site a := by
  ext p U
  have hpin : ∀ s, SemanticMandatoryPin rows site (mandatoryReduce rows site a) p s ↔
      SemanticMandatoryPin rows site a p s := fun s =>
    semanticMandatoryPin_mandatoryReduce_iff (rows := rows) (site := site) (a := a) (p := p) (s := s)
  unfold mandatoryReduce
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hUa, hall⟩, _⟩
    exact ⟨hUa, hall⟩
  · rintro ⟨hUa, hall⟩
    exact ⟨⟨hUa, hall⟩, fun s hs => hall s ((hpin s).mp hs)⟩

theorem mandatoryReduce_iterate_iff (n : ℕ) :
    Realizable rows site ((mandatoryReduce rows site)^[n] a) ↔ Realizable rows site a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', mandatoryReduce_iff, ih]

/-- Finite termination at a fixed point, analogous to `hyper_fixed_point` and
`blockReduce_fixed_point`. -/
theorem mandatoryReduce_fixed_point [Fintype P]
    (rows : E → Finset P) (site : E → P → S) (a : P → Finset (Finset S)) :
    ∃ n ≤ ∑ p, (a p).card,
      let b := (mandatoryReduce rows site)^[n] a
      mandatoryReduce rows site b = b ∧
      (Realizable rows site b ↔ Realizable rows site a) := by
  suffices more : ∀ N : ℕ, ∀ c : P → Finset (Finset S), (∑ p, (c p).card) ≤ N →
      ∃ n ≤ N, mandatoryReduce rows site ((mandatoryReduce rows site)^[n] c) =
        (mandatoryReduce rows site)^[n] c by
    obtain ⟨n, hn, hfix⟩ := more _ a le_rfl
    exact ⟨n, hn, hfix, mandatoryReduce_iterate_iff n⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro c hz
    let d := mandatoryReduce rows site c
    by_cases eq : d = c
    · exact ⟨0, Nat.zero_le _, eq⟩
    have dec : (∑ p, (d p).card) < ∑ p, (c p).card := by
      have ub : d ≤ c := mandatoryReduce_subset rows site c
      obtain ⟨p, hp⟩ := Function.ne_iff.mp eq
      exact sum_lt_sum (fun i _ => card_le_card (ub i))
        ⟨p, mem_univ _, card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ub p, hp⟩)⟩
    obtain ⟨n, hn, hfix⟩ := ih _ (dec.trans_le hz) d le_rfl
    exact ⟨n + 1, by omega, by rw [Function.iterate_succ_apply]; exact hfix⟩

/-! ## Part 4: Composition with `hyperReduce` and `blockReduce` -/

/-- Composing `mandatoryReduce` after `hyperReduce` preserves `Realizable`. -/
theorem mandatory_comp_hyper_iff :
    Realizable rows site (mandatoryReduce rows site (hyperReduce rows site a)) ↔
      Realizable rows site a := by
  rw [mandatoryReduce_iff, hyper_reduce_iff]

/-- Composing `hyperReduce` after `mandatoryReduce` preserves `Realizable`. -/
theorem hyper_comp_mandatory_iff :
    Realizable rows site (hyperReduce rows site (mandatoryReduce rows site a)) ↔
      Realizable rows site a := by
  rw [hyper_reduce_iff, mandatoryReduce_iff]

/-- One step of `hyperReduce ∘ mandatoryReduce` keeps `Realizable` equivalent. -/
theorem hyperMandatory_iterate_iff (n : ℕ) :
    Realizable rows site (((hyperReduce rows site) ∘ (mandatoryReduce rows site))^[n] a) ↔
      Realizable rows site a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.comp_apply, hyper_comp_mandatory_iff, ih]

/-- Joint finite fixed point for the composite operator `hyperReduce ∘ mandatoryReduce`. -/
theorem hyperMandatory_fixed_point [Fintype P]
    (rows : E → Finset P) (site : E → P → S) (a : P → Finset (Finset S)) :
    let step := (hyperReduce rows site) ∘ (mandatoryReduce rows site)
    ∃ n ≤ ∑ p, (a p).card,
      let b := step^[n] a
      step b = b ∧
      hyperReduce rows site b = b ∧
      mandatoryReduce rows site b = b ∧
      (Realizable rows site b ↔ Realizable rows site a) := by
  intro step
  have step_le : ∀ c : P → Finset (Finset S), step c ≤ c := fun c p =>
    (hyper_reduce_subset rows site (mandatoryReduce rows site c) p).trans
      (mandatoryReduce_subset rows site c p)
  suffices more : ∀ N : ℕ, ∀ c : P → Finset (Finset S), (∑ p, (c p).card) ≤ N →
      ∃ n ≤ N, step (step^[n] c) = step^[n] c by
    obtain ⟨n, hn, hfix⟩ := more _ a le_rfl
    refine ⟨n, hn, hfix, ?_, ?_, hyperMandatory_iterate_iff n⟩
    · apply le_antisymm (hyper_reduce_subset rows site _)
      intro p U hU
      have hm : step^[n] a = hyperReduce rows site (mandatoryReduce rows site (step^[n] a)) := hfix.symm
      exact (hyper_reduce_mono rows site (mandatoryReduce_subset rows site (step^[n] a))) p
        (hm ▸ hU)
    · apply le_antisymm (mandatoryReduce_subset rows site _)
      intro p U hU
      have hstep : step (step^[n] a) = step^[n] a := hfix
      have h2 : step (step^[n] a) ≤ mandatoryReduce rows site (step^[n] a) :=
        hyper_reduce_subset rows site _
      exact h2 p (hstep.symm ▸ hU)
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro c hz
    let d := step c
    by_cases eq : d = c
    · exact ⟨0, Nat.zero_le _, eq⟩
    have dec : (∑ p, (d p).card) < ∑ p, (c p).card := by
      have ub : d ≤ c := step_le c
      obtain ⟨p, hp⟩ := Function.ne_iff.mp eq
      exact sum_lt_sum (fun i _ => card_le_card (ub i))
        ⟨p, mem_univ _, card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ub p, hp⟩)⟩
    obtain ⟨n, hn, hfix⟩ := ih _ (dec.trans_le hz) d le_rfl
    exact ⟨n + 1, by omega, by rw [Function.iterate_succ_apply]; exact hfix⟩

/-- Composing `mandatoryReduce` with `Scheme20Block.blockReduce` preserves `Realizable`. -/
theorem block_comp_mandatory_iff {B : Finset P} {EB : Finset E}
    (internal : ∀ e ∈ EB, rows e ⊆ B) :
    Realizable rows site (blockReduce rows site B EB (mandatoryReduce rows site a)) ↔
      Realizable rows site a := by
  rw [blockReduce_iff internal, mandatoryReduce_iff]

/-- `mandatoryReduce` preserves existing `MandatoryPin`s, as do `hyperReduce` and `blockReduce`. -/
theorem mandatoryPin_preserved_by_operators {B : Finset P} {EB : Finset E}
    (h : MandatoryPin a p s) :
    MandatoryPin (mandatoryReduce rows site a) p s ∧
    MandatoryPin (hyperReduce rows site a) p s ∧
    MandatoryPin (blockReduce rows site B EB a) p s :=
  ⟨mandatoryPin_anti (mandatoryReduce_subset rows site a) h,
   mandatoryPin_anti (hyper_reduce_subset rows site a) h,
   mandatoryPin_anti (blockReduce_subset rows site B EB a) h⟩

/-! ## Part 5: Reciprocal-Mass Budget Accounting for High-Prime Bans -/

/-- Any set of banned cofactors `bans ⊆ Icc (L/p+1) (M/p)` disjoint from `U`
contributes its exact reciprocal mass directly to `cost L M p U`. -/
theorem cost_ge_ban_mass {L M p : ℕ} {U bans : Finset ℕ}
    (hbans : bans ⊆ Icc (L / p + 1) (M / p)) (hdisj : Disjoint bans U) :
    (∑ j ∈ bans, (1 : ℝ) / ((j * p : ℕ) : ℝ)) ≤ cost L M p U := by
  unfold cost
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro j hj
  exact mem_sdiff.mpr ⟨hbans hj, disjoint_left.mp hdisj hj⟩

/-- Global high-prime ban budget inequality directly linked to `Scheme19Row.own_mass_unit`:
if `P` consists of primes `> √M` and every `bans p ⊆ [L/p+1, M/p]` is disjoint from the
actual cofactor set `cofactorSet D p`, then the total forced ban mass is bounded above by
the global excess reciprocal mass `reciprocalMass (Ioc L M) - 1 - reciprocalMass (lowSites L M D P)`. -/
theorem global_high_ban_budget_bound {L M : ℕ} {P D : Finset ℕ}
    {bans : ℕ → Finset ℕ}
    (high : ∀ p ∈ P, p.Prime ∧ M.sqrt < p)
    (ok : IsExceptionalSet D)
    (hm : D.max' ok.nonempty = M) (hl : L < D.min' ok.nonempty)
    (hbans : ∀ p ∈ P, bans p ⊆ Icc (L / p + 1) (M / p))
    (hdisj : ∀ p ∈ P, Disjoint (bans p) (cofactorSet D p)) :
    (∑ p ∈ P, ∑ j ∈ bans p, (1 : ℝ) / ((j * p : ℕ) : ℝ)) ≤
      reciprocalMass (Ioc L M) - 1 - reciprocalMass (lowSites L M D P) := by
  rw [← own_mass_unit (fun p hp => (high p hp).1.pos) ok hm hl]
  refine sum_le_sum fun p hp => ?_
  rw [owned_cost_high (fun q hq => (high q hq).1) hp (high p hp).2]
  exact cost_ge_ban_mass (hbans p hp) (hdisj p hp)

end
end Erdos287.Scheme20Pin
