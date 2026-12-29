import Erdos287.Scheme13ExactEntropy
import Erdos287.Scheme13Subpower

/-! The necessity direction of the pointwise estimates applies to
every representation of one. A criterion in terms of one common
list per maximum connects the pair count back to bounded gaps. -/
namespace Erdos287.Scheme13Pointwise
open Filter Finset Real Scheme13EntropyTheta Scheme13Subpower Scheme13PairObstruction
open Scheme13UnitSets (of_exceptional)
open scoped Classical
noncomputable section

theorem note_IV_necessity {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : Scheme13UnitSets.Representation A,
      A.max' h.nonempty = M →
      let u := y M+z M-log (w M)-2*log (log (w M))-42
      ((forcedPairs M (threshold M)).card:ℝ) - (M:ℝ)^ε ≤ (missing A h.nonempty).card ∧
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-u/x M) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*u/x M := by
  filter_upwards [note_IV_pair_bound hε,Scheme13ExactEntropy.all_unit_fraction_bounds]
    with M p b A h hm
  exact ⟨p A h hm,b A h hm⟩

theorem finite_of_list_escape
    (h : ∀ᶠ M : ℕ in atTop, ∃ n ∈ forcedPairs M (threshold M), n ∉ charge M (Scheme13Subpower.trunc M)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and Scheme13Subpower.range)
  have bound {M : ℕ} (e : ExceptionalMax M) : M < N := by
    by_contra! bad
    obtain ⟨⟨n,hn,ne⟩,tp,hu,ht,_⟩ := hN M bad
    obtain ⟨A,ha,hm⟩ := e
    exact ne (exceptional_subset ha hm hu ht tp hn)
  refine ⟨(Set.finite_Iio N).subset fun _ e => bound e,(Set.finite_Iio N).subset ?_⟩
  rintro k ⟨A,ha,rfl⟩
  have incl : A ⊆ Icc 1 (A.max' ha.nonempty) := fun a e =>
    mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (ha.two_le a e), A.le_max' a e⟩
  have c : A.card ≤ A.max' ha.nonempty := (card_le_card incl).trans (by simp)
  exact c.trans_lt (bound ⟨A,ha,rfl⟩)

theorem finite_of_many_pairs {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ M : ℕ in atTop, (M:ℝ)^ε < (forcedPairs M (threshold M)).card) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply finite_of_list_escape
  filter_upwards [bill hε,h] with M price many
  by_contra! bad
  have e := (card_le_card (show forcedPairs M (threshold M) ⊆ charge M (Scheme13Subpower.trunc M) from fun n h => bad n h)).trans (charge_bound M (Scheme13Subpower.trunc M))
  exact many.not_ge (le_trans (by exact_mod_cast e) price)

end
end Erdos287.Scheme13Pointwise
