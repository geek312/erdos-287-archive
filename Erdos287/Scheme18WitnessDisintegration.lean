import Erdos287.Scheme18WitnessFourier
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

def splitLevel (β α t ξ : ℝ) (X J : ℕ) (b : Tuple) (c : ℝ) : Prop :=
  let a := coeff (meshCut X J) b
  (Scheme7.BoxI univ a (fun i => 4 ≤ i.val) (σ β α t ξ) ∧ c = σ β α t ξ - i α t) ∨
  ∃ S : Finset (Fin 8),
     1-3*σ β α t ξ ≤ ∑ u ∈ S, a u ∧ (∑ u ∈ S, a u) ≤ 29/100 ∧
     c = (∑ u ∈ S, a u) - j α t

theorem level_exists {β α t q ξ : ℝ} {X J : ℕ} {b : Tuple} (p : Strip β α t)
    (d : Domain β α t q ξ) (h : typed X J b (σ β α t ξ)) :
    ∃ c : ℝ, 0 < c ∧ c < β ∧ splitLevel β α t ξ X J b c := by
  have cut (u : ℝ) : Cut β ξ (ξ-u) u u := ⟨le_rfl,by linarith [d.2.2.2],by ring⟩
  rcases h with a|⟨S,_,lo,hi⟩
  · let m := σ β α t ξ
    let u := m-i α t
    have z := long_box p q ξ (ξ-u) u m 3 d (cut _) le_rfl (Or.inl rfl)
    exact ⟨u,by linarith [z.2.1],by linarith [z.1,d.2.2.2],Or.inl ⟨a,rfl⟩⟩
  · let ν := ∑ u ∈ S, coeff (meshCut X J) b u
    let u := ν - j α t
    have z := short_box p q ξ (ξ-u) u ν 0 d lo hi (cut _) (le_max_left _ _)
    exact ⟨u,by linarith [z.2.1],by linarith [z.1,d.2.2.2],Or.inr ⟨S,lo,hi,rfl⟩⟩

theorem level_envelope {β α t q ξ c ρ s : ℝ} {X J : ℕ} {b : Tuple} (p : Strip β α t)
    (d : Domain β α t q ξ) (h : splitLevel β α t ξ X J b c) (u : Cut β ξ ρ s c) :
    ∃ e : ℝ, Envelope β α t e ∧ e ≤ -t := by
  suffices a : ∃ e, Envelope β α t e by
    obtain ⟨e,he⟩ := a
    exact ⟨e,he,envelope_le p he⟩
  rcases h with ⟨⟨k,_,_,long⟩,rfl⟩|⟨S,lo,hi,rfl⟩
  · exact ⟨_,q,ξ,ρ,s,d,Or.inl ⟨_,3,u,long,Or.inl rfl,Or.inl rfl⟩⟩
  · exact ⟨_,q,ξ,ρ,s,d,Or.inr ⟨_,0,lo,hi,u,le_max_left _ _,Or.inl rfl⟩⟩

theorem typed_separation {β α t q ξ : ℝ} {X J : ℕ} {b : Tuple} (p : Strip β α t)
    (d : Domain β α t q ξ) (h : typed X J b (σ β α t ξ)) (xp : 1 ≤ X)
    {f : ℕ → ℝ} (main : MainWeight (level β X) f) :
    ∃ c : ℝ, 0 < c ∧ c < β ∧ splitLevel β α t ξ X J b c ∧
    Nonempty (Separated (level (β-c) X) (level c X) f 0 ⌊level β X⌋₊) := by
  obtain ⟨c,l,u,s⟩ := level_exists p d h
  refine ⟨c,l,u,s,?_⟩
  have r : 1 ≤ (X:ℝ) := by exact_mod_cast xp
  have z : level (β-c) X * level c X = level β X := by
    unfold level
    rw [← Real.rpow_add (zero_lt_one.trans_le r),sub_add_cancel]
  exact separation_exists (Real.one_le_rpow r (sub_nonneg.mpr u.le))
    (Real.one_le_rpow r l.le) (Nat.zero_le _) (by rwa [z])

/-- A separate cutoff expansion for each occupied tuple box. -/
theorem witness_disintegration {k : ℕ} (B : Sites (Fin k) → ℕ) (P : ℕ)
    {β α t : ℝ} (p : Strip β α t) (J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (q ξ : ℝ), Domain β α t q ξ →
      ∀ (V : Finset (ℕ × ℕ)) (g : (ℕ × ℕ) → ℝ) (f : ℕ → ℝ), MainWeight (level β X) f →
      ∃ (c : Tuple → ℝ)
        (D : ∀ b, Separated (level (β-c b) X) (level (c b) X) f 0 ⌊level β X⌋₊),
        (∀ b ∈ boxes X J, splitLevel β α t ξ X J b (c b)) ∧
        (↑(trimmed B P X V g β f α t J):ℂ) =
          (∑ b ∈ boxes X J, (D b).expand (boxKernel B P X V g α t J b)) -
            mainTerm B P X V g β f α t := by
  filter_upwards [boxes_classified p J,eventually_ge_atTop 1] with X a xp
  intro q ξ d V g f main
  have obtainD (b : Tuple) : ∃ c : ℝ,
      Nonempty (Separated (level (β-c) X) (level c X) f 0 ⌊level β X⌋₊) ∧
      (b ∈ boxes X J → splitLevel β α t ξ X J b c) := by
    by_cases hb : b ∈ boxes X J
    · obtain ⟨c,_,_,u,v⟩ := typed_separation p d (a b hb q ξ d) xp main
      exact ⟨c,v,fun _ => u⟩
    · have y : 1 ≤ level β X := Real.one_le_rpow (by exact_mod_cast xp) (by linarith [p.bl])
      refine ⟨0,?_,fun h => (hb h).elim⟩
      rw [sub_zero,show level 0 X = 1 by simp [level]]
      exact separation_exists y le_rfl (Nat.zero_le _) (by rwa [mul_one])
  choose c e h using obtainD
  let D := fun b => Classical.choice (e b)
  refine ⟨c,D,h,?_⟩
  rw [trimmed_boxes,Complex.ofReal_sub,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [←(D b).exact,show Ioc 0 ⌊level β X⌋₊ = Icc 1 ⌊level β X⌋₊ by ext;simp;omega]

end
end Erdos287.Scheme18Witness

