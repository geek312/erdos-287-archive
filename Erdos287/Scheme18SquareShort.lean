import Erdos287.Scheme18SquareBands
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme17Double Scheme17Density
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X J U : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t R S : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ} {b : Tuple}

def shortKey (G : Group) (W : ℕ) (p : Pair) := (short G p.1 - W,short G p.2 - W)

variable {G : Group} {q u m s W L w : ℕ} {T : Finset Pair}

def LocalRow (C : ℕ) (G : Group) (p : Pair) (q u s m W L : ℕ) : Prop :=
  outer C G p.1 = ((q,u),s,m) ∧
  (W ≤ short G p.1 ∧ short G p.1 < W+L) ∧ (W ≤ short G p.2 ∧ short G p.2 < W+L)

theorem pair_positions (sys : System B P) (good : GoodRoots B none (some none) P X α V g)
    (sub : T ⊆ tied B P X U V α t J b G)
    (loc : ∀ p ∈ T, LocalRow (B (some none)) G p q u s m W L) :
    let C := B (some none)
    let S := positions q s (target (B none) C U) (C*u) m W L
    T.image (shortKey G W) ⊆ S ×ˢ S := by
  intro C S z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨eq,lo,hi⟩ := loc p hp
  obtain ⟨r,t⟩ := Prod.mk.inj eq
  obtain ⟨s',m'⟩ := Prod.mk.inj t
  have pair := tied_rows sys good (sub hp)
  dsimp only at pair
  rw [r,s',m'] at pair
  unfold shortKey
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),p.1.1.1,?_⟩,
    mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),p.2.1.1,?_⟩⟩
  · dsimp only;rw [Nat.add_sub_of_le lo.1];exact pair.1
  · dsimp only;rw [Nat.add_sub_of_le hi.1];exact pair.2

theorem weighted_diagonal (sys : System B P) (good : GoodRoots B none (some none) P X α V g)
    (sub : T ⊆ tied B P X U V α t J b G)
    (loc : ∀ p ∈ T, LocalRow (B (some none)) G p q u s m W L)
    (qp : 0 < q*s) (room : q*s ≤ L)
    (diag : ∀ p ∈ T, short G p.1 = short G p.2)
    (F : Pair → ℝ) :
    (∑ p ∈ T, F p)^2 ≤ 2*L/(q*s:ℕ) * energy T (shortKey G W) F := by
  have h := pair_positions sys good sub loc
  apply fiber_cauchy
  apply le_trans _ (short_diagonal (A:=target (B none) (B (some none)) U)
    (b:=B (some none)*u) (m:=m) (W:=W) qp room)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  refine mem_filter.mpr ⟨h hz,?_⟩
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact congrArg (fun n => n-W) (diag p hp)

theorem weighted_common (sys : System B P) (good : GoodRoots B none (some none) P X α V g)
    (sub : T ⊆ tied B P X U V α t J b G)
    (loc : ∀ p ∈ T, LocalRow (B (some none)) G p q u s m W L)
    (qp : 0 < q*s) (room : q*s ≤ L) (wp : 1 < w) (Wp : 0 < W)
    (bad : ∀ p ∈ T, short G p.1 ≠ short G p.2 ∧
      ∃ l ∈ (short G p.1).primeFactors, w < l ∧ l ∣ short G p.2)
    (F : Pair → ℝ) :
    (∑ p ∈ T, F p)^2 ≤
      (2*L/(q*s:ℕ) * (Real.log (↑(W+L):ℝ)/Real.log w * (2*L/(q*s*w:ℕ)))) *
        energy T (shortKey G W) F := by
  let C := B (some none)
  let S := positions q s (target (B none) C U) (C*u) m W L
  let K := T.image (shortKey G W)
  let E := fun i => S.filter (fun l => (i,l) ∈ K)
  have h : K ⊆ S ×ˢ S := pair_positions sys good sub loc
  have b' {i l} (a : l ∈ E i) : i ≠ l ∧
      ∃ d ∈ (W+i).primeFactors, w < d ∧ d ∣ W+l := by
    obtain ⟨p,hp,e⟩ := mem_image.mp (mem_filter.mp a).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨_,lo,hi⟩ := loc p hp
    have p' := bad p hp
    rw [Nat.add_sub_of_le lo.1,Nat.add_sub_of_le hi.1]
    exact ⟨by omega,p'.2⟩
  apply fiber_cauchy
  apply le_trans _ (off_short_all qp room wp Wp E (fun _ _ => filter_subset _ _)
    (fun _ _ a => (b' a).1 rfl) (fun _ _ _ a => (b' a).2))
  have inj : K.card ≤ (S.sigma E).card := by
    apply card_le_card_of_injOn (fun z => (⟨z.1,z.2⟩ : Σ _ : ℕ, ℕ))
    · intro z hz
      obtain ⟨l,r⟩ := mem_product.mp (h hz)
      exact mem_sigma.mpr ⟨l,mem_filter.mpr ⟨r,hz⟩⟩
    · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ a;simpa using a
  have p' := Nat.cast_le (α:=ℝ) |>.mpr inj
  rw [card_sigma,Nat.cast_sum] at p'
  exact p'

end
end Erdos287.Scheme18Witness

