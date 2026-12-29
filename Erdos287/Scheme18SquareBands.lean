import Erdos287.Scheme18SquareFibers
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


def primary (C M W : ℕ) (G : Group) (p : Pair) : Σ _ : ℕ, Triple :=
  ⟨p.1.1.2,long C G p.1 - M,short G p.1 - W,short G p.2 - W⟩

def secondary (C M W : ℕ) (G : Group) (p : Pair) : Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ :=
  ⟨p.1.1.2,short G p.1 - W,long C G p.1 - M,short G p.2 - W⟩

structure InRange (C M W : ℕ) (G : Group) (p : Pair) (q u S H L : ℕ) : Prop where
  root : p.1.2.2.1 = (q,u)
  band : p.1.1.2 ∈ Ioc S (2*S)
  first : W ≤ short G p.1 ∧ short G p.1 < W+L
  second : W ≤ short G p.2 ∧ short G p.2 < W+L
  large : M ≤ long C G p.1 ∧ long C G p.1 < M+H

variable {G : Group} {q u M W H L D Y : ℕ} {T : Finset Pair}

theorem weighted_gcd (sys : System B P) (good : GoodRoots B none (some none) P X α V g)
    (sub : T ⊆ tied B P X U V α t J b G) (qp : 0 < q) (yp : 0 < Y)
    (dp : 0 < D) (room : L ≤ H)
    (loc : ∀ p ∈ T, InRange (B (some none)) M W G p q u Y H L)
    (bad : ∀ p ∈ T, short G p.1 ≠ short G p.2 ∧ D < p.1.1.1.gcd p.2.1.1)
    (F : Pair → ℝ) :
    (∑ p ∈ T, F p)^2 ≤
      (4*H*L^2 / ((q:ℝ)^2*Y*D)) * energy T (secondary (B (some none)) M W G) F := by
  let C := B (some none)
  let A := target (B none) C U
  let E := fun s i => (range H ×ˢ range L).filter fun z => z.2 ≠ i ∧
    ∃ r v : ℕ, D < r.gcd v ∧ Row q s A (C*u) r (M+z.1) (W+i) ∧
      Row q s A (C*u) v (M+z.1) (W+z.2)
  have h := large_gcd_all (q:=q) (M:=M) (W:=W) (A:=A) (b:=C*u) qp yp dp room E
    (fun _ _ _ _ => filter_subset _ _) (fun _ _ _ _ _ hz => (mem_filter.mp hz).2)
  apply fiber_cauchy
  apply le_trans _ h
  let S := (Ioc Y (2*Y)).sigma fun s => (range L).sigma (E s)
  have c : T.image (secondary C M W G) ⊆ S := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨eq,hy,lo,hi,ml⟩ := loc p hp
    obtain ⟨ne,lg⟩ := bad p hp
    have pair := tied_rows sys good (sub hp)
    dsimp only at pair
    rw [eq] at pair
    unfold secondary
    refine mem_sigma.mpr ⟨hy,mem_sigma.mpr ⟨mem_range.mpr (by dsimp;omega),?_⟩⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_,_,_,lg,?_⟩
    · unfold C;dsimp;omega
    · dsimp;omega
    · dsimp;omega
    · dsimp only
      rw [Nat.add_sub_of_le lo.1,Nat.add_sub_of_le hi.1,Nat.add_sub_of_le ml.1]
      exact pair
  have a := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card c)
  unfold S at a
  simp only [card_sigma,Nat.cast_sum] at a
  exact a

theorem weighted_shared (sys : System B P) (good : GoodRoots B none (some none) P X α V g)
    (sub : T ⊆ tied B P X U V α t J b G) (qp : 0 < q) (yp : 0 < Y)
    (dp : 0 < D) (room : q*(2*Y)*(2*Y) ≤ H) (room' : q*(2*Y) ≤ L)
    (loc : ∀ p ∈ T, InRange (B (some none)) M W G p q u Y H L)
    (bad : ∀ p ∈ T, ∃ d v w : ℕ, p.1.1.1 = d*v ∧ p.2.1.1 = d*w ∧ D^2 < p.1.1.2.gcd (v*w))
    (F : Pair → ℝ) :
    (∑ p ∈ T, F p)^2 ≤
      (16*H*L^2 / ((q:ℝ)^2*Y*D)) * energy T (primary (B (some none)) M W G) F := by
  let C := B (some none)
  let A := target (B none) C U
  let E := fun (s : ℕ) => (range H ×ˢ (range L ×ˢ range L)).filter fun z =>
    ∃ d v w : ℕ, D^2 < s.gcd (v*w) ∧ Row q s A (C*u) (d*v) (M+z.1) (W+z.2.1) ∧
      Row q s A (C*u) (d*w) (M+z.1) (W+z.2.2)
  have h := shared_both (M:=M) (W:=W) (A:=A) (b:=C*u) qp yp dp room room' E
    (fun _ _ => filter_subset _ _) (fun _ _ _ hz => (mem_filter.mp hz).2)
  apply fiber_cauchy
  apply le_trans _ h
  have c : T.image (primary C M W G) ⊆ (Ioc Y (2*Y)).sigma E := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨eq,hy,lo,hi,ml⟩ := loc p hp
    obtain ⟨d,v,w,r,z,lg⟩ := bad p hp
    have pair := tied_rows sys good (sub hp)
    dsimp only at pair
    rw [eq,r,z] at pair
    unfold primary
    refine mem_sigma.mpr ⟨hy,mem_filter.mpr ⟨?_,d,v,w,lg,?_⟩⟩
    · simp only [mem_product,mem_range,C];omega
    · dsimp only
      rw [Nat.add_sub_of_le lo.1,Nat.add_sub_of_le hi.1,Nat.add_sub_of_le ml.1]
      exact pair
  have a := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card c)
  rw [card_sigma,Nat.cast_sum] at a
  exact a

end
end Erdos287.Scheme18Witness

