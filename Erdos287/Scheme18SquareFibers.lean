import Erdos287.Scheme18SquareRows
import Erdos287.Scheme18SquareOpen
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

abbrev Pair := Occ × Occ

def tied (B : Sites (Fin k) → ℕ) (P X U : ℕ) (V : Finset (ℕ × ℕ))
    (α t : ℝ) (J : ℕ) (b : Tuple) (G : Group) :=
  pairs (occurrences B P X U V α t J b) (outer (B (some none)) G)

def six (G : Group) (p : Pair) : Index :=
  (p.1.2.2.1.1,p.1.1.2,p.1.1.1,p.2.1.1,short G p.1,short G p.2)

theorem tied_rows {G : Group} (sys : System B P)
    (good : GoodRoots B none (some none) P X α V g)
    {p : Pair} (hp : p ∈ tied B P X U V α t J b G) :
    let C := B (some none)
    let A := target (B none) C U
    let q := p.1.2.2.1.1
    let u := C*p.1.2.2.1.2
    let s := p.1.1.2
    let m := long C G p.1
    Row q s A u p.1.1.1 m (short G p.1) ∧ Row q s A u p.2.1.1 m (short G p.2) := by
  obtain ⟨z,h⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_product.mp z
  obtain ⟨w,u⟩ := Prod.mk.inj h
  obtain ⟨s,m⟩ := Prod.mk.inj u
  refine ⟨occurrence_row sys good G l,?_⟩
  rw [w,s,m]
  exact occurrence_row sys good G r

def cell (C A : ℕ) (G : Group) (lo hi : Pair → ℕ) (F : Occ → ℂ) (p : Pair) : Cell :=
  ⟨lo p,hi p,long C G p.1,long C G p.2,A,C*p.1.2.2.1.2,cross F p⟩

theorem tied_good {G : Group} (sys : System B P) (good : GoodRoots B none (some none) P X α V g)
    {p : Pair} (hp : p ∈ tied B P X U V α t J b G)
    {lo hi : Pair → ℕ} (bound : lo p ≤ hi p) (F : Occ → ℂ) :
    let C := B (some none)
    (cell C (target (B none) C U) G lo hi F p).good (six G p) := by
  obtain ⟨x,y⟩ := tied_rows sys good hp
  have z : long (B (some none)) G p.1 = long (B (some none)) G p.2 :=
    (Prod.mk.inj (Prod.mk.inj (mem_filter.mp hp).2).2).2
  rw [z] at y
  exact ⟨bound,x,y⟩

theorem occurrence_rounding {G : Group} (sys : System B P)
    (good : GoodRoots B none (some none) P X α V g)
    {T : Finset Pair} (sub : T ⊆ tied B P X U V α t J b G)
    {lo hi : Pair → ℕ} (bound : ∀ p ∈ T, lo p ≤ hi p) (F : Occ → ℂ)
    {Q S R V' k : ℕ} {D : ℝ} (dp : 0 ≤ D)
    (hq : 0 < Q) (hs : 0 < S) (hr : 0 < R) (hv : 0 < V')
    (room : ∀ p ∈ T, six G p ∈ box Q S R V')
    (budget : ∀ x ∈ box Q S R V',
      ∑ p ∈ T with six G p = x, |cross F p| ≤ D * divisorWeight k x) :
    let C := B (some none)
    let A := target (B none) C U
    (∑ p ∈ T, (cell C A G lo hi F p).round (six G p)) ≤
      D * (6 * R * (V':ℝ)^2 * (poly (k+4) Q * poly (k+4) S * poly (k+4) R ^ 2 * poly k V' ^ 2)) := by
  intro C A
  let c := cell C A G lo hi F
  let T' := fun x => T.filter (fun p => six G p = x)
  rw [←sum_fiberwise_of_maps_to room (fun p => (c p).round (six G p))]
  apply le_trans _ (mixed_rounding dp hq hs hr hv T' (fun _ => c) ?_ budget)
  · apply sum_le_sum
    intro x _
    exact sum_le_sum fun p hp => le_of_eq (by rw [(mem_filter.mp hp).2])
  · intro x _ p hp
    obtain ⟨m,rfl⟩ := mem_filter.mp hp
    exact tied_good sys good (sub m) (bound p m) F

variable {ι κ : Type*}

def energy [DecidableEq κ] (T : Finset ι) (K : ι → κ) (f : ι → ℝ) :=
  ∑ z ∈ T.image K, (∑ x ∈ T with K x = z, f x)^2

theorem fiber_cauchy [DecidableEq κ] (T : Finset ι) (K : ι → κ) (f : ι → ℝ)
    {c : ℝ} (h : ((T.image K).card:ℝ) ≤ c) :
    (∑ i ∈ T, f i)^2 ≤ c * energy T K f := by
  let F := fun z => ∑ x ∈ T with K x = z, f x
  have eq : (∑ z ∈ T.image K, F z) = ∑ x ∈ T, f x :=
    sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem _ hx) f
  have u := sum_mul_sq_le_sq_mul_sq (T.image K) (fun _ => (1:ℝ)) F
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one,eq] at u
  exact u.trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _))

end
end Erdos287.Scheme18Witness

