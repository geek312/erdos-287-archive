import Erdos287.Scheme18SquareShort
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

variable {G : Group} {q u m n s : ℕ}

def fiberBound (a c m n : ℕ) :=
  (m*n+a-c).divisors.card * (m*n).divisors.card ^ 8

theorem projected_eq {x y : Occ}
    (hx : x ∈ occurrences B P X U V α t J b) (hy : y ∈ occurrences B P X U V α t J b)
    {C : ℕ} (o : outer C G x = outer C G y)
    (e : (x.1.1,x.2.2.2) = (y.1.1,y.2.2.2)) : x = y := by
  have fx : (∏ i, x.2.2.2 i) = x.2.1+1 := by
    have hh := (mem_sigma.mp (mem_product.mp (mem_filter.mp hx).1).2).2
    exact fact_product (mem_filter.mp (mem_filter.mp (mem_product.mp hh).2).1).1
  have fy : (∏ i, y.2.2.2 i) = y.2.1+1 := by
    have hh := (mem_sigma.mp (mem_product.mp (mem_filter.mp hy).1).2).2
    exact fact_product (mem_filter.mp (mem_filter.mp (mem_product.mp hh).2).1).1
  obtain ⟨r,v⟩ := Prod.mk.inj e
  rw [v,fy] at fx
  obtain ⟨w,e'⟩ := Prod.mk.inj o
  have s' := (Prod.mk.inj e').1
  have h : x.2.1 = y.2.1 := by omega
  rcases x with ⟨⟨_,_⟩,_,_,_⟩
  rcases y with ⟨⟨_,_⟩,_,_,_⟩
  simp only at r v h w s'
  simp only [r,v,h,w,s']

theorem multiplicity (sys : System B P) {T : Finset Occ}
    (sub : T ⊆ occurrences B P X U V α t J b)
    (loc : ∀ z ∈ T, outer (B (some none)) G z = ((q,u),s,m) ∧ short G z = n) :
    T.card ≤ fiberBound (B none) (B (some none)) m n := by
  let c := B (some none)
  let A := (m*n+B none-c).divisors
  let Z := Fintype.piFinset (fun _ : Fin 8 => (m*n).divisors)
  have h : T.card ≤ (A ×ˢ Z).card := by
    apply card_le_card_of_injOn (fun z => (z.1.1,z.2.2.2))
    · intro z hz
      have hx := sub hz
      have eq := long_short G hx (B (some none))
      obtain ⟨o,e⟩ := loc z hz
      rw [(Prod.mk.inj (Prod.mk.inj o).2).2,e] at eq
      have dv := (mem_filter.mp hx).2.2.2.2.2.2
      rw [shifted_dvd (by omega),Nat.add_sub_cancel] at dv
      refine mem_product.mpr ⟨?_,?_⟩
      · apply Nat.mem_divisors.mpr
        dsimp only [c]
        rw [eq,mul_add,mul_one,add_right_comm,Nat.add_sub_cancel]
        exact ⟨dvd_trans (dvd_mul_right _ _) dv,ne_of_gt (Nat.add_pos_right _ (sys.slope none))⟩
      · apply Fintype.mem_piFinset.mpr
        intro i
        have hh := (mem_sigma.mp (mem_product.mp (mem_filter.mp hx).1).2).2
        have fx := fact_product (mem_filter.mp (mem_filter.mp (mem_product.mp hh).2).1).1
        have di := dvd_prod_of_mem z.2.2.2 (mem_univ i)
        rw [fx] at di
        rw [eq]
        exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right di _,ne_of_gt (Nat.mul_pos
          (sys.slope _) (Nat.succ_pos _))⟩
    · intro x hx y hy eq
      exact projected_eq (sub hx) (sub hy) ((loc x hx).1.trans (loc y hy).1.symm) eq
  simpa only [card_product,A,Z,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
    fiberBound,c] using h

end
end Erdos287.Scheme18Witness

