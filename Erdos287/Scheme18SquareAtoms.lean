import Erdos287.Scheme18SquareZero
import Erdos287.Scheme15RoughDefs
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


def tag (ℓ : ℕ) (i : Fin 8) : Fin 3 :=
  if i.val < 4 then if i.val < ℓ then 1 else 0
  else if i.val = 4 then 2 else 0

theorem profile_eq_atom {i : Fin 8} {ℓ r n : ℕ} (p : 0 < n) (h : profile X ℓ i n ≠ 0)
    (d : Scheme15Rough.rough X n) (u : n.Coprime r) :
    (profile X ℓ i n:ℂ) = Scheme15Rough.atom X r (tag ℓ i) n := by
  have unit (e : (1 : ArithmeticFunction ℝ) n ≠ 0) : n = 1 := by
    by_contra ne
    exact e (by simp [ne])
  rw [Scheme15Rough.atom,if_pos ⟨d,u⟩]
  unfold profile at h ⊢
  unfold tag
  by_cases a : i.val < 4
  · rw [if_pos a] at h
    by_cases l : i.val < ℓ
    · rw [if_pos l] at h
      have le : (n:ℝ) ≤ (X:ℝ)^((1:ℝ)/4) := by
        by_contra ne
        exact h (if_neg ne)
      have m : muX X n = (ArithmeticFunction.moebius n:ℝ) := if_pos le
      simp [a,l,m]
    · rw [if_neg l] at h
      simp [a,l,unit h]
  · rw [if_neg a] at h
    by_cases e : i.val = 4
    · rw [if_neg a,if_neg a,if_pos e,if_pos e,if_neg (by decide),if_neg (by decide)]
      rfl
    · rw [if_neg e] at h
      by_cases l : i.val < 4 + ℓ
      · simp [a,e,l,p.ne']
      · rw [if_neg l] at h
        simp [a,e,l,unit h]

theorem occurrence_atoms (sys : System B P) (good : GoodRoots B none (some none) P X α V g)
    (G : Group) {z : Occ} (hz : z ∈ occurrences B P X U V α t J b) {ℓ : ℕ}
    (on : term X ℓ z.2.2.2 ≠ 0) :
    let v := z.2.2.2
    (term X ℓ v:ℂ) =
      (∏ i ∈ G, Scheme15Rough.atom X z.1.1 (tag ℓ i) (v i)) *
      (∏ i ∈ Gᶜ, (profile X ℓ i (v i):ℂ)) := by
  intro v
  rw [term,Complex.ofReal_prod,← prod_mul_prod_compl G]
  congr 1
  have row := occurrence_row sys good G hz
  have hs := mem_sigma.mp (mem_product.mp (mem_filter.mp hz).1).2
  have hv := (mem_filter.mp (mem_product.mp hs.2).2).1
  apply prod_congr rfl
  intro i hi
  apply profile_eq_atom (factor_pos hv i)
  · intro e
    exact on (prod_eq_zero (mem_univ i) e)
  · intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact (Nat.floor_lt (Real.exp_pos _).le).mp (rough_factors hs.1 hv i p h.1 h.2.1)
  · exact ((row.units.2.of_dvd_left (dvd_mul_left z.1.1 _)).of_dvd_right
      (dvd_prod_of_mem v hi)).symm

end
end Erdos287.Scheme18Witness

