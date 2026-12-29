import Erdos287.Scheme19UpperDigits

namespace Erdos287.Scheme19Upper
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 900000
variable {m D i j k l : ℕ}

open Scheme7
open private translate from Erdos287.Scheme7Construction

def grid (m : ℕ) := range m ×ˢ range m
def gapProduct (m D : ℕ) := ∏ z ∈ grid m, blockGap m D z.1 z.2
def largestGap (m D : ℕ) := 1+spacing m*(D+m^2)
def secondStart (m D x : ℕ) := x+1+spacing m*(D+m)

theorem ap_grid_card (m : ℕ) : (grid m).card = m^2 := by simp [grid,sq]

theorem ap_gap_formula (hi : i < m) (D x j : ℕ) :
    x + spacing m*i + blockGap m D i j = secondStart m D x + (m*spacing m)*j := by
  unfold blockGap secondStart radix
  calc
    _ = x+1+spacing m*(D+(i+(m-i)))+(m*spacing m)*j := by ring
    _ = _ := by rw [Nat.add_sub_of_le hi.le]

theorem ap_translate_bound (m D : ℕ) :
    ∃ x : ℕ, 0 < x ∧ x ≤ gapProduct m D ∧
      ∀ i < m, ∀ j < m, blockGap m D i j ∣ x + spacing m*i := by
  let a := fun z : ℕ × ℕ => spacing m * z.1
  let f := fun z : ℕ × ℕ => blockGap m D z.1 z.2
  have pos (z : ℕ × ℕ) (_ : z ∈ grid m) : 0 < f z := by
    unfold f blockGap
    omega
  have comp (z : ℕ × ℕ) (hz : z ∈ grid m) (v : ℕ × ℕ) (hv : v ∈ grid m) :
      a z ≡ a v [MOD Nat.gcd (f z) (f v)] := by
    by_cases eq : z = v
    · subst v; exact Nat.ModEq.refl _
    obtain ⟨zi,zj⟩ := mem_product.mp hz
    obtain ⟨vi,vj⟩ := mem_product.mp hv
    have t : Nat.Coprime (f z) (f v) := ap_pairwise_coprime (mem_range.mp zi) (mem_range.mp zj)
      (mem_range.mp vi) (mem_range.mp vj) eq D
    rw [t.gcd_eq_one]
    exact Nat.modEq_one
  obtain ⟨x,hx,ub,dv⟩ := translate (grid m) a f pos comp
  exact ⟨x,hx,ub,fun i hi j hj => by
    rw [Nat.add_comm x]
    exact dv (i,j) (mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩)⟩

theorem ap_gap_prod_bound (m D : ℕ) :
    gapProduct m D ≤ (largestGap m D)^(m^2) := by
  unfold gapProduct
  rw [←ap_grid_card m]
  apply prod_le_pow_card
  intro z hz
  obtain ⟨a,b⟩ := mem_product.mp hz
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (ap_radix_bounds (mem_range.mp a) (mem_range.mp b)).2 _)) _

theorem ap_exact_maximum (hm : 0 < m) (D x : ℕ) :
    secondStart m D x + (m*spacing m)*(m-1) = x+largestGap m D := by
  unfold secondStart largestGap
  have e : m+(m-1)*m=m^2 := by
    rw [sq,Nat.add_comm m,←Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  calc
    _ = x+(1+spacing m*(D+(m+(m-1)*m))) := by ring
    _ = _ := by rw [e]

theorem ap_window_ratio (hi : i < m) (hj : j < m) (hk : k < m) (hl : l < m) :
    2 * blockGap m (2*m^2) i j + 3 * spacing m < 3 * blockGap m (2*m^2) k l := by
  have t : 2*(2*m^2+radix m i j) + 3 ≤ 3*(2*m^2+radix m k l) := by
    have a := (ap_radix_bounds hi hj).2
    have b := (ap_radix_bounds hk hl).1
    omega
  unfold blockGap
  linarith [Nat.mul_le_mul_left (spacing m) t]

end
end Erdos287.Scheme19Upper
