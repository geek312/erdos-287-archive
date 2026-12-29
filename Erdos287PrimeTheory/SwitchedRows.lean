import Erdos287PrimeTheory.SwitchedRectangles
import ChenTheorem.Lemma8.PrimePairAbel

/-! Exact row sums for the switched affine sequence at X = 2N. -/
open Finset
namespace Erdos287PrimeTheory.Chen

/-- Eligible ordered odd-prime pairs on the switched triangle. -/
def switchRows (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (2*N) ×ˢ Icc 1 (2*N)).filter fun v =>
    v.1.Prime ∧ Odd v.1 ∧ v.2.Prime ∧ Odd v.2 ∧ v.1 ≤ v.2 ∧
    2*N ≤ v.1^10 ∧ v.1^3 < 2*N ∧ 2*N ≤ v.2^3 ∧ v.1*v.2^2 < 2*N

/-- The remaining prime includes the diagonal t=s and both dyadic boundaries
are expressed in the product variable. -/
def switch_prime_row (N j r s : ℕ) : Finset ℕ :=
  (range (2*N)).filter fun t =>
    t.Prime ∧ s ≤ t ∧ N ≤ r*s*t ∧ r*s*t < 2*N ∧ (r*s*t)%(4*j) = 2*j-1

theorem mem_switchRows {N r s : ℕ} :
    (r,s) ∈ switchRows N ↔ r ≤ 2*N ∧ s ≤ 2*N ∧
    r.Prime ∧ Odd r ∧ s.Prime ∧ Odd s ∧ r ≤ s ∧
    2*N ≤ r^10 ∧ r^3 < 2*N ∧ 2*N ≤ s^3 ∧ r*s^2 < 2*N := by
  simp only [switchRows,mem_filter,mem_product,mem_Icc]
  constructor
  · grind
  · rintro ⟨hr,hs,hp,ho,hq,hqo,h⟩
    exact ⟨⟨⟨hp.one_le,hr⟩,⟨hq.one_le,hs⟩⟩,hp,ho,hq,hqo,h⟩

theorem mem_switch_prime_row {N j r s t : ℕ} (h : (r,s) ∈ switchRows N) :
    t ∈ switch_prime_row N j r s ↔
      t.Prime ∧ s ≤ t ∧ N ≤ r*s*t ∧ r*s*t < 2*N ∧ (r*s*t)%(4*j) = 2*j-1 := by
  have ⟨_,_,hr,_,hs,_⟩ := mem_switchRows.mp h
  have hprod := Nat.le_mul_of_pos_left t (Nat.mul_pos hr.pos hs.pos)
  simp only [switch_prime_row,mem_filter,mem_range]
  constructor
  · exact And.right
  · intro ht
    exact ⟨lt_of_le_of_lt hprod ht.2.2.2.1,ht⟩

theorem switch_row_product_bound {N r s : ℕ} (h : (r,s) ∈ switchRows N) :
    (r*s)^3 < (2*N)^2 := by
  obtain ⟨_,_,_,_,_,_,hrs,_,_,_,hsize⟩ := mem_switchRows.mp h
  calc
    (r*s)^3 = r*(r^2*s^3) := by ring
    _ ≤ s*(r^2*s^3) := Nat.mul_le_mul_right _ hrs
    _ = (r*s^2)^2 := by ring
    _ < _ := Nat.pow_lt_pow_left hsize (by decide)

/-- A row is uniquely determined by the product of its two prime factors. -/
theorem switch_row_product_injective (N : ℕ) :
    Set.InjOn (fun v : ℕ × ℕ => v.1*v.2) (switchRows N : Set (ℕ × ℕ)) := by
  rintro ⟨r,s⟩ h ⟨u,v⟩ h' he
  obtain ⟨_,_,hr,_,hs,_,hrs,_⟩ := mem_switchRows.mp h
  obtain ⟨_,_,hu,_,hv,_,huv,_⟩ := mem_switchRows.mp h'
  obtain ⟨rfl,rfl⟩ := sorted_product_injective hr hs hu hv hrs huv he
  rfl

private theorem first_factors {N r s t : ℕ} (h : (r,s,t) ∈ triprimeTriangle N) :
    (r,s) ∈ switchRows N := by
  obtain ⟨_,ht⟩ := mem_filter.mp h
  change InSwitchTriangle N r s t at ht
  rcases ht with ⟨hp,hq,_,hrs,hst,hz,hr,hs,_,hu,htri,h4⟩
  have hodd : Odd (r*s*t) := Nat.odd_iff.mpr (by omega)
  obtain ⟨hab,_⟩ := Nat.odd_mul.mp hodd
  obtain ⟨hro,hso⟩ := Nat.odd_mul.mp hab
  have ht' : t ≤ r*s*t := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp.pos hq.pos)
  exact mem_switchRows.mpr ⟨by omega,by omega,hp,hro,hq,hso,hrs,hz,hr,hs,htri⟩

/-- The AP count is exactly the row sum, for every N and odd modulus index j. -/
theorem switchAP_eq_sum_rows (N j : ℕ) (hj : Odd j) :
    switchAP N j = ∑ v ∈ switchRows N, (switch_prime_row N j v.1 v.2).card := by
  rw [← Finset.card_sigma]
  unfold switchAP
  apply Finset.card_bij' (fun a _ => (⟨(a.1,a.2.1),a.2.2⟩ : Σ _ : ℕ × ℕ, ℕ))
    (fun v _ => (v.1.1,v.1.2,v.2))
  · rintro ⟨r,s,t⟩ h
    obtain ⟨htri,hap⟩ := mem_filter.mp h
    have hp := first_factors htri
    obtain ⟨_,_,hr,_,hs,_,hrs,hz,hri,hsi,_⟩ := mem_switchRows.mp hp
    have data := (switch_row_support hj hr hs hrs hz hri hsi).mp ⟨htri,hap⟩
    exact Finset.mem_sigma.mpr ⟨hp,(mem_switch_prime_row hp).mpr data⟩
  · rintro ⟨⟨r,s⟩,t⟩ h
    obtain ⟨hp,ht⟩ := Finset.mem_sigma.mp h
    obtain ⟨_,_,hr,_,hs,_,hrs,hz,hri,hsi,_⟩ := mem_switchRows.mp hp
    exact mem_filter.mpr ((switch_row_support hj hr hs hrs hz hri hsi).mpr
      ((mem_switch_prime_row hp).mp ht))
  · rintro ⟨_,_,_⟩ _; rfl
  · rintro ⟨⟨_,_⟩,_⟩ _; rfl

/-- Alternate form giving the third prime's interval in preparation for partial summation. -/
theorem switch_prime_row_eq_interval {N j r s : ℕ} (hj : Odd j) (h : (r,s) ∈ switchRows N) :
    switch_prime_row N j r s = (Ioc (rowLower N r s) (rowUpper N r s)).filter
      (fun t => t.Prime ∧ (r*s*t)%(4*j) = 2*j-1) := by
  obtain ⟨_,_,hp,_,hq,_,hrs,hz,hr,hs,_⟩ := mem_switchRows.mp h
  ext t
  rw [mem_switch_prime_row h,mem_filter,← switch_row_support hj hp hq hrs hz hr hs,
    switch_row_endpoints hj hp hq hrs hz hr hs]
  tauto


/-- The endpoints defined by integer powers lie in the pair region of Chen's
Abel summation theorem. Oddness rules out equality of r^10 or s^3 with 2N. -/
theorem switchRows_subset_chenPairs (N : ℕ) : switchRows N ⊆ _root_.Chen.chenPairs (2*N) := by
  rintro ⟨r,s⟩ h
  obtain ⟨hrX,hsX,hr,hro,hs,hso,_,ha,hb,hc,hd⟩ := mem_switchRows.mp h
  have ne {k p : ℕ} (hodd : Odd p) : 2*N ≠ p^k := by
    intro he
    have ho := hodd.pow (n := k)
    rw [← he] at ho
    obtain ⟨n,hn⟩ := ho
    omega
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
    hr,hs,?_,?_,?_,?_⟩
  · change ((2*N : ℕ) : ℝ)^(1/10 : ℝ) < (r : ℝ)
    rw [one_div,Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    simp only [Real.rpow_ofNat]
    exact_mod_cast lt_of_le_of_ne ha (ne hro)
  · change (r : ℝ) ≤ ((2*N : ℕ) : ℝ)^(1/3 : ℝ)
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    simp only [Real.rpow_ofNat]
    exact_mod_cast hb.le
  · change ((2*N : ℕ) : ℝ)^(1/3 : ℝ) < (s : ℝ)
    rw [one_div,Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    simp only [Real.rpow_ofNat]
    exact_mod_cast lt_of_le_of_ne hc (ne hso)
  · have hp : (0 : ℝ) < r := by exact_mod_cast hr.pos
    change (s : ℝ) ≤ (((2*N : ℕ) : ℝ)/r)^(1/2 : ℝ)
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    simp only [Real.rpow_ofNat]
    rw [le_div_iff₀ hp,mul_comm]
    exact_mod_cast hd.le

end Erdos287PrimeTheory.Chen
