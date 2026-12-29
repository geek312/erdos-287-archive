import Erdos287PrimeTheory.SwitchedLi

/-! Ordered prime-pair rows for the lower cutoff `(2N)^(3/11)`. -/

open Finset
open scoped Classical

namespace Erdos287PrimeTheory.Pure47
noncomputable section

def rows (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (2*N) ×ˢ Icc 1 (2*N)).filter fun v =>
    v.1.Prime ∧ Odd v.1 ∧ v.2.Prime ∧ Odd v.2 ∧
    (2*(N:ℝ))^(3/11:ℝ) < v.1 ∧ v.1 ≤ v.2 ∧ v.1*v.2^2 < 2*N

theorem mem_rows {N r s : ℕ} :
    (r,s) ∈ rows N ↔ r ≤ 2*N ∧ s ≤ 2*N ∧
    r.Prime ∧ Odd r ∧ s.Prime ∧ Odd s ∧ (2*(N:ℝ))^(3/11:ℝ) < r ∧
    r ≤ s ∧ r*s^2 < 2*N := by
  simp only [rows,mem_filter,mem_product,mem_Icc]
  constructor
  · grind
  · rintro ⟨hr,hs,hp,ho,hq,hqo,h⟩
    exact ⟨⟨⟨hp.one_le,hr⟩,⟨hq.one_le,hs⟩⟩,hp,ho,hq,hqo,h⟩

theorem row_product_injective (N : ℕ) :
    Set.InjOn (fun v : ℕ × ℕ => v.1*v.2) (rows N : Set (ℕ × ℕ)) := by
  rintro ⟨r,s⟩ h ⟨u,v⟩ h' he
  obtain ⟨_,_,hr,_,hs,_,_,hrs,_⟩ := mem_rows.mp h
  obtain ⟨_,_,hu,_,hv,_,_,huv,_⟩ := mem_rows.mp h'
  obtain ⟨rfl,rfl⟩ := Chen.sorted_product_injective hr hs hu hv hrs huv he
  rfl

end
end Erdos287PrimeTheory.Pure47
