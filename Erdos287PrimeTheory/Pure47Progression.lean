import Erdos287PrimeTheory.Pure47Rows
import Erdos287PrimeTheory.ParameterizedDyadicChen

open Finset
namespace Erdos287PrimeTheory.Pure47
open ParameterizedChen

private lemma region_mem {N r s t : ℕ} :
    (r,s,t) ∈ tripleRegion N (3/11) ↔
      ((r < 2*N ∧ r.Prime) ∧ (s < 2*N ∧ s.Prime) ∧ (t < 2*N ∧ t.Prime)) ∧
      r ≤ s ∧ s ≤ t ∧ (2*(N:ℝ))^(3/11:ℝ) < r ∧ N ≤ r*s*t ∧ r*s*t < 2*N ∧ r*s*t%4 = 1 := by
  simp only [tripleRegion, mem_filter, mem_product, mem_range]

/-- The affine residue counts the unsieved triples, including both diagonal
cases, once each at every odd modulus. -/
theorem progression_eq_sum_rows (N j : ℕ) (hj : Odd j) :
    tripleProgression N (3/11) j = ∑ v ∈ rows N, (Chen.switch_prime_row N j v.1 v.2).card := by
  rw [← Finset.card_sigma]
  unfold tripleProgression
  have jp : 0<j := by obtain ⟨u,hu⟩ := hj; omega
  apply Finset.card_bij' (fun a _ => (⟨(a.1,a.2.1),a.2.2⟩ : Σ _ : ℕ × ℕ, ℕ))
    (fun v _ => (v.1.1,v.1.2,v.2))
  · rintro ⟨r,s,t⟩ h
    obtain ⟨reg,hd⟩ := mem_filter.mp h
    change j ∣ (r*s*t+1)/2 at hd
    obtain ⟨⟨⟨hr,hp⟩,⟨hs,hq⟩,ht,hpr⟩,hrs,hst,cut,lo,hi,hm⟩ := region_mem.mp reg
    have ho := (Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega : r*s*t%2=1))).1
    obtain ⟨hor,hos⟩ := Nat.odd_mul.mp ho
    have tri : r*s^2 < 2*N := by
      rw [pow_two,←Nat.mul_assoc]
      exact (Nat.mul_le_mul_left (r*s) hst).trans_lt hi
    refine mem_sigma.mpr ⟨mem_rows.mpr ⟨hr.le,hs.le,hp,hor,hq,hos,cut,hrs,tri⟩,?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr ht,hpr,hst,lo,hi,(Chen.switch_modulus hm jp).mp hd⟩
  · rintro ⟨⟨r,s⟩,t⟩ h
    obtain ⟨row,last⟩ := mem_sigma.mp h
    obtain ⟨_,_,hp,_,hq,_,cut,hrs,_⟩ := mem_rows.mp row
    obtain ⟨ht,pr,hst,lo,hi,ap⟩ := mem_filter.mp last
    change s ≤ t at hst
    change (r*s*t)%(4*j)=2*j-1 at ap
    have nt : t < 2*N := mem_range.mp ht
    have hm : r*s*t%4=1 := by
      have hh := congrArg (fun a : ℕ => a%4) ap
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 4 j)] at hh
      have oddj := Nat.odd_iff.mp hj
      omega
    have rr : r < 2*N := hrs.trans_lt (hst.trans_lt nt)
    have ss : s < 2*N := hst.trans_lt nt
    refine mem_filter.mpr ⟨region_mem.mpr ⟨⟨⟨rr,hp⟩,⟨ss,hq⟩,nt,pr⟩,
      hrs,hst,cut,lo,hi,hm⟩,?_⟩
    exact (Chen.switch_modulus hm jp).mpr ap
  · rintro ⟨_,_,_⟩ _; rfl
  · rintro ⟨⟨_,_⟩,_⟩ _; rfl

end Erdos287PrimeTheory.Pure47
