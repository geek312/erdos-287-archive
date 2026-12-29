import Erdos287.Scheme15GridHeight

/-! A site bound independent of the rounding of the product height.
We compare the two bit budgets before exponentiating. -/
namespace Erdos287.Scheme16FiveGrid
open Scheme12ExplicitFar (tower)
open Finset Scheme14FiveCRT
open private choose_constants from Erdos287.Scheme14FiveCRT
open private base_bound prod_bound from Erdos287.Scheme12SparseGrid
noncomputable section

private theorem budgets {s c D U h H : ℕ} (site : D ≤ 2^c) (prod : U ≤ D^s)
    (hc : 256+c ≤ 2^h) (hc' : s*c < 2^H) :
    2^256 * D ≤ tower h ∧ U ≤ tower H := by
  constructor
  · apply le_trans (Nat.mul_le_mul_left _ site)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hc
  · apply le_trans (prod.trans (Nat.pow_le_pow_left site _))
    rw [← pow_mul,mul_comm c s]
    exact Nat.pow_le_pow_right (by decide) hc'.le

theorem tight_array {G n B k j r y e H u : ℕ}
    (position ordinate : Fin G → ℕ) (last : Fin G) (last_le : ∀ g, g ≤ last)
    (pm : StrictMono position) (bm : StrictMono ordinate)
    (pk : ∀ g, position g ≤ k) (bb : ∀ g, ordinate g ≤ B)
    (divisible : ∀ i h : Fin G, i < h → ordinate h - ordinate i ∣ ordinate last - ordinate i)
    (distinct_secants : ∀ i h : Fin G, i < h → ∀ j l : Fin G, j < l →
      (ordinate h - ordinate i) * (position l - position j) =
      (ordinate l - ordinate j) * (position h - position i) → i = j ∧ h = l)
    (np : 0 < n) (ep : 0 < e) (ed : (edges G).card = e)
    (hj : j = 2*G*n^2+1) (hr : r = (B+5001)*(j+1)) (hy : y = k*(2*r)+j)
    (small : 1 ≤ B ∧ B ≤ B*y+1)
    (height : G*n*(1+e*n^2*(2*(B*y+1)+Nat.clog 2 (y+1))) < 2^H)
    (hs : 256+(1+e*n^2*(2*(B*y+1)+Nat.clog 2 (y+1))) ≤ 2^u) :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ 2^256 * L ≤ tower u ∧ ∃ x : ArrayData position n (2*Δ) L,
      (∏ z : Fin G × Fin n, x.site z.1 z.2) ≤ tower H := by
  let t := Nat.lcmUpto (B*y+1)
  have tp : 0 < t := Nat.lcmUpto_pos _
  have bt : B ≤ t := Nat.le_of_dvd tp (Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr small))
  obtain ⟨p,q,s,lo⟩ := choose_constants B j r hr
  obtain ⟨x⟩ := translate_all position ordinate last last_le pm bm pk bb divisible
    distinct_secants np ep ed hj p q s hy bt rfl
  have d : 2*(B+t*y)^(e*n^2) ≤ 2^(1+e*n^2*(2*(B*y+1)+Nat.clog 2 (y+1))) := by
    rw [pow_add,pow_one,Nat.mul_comm (e*n^2),pow_mul (2:ℕ)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (base_bound (Y:=y) bt (Erdos287GapTheory.lcmUpto_le_four_pow _)) _)
  have budget := budgets d (prod_bound (fun z => x.site z.1 z.2) (fun z => (x.bounds _ _).2))
    hs height
  refine ⟨t*r,_,lo.trans (Nat.le_mul_of_pos_left _ tp),budget.1,?_⟩
  rw [Nat.mul_left_comm 2 t r]
  exact ⟨x,budget.2⟩

end
end Erdos287.Scheme16FiveGrid

