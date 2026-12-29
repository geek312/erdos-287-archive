import Erdos287.Scheme14FiveCRT

/-! Site height from the same majorant used in the product estimate.
The headroom in each logarithmic estimate absorbs 256 additional bits. -/
namespace Erdos287.Scheme15Grid
open Scheme12ExplicitFar (tower)
open Finset Scheme14FiveCRT
open private choose_constants from Erdos287.Scheme14FiveCRT
open private base_bound outer_bound prod_bound from Erdos287.Scheme12SparseGrid
noncomputable section

theorem compressed_site_height {G n r k H h x D : ℕ}
    (hn : n = 2^r) (Hdef : H = h+k+r) (gk : 2^k < G) (slack : G*256 ≤ 2^h)
    (orig : G*n*x < 2^H) (d : D ≤ 2^x) : 2^256 * D ≤ tower h := by
  have small : G*x < 2^h*2^k := by
    rw [Hdef,pow_add,pow_add,hn,mul_right_comm G] at orig
    exact (Nat.lt_of_mul_lt_mul_right orig)
  have gp : 0 < G := Nat.zero_le _ |>.trans_lt gk
  have bound : 256 + x ≤ 2^h := by
    apply Nat.le_of_mul_le_mul_left _ gp
    rw [Nat.mul_add]
    apply (Nat.add_le_add slack small.le).trans
    rw [Nat.mul_comm G]
    simpa only [Nat.mul_add,Nat.mul_one] using
      Nat.mul_le_mul_left (2^h) (show 1 + 2^k ≤ G by omega)
  exact (Nat.mul_le_mul_left _ d).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) bound)

theorem height_array {G n B k j r y e H a u v : ℕ}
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
    (hn : n = 2^a) (Hdef : H = u+v+a) (gk : 2^v < G) (slack : G*256 ≤ 2^u) :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ 2^256 * L ≤ tower u ∧ ∃ x : ArrayData position n (2*Δ) L,
      (∏ z : Fin G × Fin n, x.site z.1 z.2) ≤ tower H := by
  let t := Nat.lcmUpto (B*y+1)
  have tp : 0 < t := Nat.lcmUpto_pos _
  have bt : B ≤ t := Nat.le_of_dvd tp
    (Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr small))
  obtain ⟨p,q,s,lo⟩ := choose_constants B j r hr
  obtain ⟨x⟩ := translate_all position ordinate last last_le pm bm pk bb
    divisible distinct_secants np ep ed hj p q s hy bt rfl
  have limit : (∏ z : Fin G × Fin n, x.site z.1 z.2) < 2^(2^H:ℕ) :=
    outer_bound (s:=G*n) (e:=e*n^2) (h:=2*(B*y+1)+Nat.clog 2 (y+1))
      (z:=B+t*y) (D:=2*(B+t*y)^(e*n^2))
      (prod_bound (fun z => x.site z.1 z.2) (fun z => (x.bounds _ _).2)) le_rfl
      (base_bound (Y:=y) bt (Erdos287GapTheory.lcmUpto_le_four_pow _)) height
  refine ⟨t*r,2*(B+t*y)^(e*n^2),lo.trans (Nat.le_mul_of_pos_left _ tp),?_⟩
  refine ⟨compressed_site_height hn Hdef gk slack height ?_, ?_⟩
  · rw [pow_add,pow_one,Nat.mul_comm (e*n^2),pow_mul (2:ℕ)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (base_bound (Y:=y) bt (Erdos287GapTheory.lcmUpto_le_four_pow _)) _)
  rw [Nat.mul_left_comm 2 t r]
  exact ⟨x,limit.le⟩

end
end Erdos287.Scheme15Grid
