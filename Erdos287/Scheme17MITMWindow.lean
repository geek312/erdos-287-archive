import Erdos287.Scheme17MITMPins

/-! A seven-prime witness. An incompatible triple forces an incompatible pair. -/
namespace Erdos287.Scheme17MITM
open Finset Scheme4 Scheme15A3 Scheme16MITM
set_option maxHeartbeats 500000
set_option maxRecDepth 64000

structure Coupled where
  L : ℕ
  U : ℕ
  p : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  z : ℕ
  q : ℕ
  r : ℕ
  y : ℕ
  s : ℕ
  w : ℕ
  t : ℕ
  u : ℕ
  a : ℕ
  b : ℕ
  g : ℕ
  h : ℕ
  root : ℕ

def codes (c : Coupled) := [c.p,c.q,c.r,c.s,c.t,c.u,c.h]

abbrev NoRelation (c : Coupled) : Prop :=
  (codes c).Nodup ∧ ∀ p ∈ codes c, ∀ q ∈ codes c, p ≠ 2*q-1

abbrev Frame (c : Coupled) : Prop :=
  NoRelation c ∧
  (∀ p ∈ codes c, 1<p ∧ p < (c.root+1)^2 ∧ Nat.gcd p (Nat.factorial c.root)=1) ∧
  c.z+1 ≤ c.L ∧ External c.U c.z c.q ∧ External c.U (c.z+1) c.r ∧
  External c.U c.y c.s ∧ External c.U c.w c.t ∧ External c.U c.g c.h ∧
  Edge c.L c.U (c.i*c.p) c.y ∧ Edge c.L c.U (c.j*c.p) c.w ∧
  Edge c.L c.U (c.b*c.u) c.g ∧ Edge c.L c.U (c.a*c.u) (c.k*c.p) ∧
  ({c.i,c.j,c.k} : Finset ℕ).card = 3 ∧ ({c.a,c.b} : Finset ℕ).card = 2

abbrev Checked (c : Coupled) : Prop :=
  Frame c ∧ test c.p c.z c.U {c.i,c.j,c.k} = true ∧ test c.u c.z c.U {c.a,c.b} = true

theorem checked_exclude (c : Coupled) (cert : Checked c)
    {M : ℕ} (lo : c.L ≤ M) (hi : M ≤ c.U) : ¬ ExceptionalMax M := by
  rintro ⟨A,h,rfl⟩
  obtain ⟨⟨_,pr,low,q,r,s,t,g,i,j,b,e,_⟩,triple,pair⟩ := cert
  have prime (p : ℕ) (hp : p ∈ codes c) : p.Prime :=
    prime_check (pr p hp).1 (pr p hp).2.1 (pr p hp).2.2
  have low₁ := outside h hi (prime c.q (by simp [codes])) q
  have low₂ := outside h hi (prime c.r (by simp [codes])) r
  have first : c.z < A.min' h.nonempty := by
    by_contra! f
    exact (h.gap_le_two c.z f (by omega)).elim low₁ low₂
  have x := force h lo hi i (outside h hi (prime c.s (by simp [codes])) s)
  have y := force h lo hi j (outside h hi (prime c.t (by simp [codes])) t)
  have z := force h lo hi b (outside h hi (prime c.h (by simp [codes])) g)
  have hp := prime c.p (by simp [codes])
  have hu := prime c.u (by simp [codes])
  have miss : c.k*c.p ∉ A := by
    intro v
    refine pins_sound hp.pos triple (row_pattern h hi first hp) ?_
    simpa only [insert_subset_iff,singleton_subset_iff,mem_cofactorSet hp.pos]
      using And.intro x (And.intro y v)
  have forced := force h lo hi e miss
  refine pins_sound hu.pos pair (row_pattern h hi first hu) ?_
  simpa only [insert_subset_iff,singleton_subset_iff,mem_cofactorSet hu.pos]
    using And.intro forced z

end Erdos287.Scheme17MITM
