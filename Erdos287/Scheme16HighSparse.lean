import Erdos287.Scheme16HighDense

namespace Erdos287.Scheme16High
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Band Scheme15Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {V L : ℝ} {p t b : ℕ}

/-- Dilate the cofactor interval by an even unit. This bounds the
number of deletions even if the original interval is much longer
than the coverage threshold. -/
theorem sparse_fill (hp : p.Prime) (e : t=p^(b+1)) (vp : V < p)
    (lp : 1 ≤ L) (h : 2*L ≤ V)
    (fill : ∀ W : ℝ, L/4 ≤ W → W<p → Fill p W) :
    Covers p (row V t) ⌊L⌋₊ := by
  have lp' := zero_lt_one.trans_le lp
  have v : 0 < V := by linarith
  let q := ⌊V/L⌋₊
  have ql : 2 ≤ q := Nat.le_floor (by rw [Nat.cast_ofNat];exact (le_div_iff₀ lp').mpr h)
  have dq : (q:ℝ) ≤ V/L := Nat.floor_le (by positivity)
  have qr : (q:ℝ)*L ≤ V := (le_div_iff₀ lp').mp dq
  have qu : V < ((q:ℝ)+1)*L := (div_lt_iff₀ lp').mp (Nat.lt_floor_add_one _)
  have nd : (q:ℝ) < p := (dq.trans (div_le_self v.le lp)).trans_lt vp
  have pe : p ≠ 2 := by have := Nat.cast_lt.mp nd;omega
  let d := 2*q
  have dp : 0<d := by unfold d;omega
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  have hl : L/4 ≤ V/d := by
    rw [le_div_iff₀ dr];unfold d;push_cast
    linarith only [qr,v]
  have hu : V/d ≤ L := by
    rw [div_le_iff₀ dr];unfold d;push_cast
    have : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q by omega)
    nlinarith only [qu,mul_le_mul_of_nonneg_right this lp'.le]
  have wu : V/d < p := hu.trans_lt (by linarith)
  have : Fact p.Prime := ⟨hp⟩
  have ud : ¬ p ∣ d := by
    intro f
    rcases hp.dvd_mul.mp f with a|a
    · have := Nat.le_of_dvd (show 0<2 by decide) a
      have := hp.two_le
      omega
    · exact (Nat.cast_lt.mp nd).not_ge (Nat.le_of_dvd (by omega) a)
  have nz : (d:ZMod p)≠0 := by rw [Ne,ZMod.natCast_eq_zero_iff];exact ud
  intro x
  obtain ⟨S,loc,sum⟩ := fill _ hl wu (d*x)
  refine ⟨S.image (d*·),?_,?_,?_⟩
  · intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    obtain ⟨l,u⟩ := loc n hn
    have np : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp
        (by linarith only [l,div_pos v dr])
    have lt : n < p := Nat.cast_lt.mp (u.trans wu)
    have un : ¬p ∣ n := fun f => lt.not_ge (Nat.le_of_dvd np f)
    refine row_iff.mpr ⟨?_,?_,((even_two_mul q).mul_right n).mul_left _,
      (unit_iff hp e _).mpr (fun f => (hp.dvd_mul.mp f).elim ud un)⟩
    · rw [Nat.cast_mul]
      linarith only [(div_lt_iff₀ dr).mp l]
    · rw [Nat.cast_mul,mul_comm]
      exact (lt_div_iff₀ dr).mp u
  · have sub : S ⊆ Icc 1 ⌊L⌋₊ := by
      intro n hn
      obtain ⟨l,u⟩ := loc n hn
      have np : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp
        (by linarith only [l,div_pos v dr])
      exact mem_Icc.mpr ⟨np,Nat.le_floor (u.le.trans hu)⟩
    refine card_image_le.trans ((card_le_card sub).trans ?_)
    simp
  rw [sum_image (fun i _ j _ eq => Nat.eq_of_mul_eq_mul_left dp eq)]
  simp only [Nat.cast_mul,mul_inv,← mul_sum,sum,inv_mul_cancel_left₀ nz]

end
end Erdos287.Scheme16High
