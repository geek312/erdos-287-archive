import Erdos287.EbadiDivDensity

/-! Least-prime obstructions for convolution identities. -/
namespace Erdos287.EbadiDiv
open Finset Real Scheme13Packing Scheme9
noncomputable section
set_option maxHeartbeats 1300000


variable {A : Type*} [NormedCommRing A] {D : ℝ} {g : ArithmeticFunction A} {n : ℕ}

/-- Full convolution equality (the combinatorial weight convention). -/
def FullWellFactorable (D : ℝ) (g : ArithmeticFunction A) : Prop :=
  ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R*S = D →
  ∃ a b : ArithmeticFunction A, Supported R a ∧ Supported S b ∧
    OneBounded a ∧ OneBounded b ∧ g = a*b

theorem fits_of_convolution (gn : g n ≠ 0)
    (h : ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R*S = D →
      ∃ a b : ArithmeticFunction A, Supported R a ∧ Supported S b ∧ g n = (a*b) n) :
    Fits D n := by
  intro R S hr hs eq
  obtain ⟨a,b,ha,hb,ev⟩ := h R S hr hs eq
  by_contra bad
  apply gn
  rw [ev,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro z hz
  by_cases h₁ : a z.1 = 0
  · rw [h₁,zero_mul]
  by_cases h₂ : b z.2 = 0
  · rw [h₂,mul_zero]
  exact (bad ⟨_,_,(Nat.mem_divisorsAntidiagonal.mp hz).1,ha _ h₁,hb _ h₂⟩).elim

theorem least_prime_of_fits (hd : 1 ≤ D) (hn : 1 < n) (h : Fits D n) :
    (n:ℝ)*n.minFac ≤ D := by simpa using gap_test hd hn h (first_pair hn)

theorem least_prime_obstruction (hd : 1 ≤ D) (h : FullWellFactorable D g)
    (gn : g n ≠ 0) (hn : 1 < n) : (n:ℝ)*n.minFac ≤ D := by
  apply least_prime_of_fits hd hn (fits_of_convolution gn ?_)
  intro R S hr hs eq
  obtain ⟨a,b,ha,hb,_,_,rfl⟩ := h R S hr hs eq
  exact ⟨a,b,ha,hb,rfl⟩

/-- Scheme 9 checks identities on squarefree arguments only. -/
theorem scheme9_least_prime_obstruction (hd : 1 ≤ D) (h : WellFactorable D g)
    (gn : g n ≠ 0) (hn : 1 < n) (sf : Squarefree n) : (n:ℝ)*n.minFac ≤ D := by
  apply least_prime_of_fits hd hn (fits_of_convolution gn ?_)
  intro R S hr hs eq
  obtain ⟨a,b,ha,hb,_,_,ev⟩ := h R S hr hs eq
  exact ⟨a,b,ha,hb,ev n sf⟩

theorem boundary_gap {x η : ℝ} (hx : 1 < x) (hη : η ≤ 19/1008)
    (hm : x ^ ((15:ℝ)/28-5*η) < n) (hr : x ^ ((1:ℝ)/9) ≤ n.minFac)
    (hl : D ≤ x ^ ((4:ℝ)/7-η)) : 1 < n ∧ D < (n:ℝ)*n.minFac := by
  have xp : 0 < x := by linarith
  constructor
  · exact_mod_cast (Real.one_le_rpow hx.le (show 0 ≤ (15:ℝ)/28-5*η by linarith)).trans_lt hm
  refine lt_of_le_of_lt (hl.trans (Real.rpow_le_rpow_of_exponent_le hx.le
    (show (4:ℝ)/7-η ≤ (15:ℝ)/28-5*η+1/9 by linarith))) ?_
  rw [Real.rpow_add xp]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hm hr (by positivity)
    ((Real.rpow_pos_of_pos xp _).trans_le hr)

theorem boundary_wf_obstruction {x η : ℝ} (hx : 1 < x) (hη : η ≤ 19/1008)
    (hm : x ^ ((15:ℝ)/28-5*η) < n) (hr : x ^ ((1:ℝ)/9) ≤ n.minFac)
    (hd : 1 ≤ D) (hl : D ≤ x ^ ((4:ℝ)/7-η)) (gn : g n ≠ 0) :
    ¬ FullWellFactorable D g := by
  obtain ⟨hn,lt⟩ := boundary_gap hx hη hm hr hl
  exact fun h => lt.not_ge (least_prime_obstruction hd h gn hn)

theorem scheme9_boundary_wf_obstruction {x η : ℝ} (hx : 1 < x) (hη : η ≤ 19/1008)
    (hm : x ^ ((15:ℝ)/28-5*η) < n) (hr : x ^ ((1:ℝ)/9) ≤ n.minFac)
    (hd : 1 ≤ D) (hl : D ≤ x ^ ((4:ℝ)/7-η)) (gn : g n ≠ 0) (sf : Squarefree n) :
    ¬ WellFactorable D g := by
  obtain ⟨hn,lt⟩ := boundary_gap hx hη hm hr hl
  exact fun h => lt.not_ge (scheme9_least_prime_obstruction hd h gn hn sf)

end
end Erdos287.EbadiDiv
