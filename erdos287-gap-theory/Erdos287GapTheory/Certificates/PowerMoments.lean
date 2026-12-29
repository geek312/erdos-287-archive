import Erdos287GapTheory.Certificates.Simplex

namespace Erdos287GapTheory.Maynard
open Finset
/-- Unnormalized coefficients of powers of the sum of squares. In one dimension
the even exponent 2j contributes (2j)! to the Dirichlet moment. -/
def layers (limit : ℕ) : ℕ → List ℕ
  | 0 => (List.range (limit+1)).map fun b => if b=0 then 1 else 0
  | k+1 =>
    let prev := layers limit k
    (List.range (limit+1)).map fun b =>
      ∑ j ∈ range (b+1), b.choose j * (2*j).factorial * prev[b-j]?.getD 0
def weight (limit k b : ℕ) := (layers limit k)[b]?.getD 0

lemma weight_zero {B b : ℕ} (hb : b ≤ B) : weight B 0 b = if b=0 then 1 else 0 := by
  simp [weight,layers,show b < B+1 by omega]
lemma weight_succ {B b : ℕ} (hb : b ≤ B) (k : ℕ) :
    weight B (k+1) b = ∑ j ∈ range (b+1), b.choose j * (2*j).factorial * weight B k (b-j) := by
  simp [weight,layers,show b < B+1 by omega]

/-- The iterated simplex integral of the slack to the power a times
(sum of squares)^b, after the binomial expansion in the outer coordinate. -/
noncomputable def powerMoment : ℕ → ℕ → ℕ → ℝ → ℂ
  | 0, a, b, u => if b=0 then (u : ℂ)^a else 0
  | k+1, a, b, u => ∑ j ∈ range (b+1), (b.choose j : ℂ) *
      ∫ x in 0..u, (x : ℂ)^(2*j) * powerMoment k a (b-j) (u-x)

theorem power_moment (B k a b : ℕ) (hb : b ≤ B) {u : ℝ} (hu : 0 ≤ u) :
    powerMoment k a b u =
      (u : ℂ)^(k+a+2*b) * (a.factorial : ℂ) / ((k+a+2*b).factorial : ℂ) *
      (weight B k b : ℂ) := by
  induction k generalizing b u with
  | zero =>
    rw [weight_zero hb]
    by_cases h : b=0
    · subst b
      simp [powerMoment,Nat.factorial_ne_zero]
    · simp [powerMoment,h]
  | succ k ih =>
    rw [powerMoment,weight_succ hb,Nat.cast_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjb : j ≤ b := by simpa using mem_range.mp hj
    let n := k+a+2*(b-j)
    let c : ℂ := (a.factorial : ℂ) / n.factorial * weight B k (b-j)
    have he : 2*j+n+1 = k+1+a+2*b := by dsimp [n]; omega
    have H : (∫ x in 0..u, (x : ℂ)^(2*j)*powerMoment k a (b-j) (u-x)) =
        (∫ x in 0..u, (x : ℂ)^(2*j)*((u : ℂ)-x)^n) * c := by
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hu] at hx
      change (x : ℂ)^(2*j) * powerMoment k a (b-j) (u-x) = _
      rw [ih _ (by omega) (sub_nonneg.mpr hx.2), Complex.ofReal_sub]
      dsimp [c,n]
      ring
    rw [H, beta_slice _ _ hu, he]
    dsimp [c]
    push_cast
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have ht : ((k+1+a+2*b).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hn,ht]

end Erdos287GapTheory.Maynard
