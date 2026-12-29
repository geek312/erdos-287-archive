import Erdos287.Scheme17DensityCost

/-! Six-variable weighted harmonic sum for the comparison errors. -/
namespace Erdos287.Scheme17Density
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000


abbrev Index := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def box (Q S R V : ℕ) : Finset Index :=
  Icc 1 Q ×ˢ Icc 1 S ×ˢ Icc 1 R ×ˢ Icc 1 R ×ˢ Icc 1 V ×ˢ Icc 1 V

def divisorWeight (k : ℕ) : Index → ℝ :=
  fun ⟨q,s,r,t,n,m⟩ => (τ q * τ s * τ r * τ t * τ n * τ m)^k

def kernel (R : ℕ) : Index → ℝ :=
  fun ⟨q,s,r,t,_,_⟩ => 6 * R * (τ q * τ s * τ r * τ t)^4 / ((q:ℝ)*s*r*t)

def poly (k x : ℕ) := (1 + Real.log x)^(2^k : ℕ)

private def part (k n : ℕ) := (τ n)^k / n
private def prod6 (k : ℕ) : Index → ℝ :=
  fun ⟨q,s,r,t,n,m⟩ =>
    part (k+4) q * part (k+4) s * part (k+4) r * part (k+4) t * part k n * part k m

private theorem split_majorant {Q S R V : ℕ} (k : ℕ) (x : Index) (hx : x ∈ box Q S R V) :
    divisorWeight k x * kernel R x ≤ 6 * R * (V:ℝ)^2 * prod6 k x := by
  rcases x with ⟨q,s,r,t,n,m⟩
  simp only [box,mem_product,mem_Icc] at hx
  obtain ⟨_,_,_,_,⟨pn,un⟩,pm,um⟩ := hx
  have hv : 0 ≤ prod6 k (q,s,r,t,n,m) := by
    dsimp [prod6,part,τ];positivity
  calc
    _ = 6 * R * ((n:ℝ)*m) * prod6 k (q,s,r,t,n,m) := by
      have h (i : ℕ) (hi : 0 < i) : (i:ℝ)*part k i = (τ i)^k :=
        mul_div_cancel₀ _ (by positivity)
      dsimp [prod6,divisorWeight,kernel]
      rw [show ∀ a b : ℝ, a * ((n:ℝ)*m) * (b * part k n * part k m) =
        a * b * ((n:ℝ)*part k n) * ((m:ℝ)*part k m) from by intros;ring,h n pn,h m pm]
      simp only [part,mul_pow,pow_add,div_eq_mul_inv,mul_inv_rev]
      ac_rfl
    _ ≤ _ := by
      rw [sq]
      gcongr

private theorem prod6_sum (k Q S R V : ℕ) :
    ∑ x ∈ box Q S R V, prod6 k x =
      (∑ q ∈ Icc 1 Q, part (k+4) q) * (∑ s ∈ Icc 1 S, part (k+4) s) *
      (∑ r ∈ Icc 1 R, part (k+4) r)^2 * (∑ n ∈ Icc 1 V, part k n)^2 := by
  simp only [box,prod6,sum_product,sq,← mul_sum,← sum_mul]
  try ac_rfl

theorem box_bound {Q S R V : ℕ} (k : ℕ) (hq : 0 < Q) (hs : 0 < S) (hr : 0 < R)
    (hv : 0 < V) :
    ∑ x ∈ box Q S R V, divisorWeight k x * kernel R x ≤
      6 * R * (V:ℝ)^2 * (poly (k+4) Q * poly (k+4) S * poly (k+4) R ^ 2 * poly k V ^ 2) := by
  refine (sum_le_sum (split_majorant k)).trans ?_
  rw [← mul_sum,prod6_sum]
  have le (i j : ℕ) (hj : 0 < j) : ∑ n ∈ Icc 1 j, part i n ≤ poly i j :=
    Scheme16Div.harmonic i j hj
  have nn (i j : ℕ) : 0 ≤ ∑ n ∈ Icc 1 j, part i n := by
    unfold part τ;positivity
  have pp := (nn (k+4) Q).trans (le _ _ hq)
  have ps := (nn (k+4) S).trans (le _ _ hs)
  have pr := nn (k+4) R
  have pv := nn k V
  gcongr <;> first | exact nn _ _ | exact le _ _ (by assumption)

end
end Erdos287.Scheme17Density

