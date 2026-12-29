import Erdos287.Scheme16DivRange

/-! A uniform moment bound for a finite family of signed affine forms.
Their values may share arbitrary prime factors. -/
namespace Erdos287.Scheme16Div
open Finset Real
set_option maxHeartbeats 800000

variable {ι : Type*}

theorem card_product_real (s : Finset ι) (F : ι → ℕ) :
    ((∏ r ∈ s, F r).divisors.card:ℝ) ≤ ∏ r ∈ s, ((F r).divisors.card:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s h ih =>
    rw [prod_insert h,prod_insert h]
    exact (card_mul_real _ _).trans (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

theorem product_majorant {s : Finset ι} (hs : s.Nonempty) (k : ℕ) (F : ι → ℕ) :
    (∏ r ∈ s, ((F r).divisors.card:ℝ))^k ≤
      ∑ r ∈ s, ((F r).divisors.card:ℝ)^(s.card*k) := by
  let t := fun j => ((F j).divisors.card:ℝ)
  obtain ⟨r,h,m⟩ := exists_max_image s t hs
  have b : ∏ j ∈ s, t j ≤ (t r)^s.card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) m
  apply le_trans (pow_le_pow_left₀ (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) b k)
  rw [← pow_mul]
  exact single_le_sum (f:=fun j => (t j)^(s.card*k))
    (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _) h

/-- A product of divisor weights along affine progressions.
The index set A need not be an interval. -/
theorem forms_moment (k : ℕ) {x C ε : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ C) (he : 0 < ε)
    {J : ℕ} (hj : x^ε ≤ (J:ℝ)) (s : Finset ι) (hs : s.Nonempty)
    (a d : ι → ℤ) (hd : ∀ r ∈ s, d r ≠ 0)
    (hb : ∀ r ∈ s, ∀ i ∈ range J, ((a r + d r*(i:ℕ)).natAbs:ℝ) ≤ x^C)
    (A : Finset ℕ) (hA : A ⊆ range J) (hz : ∀ r ∈ s, ∀ i ∈ A, a r + d r*i ≠ 0) :
    let K := 2*⌈C/ε⌉₊*(s.card*k)
    ∑ i ∈ A, (∏ r ∈ s, ((a r + d r*(i:ℕ)).natAbs.divisors.card:ℝ))^k ≤
      (2:ℝ)^(K+1) * J * (∑ r ∈ s, ((d r).natAbs.divisors.card:ℝ)^(K+1)) *
        ((3+C)*(1+log x))^(2^K : ℕ) := by
  dsimp only
  apply le_trans (sum_le_sum (fun i _ =>
    product_majorant hs k (fun r => (a r+d r*(i:ℕ)).natAbs)))
  rw [sum_comm,mul_sum,sum_mul]
  apply sum_le_sum
  intro r hr
  exact range_moment (s.card*k) hx hc he hj (a r) (d r) (hd r hr) (hb r hr) A hA (hz r hr)

/-- The same bound for the divisor function of the product. -/
theorem product_moment (k : ℕ) {x C ε : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ C) (he : 0 < ε)
    {J : ℕ} (hj : x^ε ≤ (J:ℝ)) (s : Finset ι) (hs : s.Nonempty)
    (a d : ι → ℤ) (hd : ∀ r ∈ s, d r ≠ 0)
    (hb : ∀ r ∈ s, ∀ i ∈ range J, ((a r + d r*(i:ℕ)).natAbs:ℝ) ≤ x^C)
    (A : Finset ℕ) (hA : A ⊆ range J) (hz : ∀ r ∈ s, ∀ i ∈ A, a r + d r*i ≠ 0) :
    let K := 2*⌈C/ε⌉₊*(s.card*k)
    ∑ i ∈ A, ((∏ r ∈ s, (a r + d r*(i:ℕ)).natAbs).divisors.card:ℝ)^k ≤
      (2:ℝ)^(K+1) * J * (∑ r ∈ s, ((d r).natAbs.divisors.card:ℝ)^(K+1)) *
        ((3+C)*(1+log x))^(2^K : ℕ) := by
  apply le_trans _ (forms_moment k hx hc he hj s hs a d hd hb A hA hz)
  apply sum_le_sum
  intro i hi
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (card_product_real s (fun r => (a r + d r*i).natAbs)) k

end Erdos287.Scheme16Div

