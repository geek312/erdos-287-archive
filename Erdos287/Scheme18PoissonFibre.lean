import Erdos287.Scheme18PoissonIE

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory Scheme17Prune
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000

variable {Φ : ℝ → ℂ} {P : Finset ℕ} {Q H k : ℕ} {M : ℝ}


/-- A single smoothed, sifted progression. Auxiliary prime factors of Q
must be removed from P before using this progression. -/
structure Fibre where
  f : ℝ → ℂ
  scale : ℝ
  a : ℤ
  modulus : ℕ
  primes : Finset ℕ
  support : Finset ℤ
  cap : Finset ℕ → ℕ

def Valid (F : Fibre) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F.f ∧ HasCompactSupport F.f ∧ 0 < F.scale ∧ 0 < F.modulus ∧
  (∀ p ∈ F.primes, Nat.Prime p) ∧ (∀ p ∈ F.primes, p.Coprime F.modulus) ∧
  (∀ m : ℤ, m ∉ F.support → F.f ((m:ℝ)/F.scale) = 0) ∧ (∀ t, 1 ≤ F.cap t)

def raw (F : Fibre) := sieve F.f F.scale F.a F.modulus F.primes F.support

def spectral (F : Fibre) (u : ℕ) := sift F.primes u fun t =>
  truncated F.f (F.scale/↑(F.modulus*fac t))
    ((root F.a F.modulus (fac t) : ℝ)/↑(F.modulus*fac t)) (F.cap t)

def iePrice (F : Fibre) (u : ℕ) := ieCost F.f F.scale F.a F.modulus F.primes F.support u
def price (F : Fibre) (u k : ℕ) :=
  iePrice F u + ∑ t ∈ retained F.primes u, 2*decayCost F.f (k+1) /
    ((F.scale/↑(F.modulus*fac t))*F.cap t)^k

theorem fibre_poisson (F : Fibre) (h : Valid F) (u : ℕ) (hk : 1 ≤ k) :
    ‖raw F - spectral F u‖ ≤ price F u k := by
  obtain ⟨hf,hs,hm,hq,pr,co,su,cap⟩ := h
  let g (t : Finset ℕ) := progression F.f F.scale (root F.a F.modulus (fac t)) (F.modulus*fac t)
  apply (norm_sub_le_norm_sub_add_norm_sub (raw F) (sift F.primes u g) (spectral F u)).trans
  apply add_le_add (sieve_ie pr co F.a F.support su u)
  unfold spectral sift
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t ht
  have sub := mem_powerset.mp (mem_filter.mp ht).1
  have p : 0 < F.modulus*fac t := Nat.mul_pos hq
    (prod_pos fun i hi => (pr i (sub hi)).pos)
  rw [←mul_sub,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact poisson_ap hf hs hm _ p (cap t) hk

/-- Frequency caps need only pay for divisors of subpower size. -/
theorem price_uniform (F : Fibre) {L W : ℝ} (hl : 1 ≤ L) (hw : 0 < W)
    (cut : ∀ p ∈ F.primes, (p:ℝ) ≤ exp (L^(1/4:ℝ)))
    (hq : 0 < F.modulus) (pr : ∀ p ∈ F.primes, Nat.Prime p)
    (cap : ∀ t ∈ retained F.primes ⌊L^(1/3:ℝ)⌋₊,
      W * F.modulus * exp (L^(7/12:ℝ)) ≤ F.scale * F.cap t)
    (k : ℕ) :
    let u := ⌊L^(1/3:ℝ)⌋₊
    price F u k ≤ iePrice F u + (retained F.primes u).card * (2*decayCost F.f (k+1) / W^k) := by
  dsimp only
  apply add_le_add le_rfl
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro t ht
  have sub := mem_powerset.mp (mem_filter.mp ht).1
  have p : 0 < F.modulus*fac t := Nat.mul_pos hq
    (prod_pos fun i hi => (pr i (sub hi)).pos)
  have z : W ≤ (F.scale/↑(F.modulus*fac t))*F.cap t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),Nat.cast_mul,←mul_assoc]
    unfold fac
    push_cast
    exact (mul_le_mul_of_nonneg_left
      (retained_divisor hl (fun i hi => cut i (sub hi)) (mem_filter.mp ht).2)
      (by positivity)).trans (cap t ht)
  have := cost_nonneg F.f (k+1)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hw.le z k)

end
end Erdos287.Scheme18Poisson

