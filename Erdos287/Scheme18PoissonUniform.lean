import Erdos287.Scheme18PoissonTypeI

namespace Erdos287.Scheme18Poisson
open Finset Real Filter MeasureTheory Scheme17Prune
open scoped FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 700000


variable {P : Finset ℕ} {L W : ℝ}

theorem fac_injective (pr : ∀ p ∈ P, Nat.Prime p) (u : ℕ) :
    Set.InjOn fac ↑(retained P u) := by
  have sub {s t : Finset ℕ} (hs : s ∈ retained P u) (ht : t ∈ retained P u)
      (eq : fac s = fac t) : s ⊆ t := by
    intro p hp
    have pp := pr p (mem_powerset.mp (mem_filter.mp hs).1 hp)
    have dvd : p ∣ fac t := eq ▸ (show p ∣ fac s from dvd_prod_of_mem (fun p => p) hp)
    obtain ⟨q,hq,hd⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff (fun p => p)).mp dvd
    have qp := pr q (mem_powerset.mp (mem_filter.mp ht).1 hq)
    exact (Nat.prime_dvd_prime_iff_eq pp qp).mp hd ▸ hq
  intro s hs t ht e
  exact Subset.antisymm (sub hs ht e) (sub ht hs e.symm)

theorem retained_count (hl : 1 ≤ L) (pr : ∀ p ∈ P, Nat.Prime p)
    (cut : ∀ p ∈ P, (p:ℝ) ≤ exp (L^(1/4:ℝ))) :
    ((retained P ⌊L^(1/3:ℝ)⌋₊).card:ℝ) ≤ exp (L^(7/12:ℝ)) := by
  let u := ⌊L^(1/3:ℝ)⌋₊
  let X := exp (L^(7/12:ℝ))
  have maps : Set.MapsTo fac ↑(retained P u) ↑(Icc 1 ⌊X⌋₊) := by
    intro s hs
    have sub := mem_powerset.mp (mem_filter.mp hs).1
    apply mem_Icc.mpr
    refine ⟨Nat.succ_le_of_lt (prod_pos fun i hi => (pr i (sub hi)).pos),Nat.le_floor ?_⟩
    unfold fac
    push_cast
    exact retained_divisor hl (fun i hi => cut i (sub hi)) (mem_filter.mp hs).2
  have h := card_le_card_of_injOn fac maps (fac_injective pr u)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.exp_pos _).le)

theorem price_subpower (F : Fibre) (hl : 1 ≤ L) (hw : 0 < W)
    (cut : ∀ p ∈ F.primes, (p:ℝ) ≤ exp (L^(1/4:ℝ)))
    (hq : 0 < F.modulus) (pr : ∀ p ∈ F.primes, Nat.Prime p)
    (cap : ∀ t ∈ retained F.primes ⌊L^(1/3:ℝ)⌋₊,
      W * F.modulus * exp (L^(7/12:ℝ)) ≤ F.scale * F.cap t)
    (k : ℕ) :
    price F ⌊L^(1/3:ℝ)⌋₊ k ≤ iePrice F ⌊L^(1/3:ℝ)⌋₊ +
      exp (L^(7/12:ℝ)) * (2*decayCost F.f (k+1) / W^k) := by
  have := cost_nonneg F.f (k+1)
  exact (price_uniform F hl hw cut hq pr cap k).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (retained_count hl pr cut) (by positivity)))

end
end Erdos287.Scheme18Poisson

