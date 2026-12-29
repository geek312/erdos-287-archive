import Mathlib

/-! An elementary upper bound for the sum of prime reciprocals in a power band.
The proof uses the von Mangoldt divisor identity and Chebyshev's upper estimate. -/

open Finset ArithmeticFunction
open scoped Classical

namespace Erdos287PrimeBand
noncomputable section

def weighted (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, vonMangoldt d/(d:ℝ)

private theorem multiples (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Icc 1 n).filter (fun a => d ∣ a)).card = n/d := by
  have ss : (Icc 1 n).filter (fun a => d ∣ a) =
      (Icc 1 (n/d)).image (fun j => j*d) := by
    ext a
    constructor
    · intro ha
      obtain ⟨hab,hda⟩ := mem_filter.mp ha
      obtain ⟨ha,han⟩ := mem_Icc.mp hab
      have e := Nat.div_mul_cancel hda
      have hpos : 0 < a/d := Nat.div_pos (Nat.le_of_dvd ha hda) hd
      exact mem_image.mpr ⟨a/d,mem_Icc.mpr ⟨hpos,Nat.div_le_div_right han⟩,e⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hle⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hd,(Nat.le_div_iff_mul_le hd).mp hle⟩,
        dvd_mul_left ..⟩
  rw [ss,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h)]
  simp

private theorem factorial_sum (n : ℕ) :
    (∑ a ∈ Icc 1 n, Real.log (a:ℝ)) = Real.log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),add_comm]

theorem floor_identity (n : ℕ) :
    (∑ d ∈ Icc 1 n, ((n/d:ℕ):ℝ)*vonMangoldt d) = Real.log (n.factorial:ℝ) := by
  have row (d : ℕ) (hd : d ∈ Icc 1 n) :
      ((n/d:ℕ):ℝ)*vonMangoldt d =
        ∑ a ∈ Icc 1 n, if d ∣ a then vonMangoldt d else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,multiples n (mem_Icc.mp hd).1]
  rw [sum_congr rfl row,sum_comm,← factorial_sum]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hp,hle⟩ := mem_Icc.mp ha
  have ss : (Icc 1 n).filter (fun d => d ∣ a) = a.divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun x => ⟨x.2,by omega⟩,fun x =>
      ⟨⟨Nat.pos_of_dvd_of_pos x.1 hp,(Nat.le_of_dvd hp x.1).trans hle⟩,x.1⟩⟩
  rw [← sum_filter,ss,vonMangoldt_sum]

private theorem factorial_lower (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*Real.log n - n ≤ Real.log (n.factorial:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have q := Real.log_le_sub_one_of_pos (x := (n+1)/n) (by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at q
    have h := mul_le_mul_of_nonneg_right q hp.le
    simp only [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h
    rw [Nat.factorial_succ,Nat.cast_mul, Real.log_mul (by positivity) (by positivity),Nat.cast_succ]
    linarith

theorem weighted_bounds {n : ℕ} (hn : 0 < n) :
    Real.log n-1 ≤ weighted n ∧ weighted n ≤ Real.log n+(Real.log 4+4) := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have floorBounds (d : ℕ) (hd : d ∈ Icc 1 n) :
      ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
    have dp := (mem_Icc.mp hd).1
    have pos : (0:ℝ) < d := by exact_mod_cast dp
    refine ⟨(le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self n d), (div_le_iff₀ pos).mpr ?_⟩
    exact_mod_cast (show n ≤ (n/d+1)*d by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ n dp).le)
  have low : Real.log (n.factorial:ℝ) ≤ (n:ℝ)*weighted n := by
    rw [← floor_identity,weighted,mul_sum]
    apply sum_le_sum
    intro d hd
    convert mul_le_mul_of_nonneg_right (floorBounds d hd).1 (vonMangoldt_nonneg (n := d)) using 1 <;> ring
  have high : (n:ℝ)*weighted n ≤ Real.log (n.factorial:ℝ) + Chebyshev.psi n := by
    rw [← floor_identity,Chebyshev.psi,Nat.floor_natCast,show Ioc 0 n = Icc 1 n by ext i; simp only [mem_Ioc,mem_Icc]; omega,weighted,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    convert mul_le_mul_of_nonneg_right (floorBounds d hd).2 (vonMangoldt_nonneg (n := d)) using 1 <;> ring
  have up : Real.log (n.factorial:ℝ) ≤ n*Real.log n := by
    rw [← factorial_sum]
    apply le_trans (sum_le_sum (g := fun _ => Real.log (n:ℝ)) (fun i hi =>
      Real.log_le_log (by exact_mod_cast (mem_Icc.mp hi).1) (by exact_mod_cast (mem_Icc.mp hi).2)))
    simp
  have ψ := Chebyshev.psi_le_const_mul_self npos.le
  constructor
  · apply (mul_le_mul_iff_right₀ npos).mp
    linarith [factorial_lower n hn]
  · apply (mul_le_mul_iff_right₀ npos).mp
    linarith

/-- The first Mertens estimate on the difference of two power endpoints is enough
    for the narrow prime band. Each prime in the band contributes at least L/p. -/
theorem reciprocal_difference {A B : ℕ} (hA : 0 < A) (hAB : A ≤ B) (P : Finset ℕ)
    (hP : P ⊆ Ioc A B) (hprime : ∀ p ∈ P, p.Prime)
    {L : ℝ} (hlog : ∀ p ∈ P, L ≤ Real.log p) :
    L*(∑ p ∈ P, 1/(p:ℝ)) ≤ Real.log B-Real.log A+(Real.log 4+5) := by
  have separate : Icc 1 A ∪ Ioc A B = Icc 1 B := by
    ext i
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 A) (Ioc A B) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (mem_Ioc.mp hi').1.not_ge (mem_Icc.mp hi).2
  have sub : (∑ p ∈ Ioc A B, vonMangoldt p/(p:ℝ)) = weighted B-weighted A := by
    unfold weighted
    rw [← separate,sum_union dis,add_sub_cancel_left]
  have low := (weighted_bounds hA).1
  have high := (weighted_bounds (hA.trans_le hAB)).2
  calc
    _ ≤ ∑ p ∈ P, vonMangoldt p/(p:ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [vonMangoldt_apply_prime (hprime p hp),mul_one_div]
      exact div_le_div_of_nonneg_right (hlog p hp) (Nat.cast_nonneg _)
    _ ≤ ∑ p ∈ Ioc A B, vonMangoldt p/(p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ ≤ _ := by rw [sub]; linarith

end
end Erdos287PrimeBand
#print axioms Erdos287PrimeBand.weighted_bounds

#print axioms Erdos287PrimeBand.reciprocal_difference
