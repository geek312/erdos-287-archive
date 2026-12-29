import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Divisor weights times Möbius as a single convolution.
The coefficient sees the radical, including when the input has square factors. -/
namespace Erdos287.EbadiCollapse
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

variable {A : Type*} [CommRing A] {n : ℕ}

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def coeff (c : ℕ → A) (b : ℕ) : A := (μ (rad b) : A) * c (rad b)

theorem rad_squarefree (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
    fun _ hp => (Nat.prime_of_mem_primeFactors hp).squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq

theorem divisor_inversion (c : ℕ → A) (hn : 0 < n) :
    ∑ b ∈ n.divisors, (μ (n/b) : A) * ∑ d ∈ b.divisors, c d = c n := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun r b => (μ r:A) * ∑ d ∈ b.divisors, c d)]
  exact ((sum_eq_iff_sum_mul_moebius_eq
    (f := c) (g := fun t => ∑ d ∈ t.divisors, c d)).mp (by intros; rfl)) n hn

theorem squarefree_sum (c : ℕ → A) (sf : Squarefree n) :
    ∑ b ∈ n.divisors, (μ b:A) * ∑ d ∈ b.divisors, c d = (μ n:A)*c n := by
  conv_rhs => rhs; rw [← divisor_inversion c (Nat.pos_of_ne_zero sf.ne_zero)]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have eq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)
  have f := Nat.squarefree_mul_iff.mp (show Squarefree (b*(n/b)) by rwa [eq])
  have m : μ n = μ b * μ (n/b) := by
    simpa only [eq] using isMultiplicative_moebius.map_mul_of_coprime f.1
  have one : (μ (n/b):A)^2 = 1 := by
    rw [← Int.cast_pow,moebius_sq_eq_one_of_squarefree f.2.2,Int.cast_one]
  rw [m,Int.cast_mul,← mul_assoc,mul_assoc (μ b:A) _ (μ (n/b):A),← pow_two,one,mul_one]

theorem radical_sum (c : ℕ → A) (hn : 0 < n) :
    ∑ b ∈ n.divisors, (μ b:A) * ∑ d ∈ b.divisors, c d = coeff c n := by
  rw [coeff,← squarefree_sum c (rad_squarefree n)]
  symm
  apply sum_subset (Nat.divisors_subset_of_dvd hn.ne' (Nat.prod_primeFactors_dvd n))
  intro b hb miss
  have bad : ¬Squarefree b := by
    intro sf
    apply miss
    refine Nat.mem_divisors.mpr ⟨?_,(rad_squarefree n).ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree sf]
    exact prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hb) hn.ne')
  simp [moebius_eq_zero_of_not_squarefree bad]

theorem collapse (c : ℕ → A) (hn : 0 < n) :
    (μ n:A) * (∑ d ∈ n.divisors, c d) = ∑ b ∈ n.divisors, coeff c b * (μ (n/b):A) := by
  have inv := ((sum_eq_iff_sum_mul_moebius_eq (f := fun b => (μ b:A) *
    ∑ d ∈ b.divisors, c d) (g := coeff c)).mp (fun _ hp => radical_sum c hp)) n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun r b => (μ r:A) * coeff c b)] at inv
  exact inv.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)

theorem coeff_abs (c : ℕ → ℝ) (h : ∀ d, |c d| ≤ 1) (b : ℕ) : |coeff c b| ≤ 1 := by
  rw [coeff,abs_mul,← Int.cast_abs,abs_moebius_eq_one_of_squarefree (rad_squarefree b),
    Int.cast_one,one_mul]
  exact h _

theorem coeff_support {D : ℕ} (c : ℕ → A) (h : ∀ d, c d ≠ 0 → d ≤ D)
    {b : ℕ} (nz : coeff c b ≠ 0) : rad b ≤ D := h _ (right_ne_zero_of_mul nz)

/-- Finite rearrangement valid for arbitrary phases. The interval after
dilation has the exact floor endpoints even when it is empty. -/
theorem collapse_interval (c F : ℕ → A) (u v : ℕ) :
    (∑ n ∈ Ioc u v, F n * ((μ n:A) * ∑ d ∈ n.divisors, c d)) =
    ∑ b ∈ Icc 1 v, coeff c b * ∑ k ∈ Ioc (u/b) (v/b), F (k*b) * (μ k:A) := by
  calc
    _ = ∑ n ∈ Ioc u v, ∑ b ∈ Icc 1 v,
        if b ∣ n then F n * (coeff c b * (μ (n/b):A)) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨low,high⟩ := mem_Ioc.mp hn
      have np : 0 < n := by omega
      have eq : (Icc 1 v).filter (fun b => b ∣ n) = n.divisors := by
        ext b
        rw [mem_filter,mem_Icc,Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,np.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 np,
          (Nat.le_of_dvd np h.1).trans high⟩,h.1⟩⟩
      rw [collapse c np,Finset.mul_sum,← sum_filter,eq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b hb => ?_
      have bp : 0 < b := (mem_Icc.mp hb).1
      have eq : ((Ioc u v).filter fun n => b ∣ n) =
          (Ioc (u/b) (v/b)).image (fun k => k*b) := by
        ext n
        simp only [mem_filter,mem_Ioc,mem_image]
        constructor
        · rintro ⟨⟨l,r⟩,⟨k,rfl⟩⟩
          rw [mul_comm] at l r ⊢
          exact ⟨k,⟨(Nat.div_lt_iff_lt_mul bp).mpr l,(Nat.le_div_iff_mul_le bp).mpr r⟩,rfl⟩
        · rintro ⟨k,⟨l,r⟩,rfl⟩
          exact ⟨⟨(Nat.div_lt_iff_lt_mul bp).mp l,
            (Nat.le_div_iff_mul_le bp).mp r⟩,dvd_mul_left ..⟩
      have inj : Function.Injective (fun k => k*b) :=
        fun _ _ h => Nat.eq_of_mul_eq_mul_right bp h
      rw [← sum_filter,eq,sum_image (fun _ _ _ _ h => inj h),Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.mul_div_cancel _ bp,mul_left_comm]

end
end Erdos287.EbadiCollapse
