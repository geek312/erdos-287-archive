import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Erdos287.EbadiDivDensity

/-! Signed Vaughan sums and smooth squarefree kernels. -/
namespace Erdos287.EbadiDiv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1300000


variable {U S : ℝ} {s a b n : ℕ}

/-- A formulation also allowing the empty product b = 1. -/
def Rough (U : ℝ) (b : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ b → U < p

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def smallPrimes (U : ℝ) (s : ℕ) := s.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ U)

def smoothRad (U : ℝ) (s : ℕ) := ∏ p ∈ smallPrimes U s, p

/-- Vaughan coefficient with its exact endpoint at one. -/
def beta (U : ℝ) (s : ℕ) : ℤ :=
  (if s = 1 then 1 else 0) - ∑ d ∈ s.divisors with (↑(d:ℕ):ℝ) ≤ U, μ d

def term (U S : ℝ) (r s : ℕ) : ℤ :=
  if U < (r:ℝ) ∧ U < (s:ℝ) ∧ (s:ℝ) ≤ S then μ r * beta U s else 0

def K (U S : ℝ) (n : ℕ) : ℤ :=
  ∑ z ∈ n.divisorsAntidiagonal, term U S z.1 z.2

def W (U S : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with d.Coprime (n/d), w d * μ d * K U S (n/d)

theorem moebius_sum_zero (h : 1 < n) : ∑ d ∈ n.divisors, μ d = 0 := by
  rw [← coe_zeta_mul_apply,coe_zeta_mul_moebius,ArithmeticFunction.one_apply,if_neg h.ne']

theorem rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

theorem smoothRad_dvd (U : ℝ) (s : ℕ) : smoothRad U s ∣ s :=
  dvd_trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
    (filter_subset _ _)) (rad_dvd s)

theorem smooth_radical_annihilation (h : 1 < smoothRad U s)
    (le : (smoothRad U s:ℝ) ≤ U) : beta U s = 0 := by
  have ns : s ≠ 0 := by
    rintro rfl
    simp [smoothRad,smallPrimes] at h
  have s1 : s ≠ 1 := by
    rintro rfl
    simp [smoothRad,smallPrimes] at h
  rw [beta,if_neg s1,zero_sub,neg_eq_zero,← moebius_sum_zero h]
  symm
  apply sum_subset
  · intro d hd
    exact mem_filter.mpr ⟨Nat.divisors_subset_of_dvd ns (smoothRad_dvd U s) hd,
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))).trans le⟩
  intro d hd bad
  obtain ⟨div,l⟩ := mem_filter.mp hd
  by_contra nz
  apply bad
  refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
  rw [← Nat.prod_primeFactors_of_squarefree (moebius_ne_zero_iff_squarefree.mp nz)]
  apply prod_dvd_prod_of_subset
  intro p hp
  exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors div) ns hp,
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_mem_divisors div)
      (Nat.mem_primeFactors.mp hp).2.1)).trans l⟩

theorem small_prime_bound (na : a ≠ 0) (le : (rad a:ℝ) ≤ U)
    {p : ℕ} (hp : p.Prime) (pa : p ∣ a) : (p:ℝ) ≤ U := by
  have dv : p ∣ rad a := dvd_prod_of_mem (fun p : ℕ => p)
    (Nat.mem_primeFactors.mpr ⟨hp,pa,na⟩)
  exact (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos (rad_dvd a) (Nat.pos_of_ne_zero na)) dv)).trans le

theorem survives_coprime (na : a ≠ 0) (le : (rad a:ℝ) ≤ U)
    (rough : Rough U b) (ds : s ∣ a*b) (ns : s ≠ 0) (nz : beta U s ≠ 0) :
    a.Coprime s := by
  have dvd : smoothRad U s ∣ rad a := by
    apply prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨v,pU⟩ := mem_filter.mp hp
    obtain ⟨pr,ps,_⟩ := Nat.mem_primeFactors.mp v
    exact Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp (dvd_trans ps ds)).resolve_right
      (fun pb => (rough p pr pb).not_ge pU),na⟩
  have pos := Nat.pos_of_dvd_of_pos (rad_dvd a) (Nat.pos_of_ne_zero na)
  have bs := (Nat.cast_le.mpr (Nat.le_of_dvd pos dvd)).trans le
  apply Nat.coprime_of_dvd
  intro p hp pa ps
  have pd : p ∣ smoothRad U s := dvd_prod_of_mem (fun p : ℕ => p)
    (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,ps,ns⟩,small_prime_bound na le hp pa⟩)
  exact nz (smooth_radical_annihilation (hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos dvd pos) pd)) bs)

end
end Erdos287.EbadiDiv
