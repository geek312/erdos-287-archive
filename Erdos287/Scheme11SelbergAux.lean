import Erdos287.Scheme11GroupedSieve
import Erdos287GapTheory.WeightTransform
import Erdos287GapTheory.SieveAbel

/-!
# An auxiliary Selberg square with bounded divisor coefficients

An atom r divisible by d is charged against all r/t for t dividing d.
Squarefreeness recovers t uniquely, so the total charge never exceeds
the original mass. In particular the normalized coefficients are at
most one in absolute value.
-/
namespace Erdos287.Scheme11SelbergAux
open Finset Erdos287GapTheory.AffineSieve Scheme11Grouped
open scoped Classical
noncomputable section

def Q (P : ℕ) (R : ℝ) (v : ℕ) : ℝ :=
  (∑ r ∈ sieveAtoms P R, (r.totient:ℝ)⁻¹ *
    ∏ p ∈ (r.gcd v).primeFactors, (1 - (p:ℝ))) / sieveMass P R

def coeff (P : ℕ) (R : ℝ) (d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ):ℝ) * d *
    (∑ r ∈ (sieveAtoms P R).filter (d ∣ ·), (r.totient:ℝ)⁻¹) / sieveMass P R

variable {P v : ℕ} {R : ℝ}

theorem mass_pos (P : ℕ) (hR : 1 ≤ R) : 0 < sieveMass P R := by
  apply sum_pos' (fun _ _ => by positivity)
  exact ⟨1,by simp [Nat.one_le_floor_iff _ |>.mpr hR],by simp⟩

theorem at_prime (P : ℕ) (hR : 1 ≤ R) (big : ⌊R⌋₊ < v) (pr : v.Prime) : Q P R v = 1 := by
  unfold Q
  have h (r : ℕ) (hr : r ∈ sieveAtoms P R) : r.gcd v = 1 := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hr).1
    exact (pr.coprime_iff_not_dvd.mpr (fun dvd => big.not_ge ((Nat.le_of_dvd lo dvd).trans hi))).symm
  apply (div_eq_one_iff_eq (mass_pos P hR).ne').mpr
  refine sum_congr rfl fun r hr => ?_
  simp [h r hr]

theorem prime_le_square (P : ℕ) (hR : 1 ≤ R) (big : ⌊R⌋₊ < v) : prime v ≤ (Q P R v)^2 := by
  by_cases pr : v.Prime
  · simp [prime,pr,at_prime P hR big pr]
  · simpa [prime,pr] using sq_nonneg (Q P R v)

theorem expansion (P : ℕ) (R : ℝ) (v : ℕ) :
    Q P R v = ∑ d ∈ Icc 1 ⌊R⌋₊, if d ∣ v then coeff P R d else 0 := by
  unfold Q
  calc
    _ = (∑ r ∈ sieveAtoms P R, (r.totient:ℝ)⁻¹ *
         ∑ d ∈ Icc 1 ⌊R⌋₊, if d ∣ r ∧ d ∣ v then
           ((ArithmeticFunction.moebius d : ℤ):ℝ) * d else 0) / sieveMass P R := by
        congr 1
        apply sum_congr rfl
        intro r hr
        rw [coordinate_transform v (mem_filter.mp hr).2.1 (mem_Icc.mp (mem_filter.mp hr).1).2]
    _ = _ := by
        simp_rw [mul_sum]
        rw [sum_comm,sum_div]
        apply sum_congr rfl
        intro d _
        by_cases dv : d ∣ v
        · rw [if_pos dv,coeff,sum_filter,mul_sum]
          congr 1
          apply sum_congr rfl
          intro r _
          by_cases dr : d ∣ r <;> simp [dv,dr,mul_comm]
        · simp [dv]

private theorem atom_charge (P : ℕ) (R : ℝ) (d : ℕ) :
    (d:ℝ) * (∑ r ∈ (sieveAtoms P R).filter (d ∣ ·), (r.totient:ℝ)⁻¹) ≤ sieveMass P R := by
  let S := (sieveAtoms P R).filter (d ∣ ·)
  let J := S ×ˢ d.divisors
  let g := fun z : ℕ × ℕ => z.1/z.2
  have facts (z : ℕ × ℕ) (hz : z ∈ J) :
      z.2 ∣ d ∧ d ∣ z.1 ∧ z.2 * g z = z.1 ∧ z.2.Coprime (g z) ∧ g z ∈ sieveAtoms P R := by
    obtain ⟨r,t⟩ := mem_product.mp hz
    obtain ⟨a,b⟩ := mem_filter.mp r
    obtain ⟨l,sq,cp⟩ := mem_filter.mp a
    have rp := (mem_Icc.mp l).1
    have dv := (Nat.mem_divisors.mp t).1
    have eq : z.2 * g z = z.1 := Nat.mul_div_cancel' (dv.trans b)
    have gd : g z ∣ z.1 := ⟨z.2,by rw [mul_comm,eq]⟩
    have gp : 0 < g z := Nat.pos_of_dvd_of_pos gd rp
    exact ⟨dv,b,eq,Nat.coprime_of_squarefree_mul (eq ▸ sq),
      mem_filter.mpr ⟨mem_Icc.mpr ⟨gp,(Nat.le_of_dvd rp gd).trans (mem_Icc.mp l).2⟩,
        sq.squarefree_of_dvd gd,cp.of_dvd_right gd⟩⟩
  have aux (a b : ℕ × ℕ) (ha : a ∈ J) (hb : b ∈ J) (eq : g a = g b) : a.2 ∣ b.2 := by
    obtain ⟨dv,_,_,cp,_⟩ := facts a ha
    obtain ⟨_,hd,mul,_,_⟩ := facts b hb
    apply cp.dvd_of_dvd_mul_right
    rw [eq,mul]
    exact dv.trans hd
  have inj : Set.InjOn g ↑J := by
    intro a ha b hb eq
    have h := Nat.dvd_antisymm (aux a b ha hb eq) (aux b a hb ha eq.symm)
    refine Prod.ext ?_ h
    rw [← (facts a ha).2.2.1,← (facts b hb).2.2.1,h,eq]
  have sub : J.image g ⊆ sieveAtoms P R := image_subset_iff.mpr fun z hz => (facts z hz).2.2.2.2
  calc
    _ = ∑ z ∈ J, (z.2.totient:ℝ)*(z.1.totient:ℝ)⁻¹ := by
      rw [mul_sum,sum_product]
      refine sum_congr rfl fun r _ => ?_
      dsimp only
      rw [← sum_mul,← Nat.cast_sum,Nat.sum_totient]
    _ = ∑ q ∈ J.image g, (q.totient:ℝ)⁻¹ := by
      rw [sum_image inj]
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨_,_,eq,cp,_⟩ := facts z hz
      have tot := Nat.totient_mul cp
      rw [eq] at tot
      have h : (0:ℝ) < z.2.totient := by
        have tz : 0 < z.2 := Nat.pos_of_mem_divisors (mem_product.mp hz).2
        exact_mod_cast Nat.totient_pos.mpr tz
      rw [tot,Nat.cast_mul,mul_inv]
      field_simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem coeff_bound (P : ℕ) (hR : 1 ≤ R) (d : ℕ) : |coeff P R d| ≤ 1 := by
  have mu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  rw [coeff,abs_div,abs_of_pos (mass_pos P hR),div_le_one (mass_pos P hR),mul_assoc,abs_mul]
  have nn : 0 ≤ (d:ℝ)*(∑ r ∈ (sieveAtoms P R).filter (d ∣ ·), (r.totient:ℝ)⁻¹) :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)
  rw [abs_of_nonneg nn]
  exact (mul_le_of_le_one_left nn mu).trans (atom_charge P R d)

theorem coeff_total (P : ℕ) (hR : 1 ≤ R) :
    (∑ d ∈ Icc 1 ⌊R⌋₊, |coeff P R d|) ≤ R := by
  calc
    _ ≤ ∑ _d ∈ Icc 1 ⌊R⌋₊, (1:ℝ) := sum_le_sum fun d _ => coeff_bound P hR d
    _ = (⌊R⌋₊:ℝ) := by simp
    _ ≤ R := Nat.floor_le (by linarith)

theorem square_expansion (P : ℕ) (R : ℝ) (v : ℕ) :
    (Q P R v)^2 = ∑ d ∈ Icc 1 ⌊R⌋₊, ∑ e ∈ Icc 1 ⌊R⌋₊,
      if Nat.lcm d e ∣ v then coeff P R d * coeff P R e else 0 := by
  rw [expansion,sq,sum_mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  by_cases hd : d ∣ v <;> by_cases he : e ∣ v <;> simp [Nat.lcm_dvd_iff,hd,he]

theorem square_variation (P : ℕ) (hR : 1 ≤ R) :
    (∑ d ∈ Icc 1 ⌊R⌋₊, ∑ e ∈ Icc 1 ⌊R⌋₊, |coeff P R d * coeff P R e|) ≤ R^2 := by
  simp_rw [abs_mul]
  rw [← sum_mul_sum]
  exact (sq _).symm.le.trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (coeff_total P hR) _)

/-- In the full weighted prime-pair sum, both marked Selberg coordinates
can be erased before the independent auxiliary square is inserted. -/
theorem pair_majorant {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ}
    (s : System A P) (l : (ι → ℕ) → ℝ) (i j : ι)
    {T L U : ℕ} (hT : T ≤ L) (hR : 1 ≤ R) (hL : ⌊R⌋₊ ≤ L) :
    (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n *
      prime (form A i n) * prime (form A j n)) ≤
    ∑ n ∈ Icc L U, presieve P n * weight A (marked T P i j) l n *
      prime (form A i n) * (Q P R (form A j n))^2 := by
  refine sum_le_sum fun n hn => ?_
  have lo := (mem_Icc.mp hn).1
  have big : ⌊R⌋₊ < form A j n :=
    Nat.lt_succ_of_le ((hL.trans lo).trans (Nat.le_mul_of_pos_left n (s.slope j)))
  have nn : 0 ≤ presieve P n * weight A (marked T P i j) l n * prime (form A i n) := by
    unfold presieve weight prime
    split_ifs <;> positivity
  by_cases pi : Nat.Prime (form A i n)
  · by_cases pj : Nat.Prime (form A j n)
    · rw [erase_pair s l (hT.trans lo) pi pj]
      exact mul_le_mul_of_nonneg_left (prime_le_square P hR big) nn
    · rw [show prime (form A j n) = 0 by simp [prime,pj],mul_zero]
      exact mul_nonneg nn (sq_nonneg _)
  · simp [prime,pi]

end
end Erdos287.Scheme11SelbergAux
