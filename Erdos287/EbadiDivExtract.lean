import Erdos287.EbadiDivCore

/-! Smooth-part extraction and vanishing under arbitrary unitary weights. -/
namespace Erdos287.EbadiDiv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1300000


variable {U S : ℝ} {s a b r : ℕ}

theorem Rough.of_minFac (h : U < (b.minFac:ℝ)) : Rough U b :=
  fun _ hp pb => h.trans_le (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hp.one_lt pb))

theorem Rough.lower (h : Rough U b) (d : r ∣ b) (hr : 1 < r) : U < (r:ℝ) :=
  (h _ (Nat.minFac_prime hr.ne') (dvd_trans (Nat.minFac_dvd _) d)).trans_le
    (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)))

theorem term_extract (na : a ≠ 0) (le : (rad a:ℝ) ≤ U)
    (rough : Rough U b) (d : r ∣ b) (rp : 0 < r) :
    term U S (a*r) s = μ a * term U S r s := by
  have co : a.Coprime r := Nat.coprime_of_dvd fun _ hp pa pr =>
    (rough _ hp (dvd_trans pr d)).not_ge (small_prime_bound na le hp pa)
  unfold term
  rw [isMultiplicative_moebius.map_mul_of_coprime co]
  by_cases z : μ a = 0
  · simp [z]
  have al : (a:ℝ) ≤ U := by
    simpa [rad,Nat.prod_primeFactors_of_squarefree
      (moebius_ne_zero_iff_squarefree.mp z)] using le
  by_cases one : r = 1
  · have lo : 1 ≤ U := le_trans (show 1 ≤ (a:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr na) al
    simp [one,not_lt.mpr al,not_lt.mpr lo]
  have rl := rough.lower d (show 1 < r by omega)
  have ar := rl.trans_le (Nat.cast_le.mpr (Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero na)))
  rw [Nat.cast_mul] at ar
  simp [rl,ar,mul_ite,mul_assoc]

theorem smooth_part_extraction (na : a ≠ 0) (nb : b ≠ 0) (le : (rad a:ℝ) ≤ U)
    (rough : Rough U b) : K U S (a*b) = μ a * K U S b := by
  rw [K,K,Nat.sum_divisorsAntidiagonal' (term U S),Nat.sum_divisorsAntidiagonal' (term U S),
    Finset.mul_sum]
  have nab := mul_ne_zero na nb
  calc
    _ = ∑ s ∈ b.divisors, term U S (a*b/s) s := by
      symm
      apply sum_subset (Nat.divisors_subset_of_dvd nab (dvd_mul_left _ _))
      intro s hs miss
      have ds := Nat.dvd_of_mem_divisors hs
      have nz := (Nat.pos_of_mem_divisors hs).ne'
      have z : beta U s = 0 := by
        by_contra ne
        exact miss (Nat.mem_divisors.mpr
          ⟨(survives_coprime na le rough ds nz ne).symm.dvd_of_dvd_mul_left ds,nb⟩)
      simp [term,z]
    _ = _ := by
      refine sum_congr rfl fun s hs => ?_
      have ds := Nat.dvd_of_mem_divisors hs
      rw [Nat.mul_div_assoc a ds]
      exact term_extract na le rough (Nat.div_dvd_of_dvd ds)
        (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd ds) (Nat.pos_of_ne_zero nb))

theorem factor_vanishing (na : a ≠ 0) (le : (rad a:ℝ) ≤ U)
    (rough : Rough U b) (bad : ¬ Squarefree a) {d r s : ℕ}
    (h : d ∈ (a*b).divisors) (co : d.Coprime (a*b/d)) (md : μ d ≠ 0)
    (rs : (r,s) ∈ (a*b/d).divisorsAntidiagonal) : μ r * beta U s = 0 := by
  by_cases mr : μ r = 0
  · simp [mr]
  by_cases bs : beta U s = 0
  · simp [bs]
  obtain ⟨mul,nz⟩ := Nat.mem_divisorsAntidiagonal.mp rs
  change r*s = a*b/d at mul
  have full : d*r*s = a*b := by rw [mul_assoc,mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h)]
  have ds : s ∣ a*b := full ▸ dvd_mul_left s (d*r)
  have ns : s ≠ 0 := by rintro rfl; simp at mul; exact nz mul.symm
  have ad : a ∣ d*r :=
    (survives_coprime na le rough ds ns bs).dvd_of_dvd_mul_right
      (by rw [full]; exact dvd_mul_right _ _)
  have dr := Nat.Coprime.of_dvd_right (show r ∣ a*b/d by rw [← mul]; exact dvd_mul_right _ _) co
  have sf := (Nat.squarefree_mul dr).mpr ⟨moebius_ne_zero_iff_squarefree.mp md,
    moebius_ne_zero_iff_squarefree.mp mr⟩
  exact (bad (sf.squarefree_of_dvd ad)).elim

/-- A surviving inner product would put all of a inside the product
of two coprime squarefree factors. -/
theorem squareful_small_radical_vanishing (na : a ≠ 0) (le : (rad a:ℝ) ≤ U)
    (rough : Rough U b) (bad : ¬ Squarefree a) (w : ℕ → ℝ) :
    W U S w (a*b) = 0 := by
  unfold W
  apply sum_eq_zero
  intro d hd
  obtain ⟨h,co⟩ := mem_filter.mp hd
  by_cases md : μ d = 0
  · simp [md]
  have z : K U S (a*b/d) = 0 := by
    unfold K
    apply sum_eq_zero
    rintro ⟨r,s⟩ rs
    change term U S r s = 0
    have v := factor_vanishing na le rough bad h co md rs
    simp [term,v]
  simp [z]

end
end Erdos287.EbadiDiv
