import Erdos287.Scheme15Divisor

/-! Multiplicity control for ordered factorizations in a sparse set. -/
namespace Erdos287.Scheme15Pool
open Real Filter Finset
noncomputable section
set_option maxHeartbeats 800000

theorem quadruple_count :
    ∀ᶠ M : ℕ in atTop, ∀ (L : Finset ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ)),
      (∀ z ∈ S, 0 < z.1*z.2.1*z.2.2.1*z.2.2.2 ∧ z.1*z.2.1*z.2.2.1*z.2.2.2 ≤ M) →
      (∀ z ∈ S, z.1*z.2.1*z.2.2.1*z.2.2.2 ∈ L) →
      (S.card:ℝ) ≤ (L.card:ℝ) * M^((1:ℝ)/40) := by
  filter_upwards [divisor_bound (by norm_num : (0:ℝ)<1/160)] with M bd
  intro L S good inside
  let T := fun n : ℕ => n.divisors ×ˢ (n.divisors ×ˢ (n.divisors ×ˢ n.divisors))
  let R := L.filter (fun n => n ≤ M)
  have sub : S ⊆ R.biUnion T := by
    rintro ⟨a,b,c,d⟩ h
    have f : 0<a*b*c*d ∧ a*b*c*d ≤ M := good _ h
    refine mem_biUnion.mpr ⟨a*b*c*d,mem_filter.mpr ⟨inside _ h,f.2⟩,?_⟩
    have nz : a*b*c*d ≠ 0 := f.1.ne'
    simp only [T,mem_product,Nat.mem_divisors]
    exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,nz⟩,
      ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,nz⟩,
      ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,nz⟩,dvd_mul_left _ _,nz⟩
  have ub : (S.card:ℝ) ≤ ∑ n ∈ R, ((T n).card:ℝ) :=
    by exact_mod_cast (card_le_card sub).trans card_biUnion_le
  refine ub.trans ((sum_le_sum (s:=R) (g:=fun _ => (M:ℝ)^((1:ℝ)/40)) ?_).trans ?_)
  · intro n hn
    have h := bd n (mem_filter.mp hn).2
    simp only [T,card_product,Nat.cast_mul]
    rw [show (1:ℝ)/40 = (1/160)*↑(4:ℕ) by norm_num,Real.rpow_mul_natCast (by positivity)]
    convert pow_le_pow_left₀ (by positivity) h 4 using 1
    ring
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (by positivity)

end
end Erdos287.Scheme15Pool
