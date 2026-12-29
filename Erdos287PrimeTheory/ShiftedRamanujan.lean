import Erdos287PrimeTheory.ShiftedSingularSeries
import TauCeti.NumberTheory.CircleMethod.RamanujanSum

/-! The truncated prime-density sum at a shifted rational-arc frequency. -/
open Finset
open scoped Classical BigOperators
namespace Erdos287PrimeTheory.ShiftedPairVariance.SingularSeries
noncomputable section

def reducedDen (b : ℕ) := b/b.gcd 2
def density (b : ℕ) : ℝ := (ArithmeticFunction.moebius b:ℝ)/b.totient

private theorem change_order {G : Type*} [AddCommMonoid G] (M : ℕ) (f : ℕ → ℕ → G) :
    ∑ b ∈ Icc 1 M, (∑ k ∈ b.divisors, f k (b/k)) =
    ∑ k ∈ Icc 1 M, ∑ m ∈ Icc 1 (M/k), f k m := by
  have eqdiv (b : ℕ) (hb : b ∈ Icc 1 M) :
      b.divisors = (Icc 1 M).filter (fun k => k ∣ b) := by
    have hh := mem_Icc.mp hb
    ext k
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun ⟨hk,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hk hh.1,(Nat.le_of_dvd hh.1 hk).trans hh.2⟩,hk⟩,
           fun ⟨_,hk⟩ => ⟨hk,by omega⟩⟩
  calc
    _ = ∑ b ∈ Icc 1 M, ∑ k ∈ Icc 1 M, if k ∣ b then f k (b/k) else 0 := by
      apply sum_congr rfl
      intro b hb
      rw [eqdiv b hb, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      have pos := (mem_Icc.mp hk).1
      rw [← sum_filter]
      have hs : (Icc 1 M).filter (fun b => k ∣ b) = (Icc 1 (M/k)).image (k*·) := by
        ext b
        rw [mem_filter,mem_image,mem_Icc]
        constructor
        · rintro ⟨⟨bp,bM⟩,⟨m,rfl⟩⟩
          exact ⟨m,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left bp,
            (Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using bM)⟩,rfl⟩
        · rintro ⟨m,hm,rfl⟩
          obtain ⟨mp,mM⟩ := mem_Icc.mp hm
          exact ⟨⟨Nat.mul_pos pos mp,by simpa only [mul_comm] using (Nat.le_div_iff_mul_le pos).mp mM⟩,
            dvd_mul_right _ _⟩
      rw [hs,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pos e)]
      apply sum_congr rfl
      intro m _
      rw [Nat.mul_div_cancel_left _ pos]

private theorem coefficient (h : ℤ) (oh : Odd h) (k m : ℕ) :
    (if (k:ℤ) ∣ h then (k:ℝ)*(ArithmeticFunction.moebius m:ℝ)*density (k*m)*density (reducedDen (k*m)) else 0)
    = if Odd k ∧ Squarefree k ∧ (k:ℤ) ∣ h then
      (if k.Coprime m then ((k:ℝ)/k.totient^2)*summand m else 0) else 0 := by
  by_cases kd : (k:ℤ) ∣ h
  · have ok : Odd k := by
      by_contra hn
      have he := Nat.even_or_odd k
      obtain ⟨u,hu⟩ := he.resolve_right hn
      obtain ⟨v,hv⟩ := kd
      obtain ⟨z,hz⟩ := oh
      rw [hu] at hv
      push_cast at hv
      have : (2:ℤ) ∣ h := ⟨(u:ℤ)*v, by rw [hv]; ring⟩
      omega
    by_cases hm : k.Coprime m
    · by_cases sk : Squarefree k
      · let l := reducedDen m
        have d2 := Nat.coprime_two_right.mpr ok
        have red : reducedDen (k*m) = k*l := by
          unfold reducedDen l
          rw [Nat.Coprime.gcd_mul_left_cancel m d2,Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]
          rfl
        have hl : k.Coprime l := hm.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m 2))
        have sqk : (ArithmeticFunction.moebius k:ℝ)^2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree sk
        have elig : Odd k ∧ Squarefree k ∧ (k:ℤ) ∣ h := ⟨ok,sk,kd⟩
        simp only [if_pos kd,if_pos elig,if_pos hm,red,density,summand,
          Nat.totient_mul hm, Nat.totient_mul hl,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hm,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hl,Int.cast_mul,Nat.cast_mul]
        change _ = ((k:ℝ)/k.totient^2)*
          ((ArithmeticFunction.moebius m:ℝ)^2 * (ArithmeticFunction.moebius l:ℝ)/(m.totient*l.totient))
        rw [← one_mul (((k:ℝ)/k.totient^2)*_), ← sqk]
        simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
        ring
      · have nons : ¬ Squarefree (k*m) := fun h => sk h.of_mul_left
        simp [kd,sk,density,ArithmeticFunction.moebius_eq_zero_of_not_squarefree nons]
    · have nons : ¬ Squarefree (k*m) := fun h => hm (Nat.coprime_of_squarefree_mul h)
      simp [kd,hm,density,ArithmeticFunction.moebius_eq_zero_of_not_squarefree nons]
  · simp [kd]

/-- The actual reduced-residue phase sum equals the positive divisor expansion. -/
theorem ramanujan_density_sum (M : ℕ) (h : ℤ) (oh : Odd h) :
    (∑ b ∈ Icc 1 M, TauCeti.ramanujanSum b (-h) *
      ((density b:ℝ):ℂ) * (density (reducedDen b):ℝ)) = (divisorSeries M h:ℂ) := by
  let f (k m : ℕ) : ℝ := if (k:ℤ) ∣ h then
      (k:ℝ)*(ArithmeticFunction.moebius m:ℝ)*density (k*m)*density (reducedDen (k*m)) else 0
  have hb (b : ℕ) :
      TauCeti.ramanujanSum b (-h) * ((density b:ℝ):ℂ) * (density (reducedDen b):ℝ) =
      ((∑ k ∈ b.divisors, f k (b/k) : ℝ):ℂ) := by
    rw [TauCeti.ramanujanSum_neg,TauCeti.ramanujanSum_eq_sum_divisors,sum_filter,
      sum_mul,sum_mul,Complex.ofReal_sum]
    apply sum_congr rfl
    intro k hk
    have e : k*(b/k)=b := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
    by_cases kd : (k:ℤ) ∣ h <;> simp [f,kd,e]
  simp_rw [hb]
  rw [← Complex.ofReal_sum,change_order]
  congr 1
  unfold divisorSeries
  rw [sum_filter]
  apply sum_congr rfl
  intro k hk
  unfold f
  simp_rw [coefficient h oh]
  by_cases elig : Odd k ∧ Squarefree k ∧ (k:ℤ) ∣ h
  · simp only [if_pos elig,coprimeSum,mul_sum,sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases hm : k.Coprime m <;> simp [hm]
  · simp [elig]

end
end Erdos287PrimeTheory.ShiftedPairVariance.SingularSeries
