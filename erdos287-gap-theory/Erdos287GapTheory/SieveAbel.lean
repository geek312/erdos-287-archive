import Erdos287GapTheory.SieveNormalization

namespace Erdos287GapTheory.AffineSieve
open Finset MeasureTheory

/-- Abel summation on the unit interval for a finite collection of atoms.
The test derivative is bounded by L and the cumulative discrepancy by E. -/
theorem atomic_abel {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hz : ∀ i∈s, z i ∈ Set.Icc 0 1) (f g : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    {L E : ℝ} (hE : 0≤E) (hL : ∀ x ∈ Set.Icc 0 1, |g x|≤L)
    (hD : ∀ u ∈ Set.Icc 0 1, |(∑ i∈s, if z i≤u then w i else 0)-u|≤E) :
    |(∑ i∈s, w i*f (z i)) - ∫ x in (0:ℝ)..1, f x| ≤ E*(|f 1|+L) := by
  classical
  let D := fun u : ℝ => ∑ i∈s, if z i≤u then w i else 0
  let term := fun i => (Set.Ici (z i)).indicator (fun u => w i*g u)
  have hterm (i : ι) : IntervalIntegrable (term i) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply Integrable.indicator _ measurableSet_Ici
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((hg.const_mul (w i)).intervalIntegrable 0 1)
  have hfac (u : ℝ) : (∑ i∈s, term i u) = D u*g u := by
    dsimp [D]; rw [sum_mul]; apply sum_congr rfl
    intro i _; simp only [term,Set.indicator,Set.mem_Ici]; split_ifs <;> simp
  have hint (i : ι) (hi : i∈s) : (∫ u in (0:ℝ)..1, term i u) = w i*(f 1-f (z i)) := by
    have H := hz i hi
    have inter : Set.Ici (z i) ∩ Set.Icc (0:ℝ) 1 = Set.Icc (z i) 1 := by
      ext u; simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Icc]; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,H.1.trans h.1,h.2⟩⟩
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    change (∫ u in Set.Icc (0:ℝ) 1, (Set.Ici (z i)).indicator (fun u => w i*g u) u) = _
    rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,inter,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le H.2,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hg.intervalIntegrable _ _)]
  have hstep : IntervalIntegrable (fun u => D u*g u) volume 0 1 := by
    simp_rw [← hfac]
    have he : (fun u => ∑ i∈s, term i u) = ∑ i∈s, term i := by
      funext u; simp only [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum s fun i _ => hterm i
  have hsum : (∫ u in (0:ℝ)..1, D u*g u) = (∑ i∈s, w i)*f 1 - ∑ i∈s, w i*f (z i) := by
    simp_rw [← hfac]
    rw [intervalIntegral.integral_finsetSum (fun i _ => hterm i)]
    simp_rw [sum_congr rfl hint]
    simp [mul_sub,sum_sub_distrib,sum_mul]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=f) (u':=g) (v:=id) (v':=fun _ => (1:ℝ)) (a:=0) (b:=1)
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn continuous_id.continuousOn
    (fun x _ => hf x) (fun x _ => hasDerivAt_id x) (hg.intervalIntegrable _ _) intervalIntegrable_const
  simp only [id_eq,mul_one,mul_zero,sub_zero] at hparts
  have herr : |∫ x in (0:ℝ)..1, (D x-x)*g x| ≤ E*L := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
      (f:=fun x => (D x-x)*g x) (C:=E*L) (by
        intro x hx
        have hu := Set.uIoc_of_le (zero_le_one : (0:ℝ)≤1) ▸ hx
        have hmem : x∈Set.Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hD x hmem) (hL x hmem) (abs_nonneg _) hE)
    simpa using hb
  have heq : (∫ x in (0:ℝ)..1, (D x-x)*g x) =
      (∫ x in (0:ℝ)..1, D x*g x) - ∫ x in (0:ℝ)..1, g x*x := by
    simp_rw [sub_mul]
    have hx : IntervalIntegrable (fun x => x*g x) volume 0 1 := (continuous_id.mul hg).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hstep hx]
    simp only [mul_comm]
  have hone := hD 1 ⟨zero_le_one,le_rfl⟩
  have D1 : (∑ i∈s, if z i≤1 then w i else 0) = ∑ i∈s, w i :=
    sum_congr rfl fun i hi => if_pos (hz i hi).2
  rw [D1] at hone
  have hlast : (∑ i∈s, w i*f (z i)) - (∫ x in (0:ℝ)..1, f x) =
      ((∑ i∈s, w i)-1)*f 1 - (∫ x in (0:ℝ)..1, (D x-x)*g x) := by
    rw [heq,hsum,hparts]; ring
  rw [hlast]
  apply (abs_sub _ _).trans
  rw [abs_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hone (abs_nonneg _)) herr

noncomputable def sieveAtoms (P : ℕ) (R : ℝ) : Finset ℕ :=
  (Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r ∧ P.Coprime r)

theorem sieve_abel {P : ℕ} (hp : 0<P) {R : ℝ} (hR : 1<R) (f g : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    {L : ℝ} (hL : ∀ x ∈ Set.Icc 0 1, |g x|≤L) :
    |(∑ r∈sieveAtoms P R, (r.totient:ℝ)⁻¹/(residueDensity P*Real.log R) *
        f (Real.log r/Real.log R)) - ∫ x in (0:ℝ)..1, f x| ≤
      (((2+Real.log P)*Real.exp 4)*(1+Real.log P)^2/Real.log R)*(|f 1|+L) := by
  have h0 := Real.log_pos hR
  have hR0 : 0<R := by linarith
  have hpL := Real.log_nonneg (show (1:ℝ)≤P by exact_mod_cast hp)
  apply atomic_abel (sieveAtoms P R) _ _ ?_ f g hf hg (by positivity) hL
  · intro u hu
    have hRu : R^u ≤ R := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR.le hu.2
    have he : (sieveAtoms P R).filter (fun r : ℕ => Real.log r/Real.log R ≤ u) =
        sieveAtoms P (R^u) := by
      ext r
      simp only [sieveAtoms,mem_filter,mem_Icc]
      by_cases hr : 1≤r
      · have hpos : (0:ℝ)<r := by exact_mod_cast hr
        have ht : Real.log r/Real.log R≤u ↔ r≤⌊R^u⌋₊ :=
          ((div_le_iff₀ h0).trans (Real.le_rpow_iff_log_le hpos hR0).symm).trans (Nat.le_floor_iff (Real.rpow_pos_of_pos hR0 u).le).symm
        rw [ht]
        have hm := Nat.floor_mono hRu
        constructor
        · exact fun h => ⟨⟨hr,h.2⟩,h.1.2⟩
        · exact fun h => ⟨⟨⟨hr,h.1.2.trans hm⟩,h.2⟩,h.1.2⟩
      · simp [hr]
    rw [← sum_filter,he,← sum_div]
    exact sieve_cdf hp hR hu.1
  · intro r hr
    obtain ⟨hr1,hr2⟩ := mem_Icc.mp (mem_filter.mp hr).1
    have h1 : 1≤(r:ℝ) := by exact_mod_cast hr1
    have h2 : (r:ℝ)≤R := (Nat.le_floor_iff hR0.le).mp hr2
    exact ⟨div_nonneg (Real.log_nonneg h1) h0.le,(div_le_one h0).mpr (Real.log_le_log (by linarith) h2)⟩

end Erdos287GapTheory.AffineSieve
