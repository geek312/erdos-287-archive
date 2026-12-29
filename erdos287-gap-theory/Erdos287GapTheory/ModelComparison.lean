import Erdos287GapTheory.ArithmeticCube
import Erdos287GapTheory.OrdinaryMoment
import Erdos287GapTheory.SliceBound

namespace Erdos287GapTheory.AffineSieve.Transfer
open Finset LocalModel Ordinary PrimeConditioned Maynard.Cube
open scoped Classical
noncomputable section

private theorem mass_positive (P : ℕ) {R : ℝ} (hR : 1≤R) : 0<sieveMass P R := by
  apply sum_pos' (fun _ _ => by positivity)
  exact ⟨1,by simp [Nat.one_le_floor_iff _|>.mpr hR],by simp⟩

private theorem point_in_cube {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℕ} {R : ℝ}
    (hR : 1<R) {r : ι→ℕ} (hr : r∈atomBox ι P R) : inCube (logPoint R r) := by
  intro i
  obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hr i)).1
  have ha : (1:ℝ)≤r i := by exact_mod_cast a
  exact ⟨div_nonneg (Real.log_nonneg ha) (Real.log_pos hR).le,
    (div_le_one (Real.log_pos hR)).mpr (Real.log_le_log (by linarith) ((Nat.le_floor_iff (by linarith : 0≤R)).mp b))⟩

private theorem witness_value (x : Point (Fin 400)) (hx : inCube x) : |testF x|≤10^61 := by
  simpa only [Function.update_eq_self] using (Slice.witness_slice_400 x hx 0 (hx 0)).value

private theorem divide_estimate {x y G C : ℝ} {k : ℕ} (hG : 0<G) (h : |x-y|≤G^k*C) :
    |x/G^k-y/G^k|≤C := by
  rw [← sub_div,abs_div,abs_of_pos (pow_pos hG _),div_le_iff₀ (pow_pos hG _)]
  simpa only [mul_comm C] using h

theorem ordinary_box_estimate {W d : ℕ} (hW : W≠0) (hd : 0<d) {R : ℝ} (hR : 1<R)
    (roots : Roots (Fin 400) ⌊R⌋₊ (preMod W (d+1))) (inj : ∀ p,Function.Injective (roots p)) :
    let P := preMod W (d+1)
    let G := sieveMass P R
    let y := fun r : Fin 400→ℕ => testF (logPoint R r)
    |modelMean full (fun x => Z roots y x^2)/G^400 - boxSum P R G (phiI (ι:=Fin 400))| ≤
       (10^61:ℝ)^2*((160000*Real.exp 160000+79800)/d) := by
  intro P G y
  let D := diagonal y ⌊R⌋₊ P
  have hG := mass_positive P hR.le
  have hy (r) (hr : r∈support ⌊R⌋₊ P) : |y r|≤10^61 :=
    witness_value _ (point_in_cube hR (support_box.mp hr).1)
  have H := ordinary_tail hW hd roots inj (show (0:ℝ)≤10^61 by positivity) hy
  have Gfloor : sieveMass P (⌊R⌋₊:ℝ)=G := by simp [G,sieveMass]
  change |_-D|≤_* (sieveMass P (⌊R⌋₊:ℝ))^_ * _ at H
  rw [Gfloor,Fintype.card_fin] at H
  have H₁ : |modelMean full (fun x => Z roots y x^2)/G^400 - D/G^400| ≤ (10^61:ℝ)^2*(160000*Real.exp 160000/d) := by
    apply divide_estimate hG; convert H using 1 <;> push_cast <;> norm_num <;> ring
  have H₂ := ordinary_diagonal_removal (k:=400) hW hd hR (sq_nonneg (10^61:ℝ)) (fun r hr => by
    rw [phiI,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (witness_value _ (point_in_cube hR hr)) _)
  have eq : D/G^400=∑ r∈support (ι:=Fin 400) ⌊R⌋₊ P, phiI (logPoint R r)*(∏ i,atomProb P R (r i)) := by
    unfold D diagonal; rw [sum_div]; apply sum_congr rfl; intro r _
    simp only [atomProb,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,phiI,y,mul_div_assoc,G]
  apply (abs_sub_le _ (D/G^400) _).trans
  have h₂ : |D/G^400-boxSum P R G (phiI (ι:=Fin 400))|≤(10^61:ℝ)^2*79800/d := by
    rw [abs_sub_comm,eq]
    simpa [boxSum,atomProb,P,G,D,y] using H₂
  exact (add_le_add H₁ h₂).trans_eq (by ring)

theorem prime_box_estimate {W d : ℕ} (hW : W≠0) (hd : 0<d) {R : ℝ} (hR : 1<R)
    (m : Fin 400) (roots : Roots (Fin 400) ⌊R⌋₊ (preMod W (d+1))) (inj : ∀ p,Function.Injective (roots p)) :
    let P := preMod W (d+1)
    let G := sieveMass P R
    let y := fun r : Fin 400→ℕ => testF (logPoint R r)
    |modelMean (sifted roots m) (fun x => Z roots y x^2)/G^401 - boxSum P R G (marginalProduct m)| ≤
       (10^61:ℝ)^2*((319200*Real.exp 319200+160801)/d) := by
  intro P G y
  let D := projectedDiagonal m y ⌊R⌋₊ P
  have hG := mass_positive P hR.le
  have hy (r) (hr : r∈support ⌊R⌋₊ P) : |y r|≤10^61 :=
    witness_value _ (point_in_cube hR (support_box.mp hr).1)
  have H := conditioned_tail hW hd m roots inj (show (0:ℝ)≤10^61 by positivity) hy
  have card : Fintype.card (Remaining m)=399 := by
    simpa using (Fintype.card_congr (finSuccAboveEquiv m)).symm
  have Gfloor : sieveMass P (⌊R⌋₊:ℝ)=G := by simp [G,sieveMass]
  change |_-D|≤_* (sieveMass P (⌊R⌋₊:ℝ))^_ * _ at H
  rw [Gfloor,card] at H
  have H₁ : |modelMean (sifted roots m) (fun x => Z roots y x^2)/G^401-D/G^401|≤(10^61:ℝ)^2*(319200*Real.exp 319200/d) := by
    apply divide_estimate hG; convert H using 1 <;> push_cast <;> norm_num <;> ring
  have H₂ := folded_removal m hW hd hR (sq_nonneg (10^61:ℝ)) (fun r hr => by
    have cube := point_in_cube hR hr
    unfold marginalProduct phiJ
    rw [abs_mul,pow_two]
    exact mul_le_mul (witness_value _ (fun i => cube (some i))) (witness_value _ (fun i => cube (secondSlot m i))) (abs_nonneg _) (by positivity))
  apply (abs_sub_le _ (D/G^401) _).trans
  have h₂ : |D/G^401-boxSum P R G (marginalProduct m)|≤(10^61:ℝ)^2*(160801/d) := by
    rw [abs_sub_comm]
    convert H₂ using 1 <;> simp [boxSum,atomProb,P,G,D,y] <;> norm_num
  exact (add_le_add H₁ h₂).trans_eq (by ring)

def abelError (h P : ℕ) (R C : ℝ) :=
  let L := residueDensity P*Real.log R
  let w := fun a : sieveAtoms P R => (a.val.totient:ℝ)⁻¹/L
  (∑ j∈range h,(∑ a,w a)^j)*(((2+Real.log P)*Real.exp 4)*(1+Real.log P)^2/Real.log R*C)

private theorem scale_error {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ℕ) (R G L : ℝ)
    (f : Point ι→ℝ) {n : ℕ} (hn : Fintype.card ι=n) {M A I E : ℝ}
    (hg : 0<G) (hl : 0≤L) (h : |M/G^n-boxSum P R G f|≤A) (hb : |boxSum P R L f-I|≤E) :
    |M/L^n-I|≤(G/L)^n*A+E := by
  have fac : M/L^n=(G/L)^n*(M/G^n) := by rw [div_pow]; field_simp [hg.ne']
  rw [fac]
  apply (abs_sub_le _ (boxSum P R L f) _).trans
  apply add_le_add _ hb
  rw [box_scale P R G L hg.ne' f,hn,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (div_nonneg hg.le hl) _)]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (div_nonneg hg.le hl) _)

private theorem pre_pos (W D : ℕ) : 0<preMod W D :=
  Nat.mul_pos (prod_pos (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)) (primorial_pos _)

/-- A finite, uniform-in-the-tree estimate for the ordinary local model at
the natural Maynard scale, with its true Lebesgue main term. -/
theorem ordinary_model_to_I : ∃ C : ℝ, 0≤C ∧ ∀ {W d : ℕ}, W≠0 → 0<d →
    ∀ {R : ℝ}, 1<R → ∀ roots : Roots (Fin 400) ⌊R⌋₊ (preMod W (d+1)),
    (∀ p,Function.Injective (roots p)) →
    let P := preMod W (d+1)
    let L := residueDensity P*Real.log R
    let y := fun r : Fin 400→ℕ => testF (logPoint R r)
    |modelMean full (fun x => Z roots y x^2)/L^400-realI|≤
      (sieveMass P R/L)^400*((10^61:ℝ)^2*((160000*Real.exp 160000+79800)/d)) + abelError 400 P R C := by
  obtain ⟨C,hC,H⟩ := ordinary_abel
  refine ⟨C,hC,?_⟩
  intro W d hW hd R hR roots hi P L y
  exact scale_error P R _ L (phiI (ι:=Fin 400)) (Fintype.card_fin _) (mass_positive P hR.le)
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_pos hR).le)
    (ordinary_box_estimate hW hd hR roots hi) (H (pre_pos W _) hR)

/-- Corresponding estimate for the conditioned model, including its
401-dimensional two-free-coordinate Lebesgue main term. -/
theorem prime_model_to_J (m : Fin 400) : ∃ C : ℝ, 0≤C ∧ ∀ {W d : ℕ}, W≠0 → 0<d →
    ∀ {R : ℝ}, 1<R → ∀ roots : Roots (Fin 400) ⌊R⌋₊ (preMod W (d+1)),
    (∀ p,Function.Injective (roots p)) →
    let P := preMod W (d+1)
    let L := residueDensity P*Real.log R
    let y := fun r : Fin 400→ℕ => testF (logPoint R r)
    |modelMean (sifted roots m) (fun x => Z roots y x^2)/L^401-realJ m|≤
      (sieveMass P R/L)^401*((10^61:ℝ)^2*((319200*Real.exp 319200+160801)/d)) + abelError 401 P R C := by
  obtain ⟨C,hC,H⟩ := marginal_abel m
  refine ⟨C,hC,?_⟩
  intro W d hW hd R hR roots hi P L y
  exact scale_error P R _ L (marginalProduct m) (by simp : Fintype.card (Option (Fin 400))=401) (mass_positive P hR.le)
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_pos hR).le)
    (prime_box_estimate hW hd hR m roots hi) (H (pre_pos W _) hR)
end
end Erdos287GapTheory.AffineSieve.Transfer
