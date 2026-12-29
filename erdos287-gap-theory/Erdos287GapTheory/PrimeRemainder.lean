import Erdos287GapTheory.ModulusMultiplicity
import Erdos287GapTheory.CoefficientBounds

namespace Erdos287GapTheory.AffineSieve
open Finset LocalModel ElliottHalberstamConjecture
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def eligible (m : ι) (v : DivisorPair ι) := compatible (lcms v.1 v.2) ∧ v.1 m=1 ∧ v.2 m=1
def eligiblePairs (m : ι) (T P : ℕ) : Finset (DivisorPair ι) :=
  ((support T P)×ˢ(support T P)).filter (eligible m)

theorem modulus_specs {T P : ℕ} {v : DivisorPair ι} (h₁ : v.1∈support T P) (h₂ : v.2∈support T P)
    (hc : compatible (lcms v.1 v.2)) :
    Squarefree (jointMod v) ∧ jointMod v≤T^2 ∧ (jointMod v).Coprime P ∧
    (jointMod v).totient=∏ i,(lcms v.1 v.2 i).totient := by
  let h := lcms v.1 v.2
  have tot (S : Finset ι) : (∏ i∈S,h i).totient=∏ i∈S,(h i).totient := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      have co : (h j).Coprime (∏ i∈S,h i) := Nat.coprime_prod_right_iff.mpr fun i hi => hc (fun eq => hj (eq ▸ hi))
      rw [prod_insert hj,prod_insert hj,Nat.totient_mul co,ih]
  have hbig : (∏ i,h i) ∣ (∏ i,v.1 i)*(∏ i,v.2 i) := by
    rw [← prod_mul_distrib]
    exact prod_dvd_prod_of_dvd _ _ fun i _ => Nat.lcm_dvd_mul _ _
  have pos (r : ι→ℕ) (hr : r∈support T P) : 0<∏ i,r i := Nat.pos_of_ne_zero (mem_filter.mp hr).2.2.2.ne_zero
  refine ⟨Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hn => Nat.coprime_iff_isRelPrime.mp (hc hn))
    (fun i _ => (lcm_factors h₁ h₂ i).1),?_,?_,tot univ⟩
  · rw [pow_two]
    exact (Nat.le_of_dvd (Nat.mul_pos (pos _ h₁) (pos _ h₂)) hbig).trans (Nat.mul_le_mul (mem_filter.mp h₁).2.1 (mem_filter.mp h₂).2.1)
  · exact ((mem_filter.mp h₁).2.2.1.mul_left (mem_filter.mp h₂).2.2.1).of_dvd_left hbig

/-- The entire finite prime moment, with its algebraic principal form and
the two endpoint errors grouped by squarefree modulus. -/
theorem projected_prime_remainder {q : ℕ→ℕ} {k W D₀ T N : ℕ} (hw : 0<W)
    (hdiv : Constellation.lcmSet (Constellation.D q k)∣W) (hTN : T≤N) (m : Constellation.D q k)
    (l : (Constellation.D q k→ℕ)→ℝ) {B : ℝ} (hB : 0≤B)
    (hl : ∀ d∈support T (preMod W D₀), |l d| ≤ B) :
    let P := preMod W D₀
    let S := support T P
    let A := fun i : Constellation.D q k => W/i.val
    let a := A m
    let U := a*(8*N/5)+1
    let L := a*N
    let D := a*P
    let K := Fintype.card (Constellation.D q k)
    let g := fun n => if (form A m n).Prime then (1:ℝ) else 0
    |(∑ n∈window N,(if P∣n then g n else 0)*weight A S l n) -
      (((U.primeCounting:ℝ)-L.primeCounting)/(D.totient:ℝ))*algebraic l (primeKernel m) T P| ≤
      B^2*∑ v∈(eligiblePairs m T P).image jointMod,
        (3*(K:ℝ))^v.primeFactors.card*(E U (D*v)+E L (D*v)) := by
  classical
  intro P S A a U L D K g
  letI : Nonempty (Constellation.D q k) := ⟨m⟩
  let M := fun (v : DivisorPair (Constellation.D q k)) => progressionMass N P A v.1 v.2 g
  let c := ((U.primeCounting:ℝ)-L.primeCounting)/(D.totient:ℝ)
  let err := fun (v : DivisorPair (Constellation.D q k)) => l v.1*l v.2*(M v-c*primeKernel m v.1 v.2)
  let H := eligiblePairs m T P
  have md := (Constellation.member_dvd m.property).trans hdiv
  have ha : 0<a := Nat.div_pos (Nat.le_of_dvd hw md) (Nat.pos_of_dvd_of_pos md hw)
  have hP : 0<P := Nat.mul_pos (prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp) (primorial_pos _)
  have hD := Nat.mul_pos ha hP
  have pset {v : DivisorPair (Constellation.D q k)} (hv : v∈H) :=
    And.intro (mem_product.mp (mem_filter.mp hv).1) (mem_filter.mp hv).2
  have sums : (∑ n∈window N,(if P∣n then g n else 0)*weight A S l n) -
      c*algebraic l (primeKernel m) T P = ∑ v∈H,err v := by
    rw [moment_expansion]; unfold algebraic
    change (∑ d∈S,∑ e∈S,l d*l e*progressionMass N P A d e g)-c*(∑ d∈S,∑ e∈S,l d*l e*primeKernel m d e) = _
    simp_rw [mul_sum,← sum_sub_distrib]
    rw [← sum_product' S S]; symm
    calc
      _ = ∑ v∈S×ˢS,err v := by
        apply sum_subset (filter_subset _ _); intro v hv hn
        have he : ¬eligible m v := fun he => hn (mem_filter.mpr ⟨hv,he⟩)
        have hzero : M v=0 := by
          unfold M progressionMass
          apply sum_eq_zero; intro n hn
          change (if P∣n ∧ ∀ i,lcms v.1 v.2 i∣form A i n then g n else 0) = 0
          by_cases hit : P∣n ∧ ∀ i,lcms v.1 v.2 i∣form A i n
          · rw [if_pos hit]; apply if_neg; intro pr
            have nN := (mem_Icc.mp hn).1
            have big : T<form A m n := by
              change T<a*n+1
              have H := Nat.le_mul_of_pos_left n ha; omega
            obtain ⟨hd,he'⟩ := mem_product.mp hv
            have below (r : Constellation.D q k→ℕ) (hr : r∈S) : r m<form A m n :=
              lt_of_le_of_lt (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hr).1 m)).2 big
            exact he ⟨constellation_moduli hdiv _ n hit.2,prime_coordinate_trivial pr (below _ hd) (below _ he') (hit.2 m)⟩
          · exact if_neg hit
        simp only [err,hzero,primeKernel,if_neg (show ¬(compatible (lcms v.1 v.2) ∧ v.1 m=1 ∧ v.2 m=1) from he),mul_zero,sub_zero]
      _ = _ := sum_congr rfl (fun v _ => by dsimp only [err,M]; ring)
  rw [sums]
  apply group_moduli H (fun v hv => ⟨(pset hv).1.1,(pset hv).1.2,(pset hv).2.1⟩) err _ (sq_nonneg B)
  · intro Q hQ
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hQ
    have hs := modulus_specs (pset hv).1.1 (pset hv).1.2 (pset hv).2.1
    have H₀ := Nat.mul_pos hD (Nat.pos_of_ne_zero hs.1.ne_zero)
    exact add_nonneg (count_error_minorant H₀) (count_error_minorant H₀)
  · intro v hv
    obtain ⟨⟨hd,he⟩,hc,hm,hm'⟩ := pset hv
    obtain ⟨hs,_,cop,tot⟩ := modulus_specs hd he hc
    have cA : a.Coprime (jointMod v) := Nat.coprime_of_dvd fun p hp hv₁ hv₂ =>
      (hp.dvd_iff_not_coprime.mp (prime_dvd_preMod hp hw.ne' (Or.inl (hv₁.trans (Nat.div_dvd_of_dvd md)))))
        (cop.of_dvd_left hv₂)
    have cD : D.Coprime (jointMod v) := cA.mul_left cop.symm
    have H := tree_prime_window (N:=N) hw hdiv m hd he hc hm hm'
    have fac : (a*(P*jointMod v)).totient=D.totient*∏ i,(lcms v.1 v.2 i).totient := by
      rw [← Nat.mul_assoc,Nat.totient_mul cD,tot]
    have ker : ((U.primeCounting:ℝ)-L.primeCounting)/((a*(P*jointMod v)).totient:ℝ) =
        c*primeKernel m v.1 v.2 := by
      rw [primeKernel,if_pos ⟨hc,hm,hm'⟩,fac,Nat.cast_mul,Nat.cast_prod]; dsimp only [c]; simp [div_eq_mul_inv]; ring
    change |M v-((U.primeCounting:ℝ)-L.primeCounting)/((a*(P*jointMod v)).totient:ℝ)| ≤ _ at H
    rw [ker,← Nat.mul_assoc] at H
    dsimp only [err]; rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul (hl _ hd) (hl _ he) (abs_nonneg _) hB) H (abs_nonneg _) (mul_nonneg hB hB)
/-- The endpoint sum in the complete prime-moment error satisfies
weighted Bombieri--Vinogradov with precisely these squarefree moduli. -/
theorem eligible_moduli_BV (A : ℝ) (hA : 0<A) :
    ∃ C>0, ∀ (m : ι) (x T P D : ℕ), 2<x → 0<D →
      D*T^2≤⌊(x:ℝ)^(49/100:ℝ)⌋₊ → D*T^2≤x →
      let k := 3*Fintype.card ι
      (∑ q∈(eligiblePairs m T P).image jointMod,
        (k:ℝ)^q.primeFactors.card*E x (D*q)) ≤
        Real.sqrt ((C*x/(Real.log x)^A)*(3*x*(harmonic (T^2):ℝ)^(2*k^2))) := by
  obtain ⟨C,hC,bv⟩ := squarefree_weighted_BV A hA (3*Fintype.card ι)
  refine ⟨C,hC,?_⟩
  intro m x T P D hx hD hcut hlen k
  let S := (eligiblePairs m T P).image jointMod
  have info (q : ℕ) (hq : q∈S) : Squarefree q ∧ q≤T^2 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    obtain ⟨hh,hv'⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp hh
    have H := modulus_specs h₁ h₂ hv'.1
    exact ⟨H.1,H.2.1⟩
  have H := bv x hx D (T^2) hD S (fun q hq => mem_Icc.mpr ⟨Nat.pos_of_ne_zero (info q hq).1.ne_zero,(info q hq).2⟩)
    (fun q hq => (info q hq).1)
    (fun q hq => mem_Icc.mpr ⟨Nat.mul_pos hD (Nat.pos_of_ne_zero (info q hq).1.ne_zero),(Nat.mul_le_mul_left D (info q hq).2).trans hcut⟩)
    (fun q hq => (Nat.mul_le_mul_left D (info q hq).2).trans hlen)
  have J := Real.sqrt_le_sqrt H
  rw [Real.sqrt_sq_eq_abs] at J
  simpa [S,k,mul_comm] using (le_abs_self _).trans J
end
end Erdos287GapTheory.AffineSieve
