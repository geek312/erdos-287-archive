import Erdos287GapTheory.IntervalMoment
import Erdos287GapTheory.WeightedBV

namespace Erdos287GapTheory.AffineSieve
open Finset ElliottHalberstamConjecture LocalModel
open scoped Classical
noncomputable section

/-- Exact image of a residue class under the slope map. Its endpoints
are aN and a floor(8N/5)+1, with the lower endpoint excluded. -/
theorem dilated_prime_window (N a q v : ℕ) (ha : 0<a) :
    let r : ZMod (a*q) := (a*v+1:ℕ)
    let U := a*(8*N/5)+1
    let L := a*N
    ((window N).filter (fun n => n ≡ v [MOD q] ∧ (a*n+1).Prime)).card +
      L.primeCountingMod (a*q) r = U.primeCountingMod (a*q) r := by
  classical
  intro r U L
  let S := (window N).filter (fun n => n ≡ v [MOD q] ∧ (a*n+1).Prime)
  let V := (Ioc L U).filter (fun p : ℕ => p.Prime ∧ (p:ZMod (a*q))=r)
  let f := fun n : ℕ => a*n+1
  have inj : Function.Injective f := by intro k l H; exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel H)
  have eq : S.image f = V := by
    ext p; constructor
    · intro hp
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
      obtain ⟨hn,hc,hp⟩ := mem_filter.mp hn
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left a hlo),Nat.add_le_add_right (Nat.mul_le_mul_left a hhi) 1⟩,hp,?_⟩
      change ((a*n+1:ℕ):ZMod (a*q)) = ((a*v+1:ℕ):ZMod (a*q))
      rw [ZMod.natCast_eq_natCast_iff]; exact (hc.mul_left' a).add_right 1
    · intro h
      obtain ⟨hw,pr,hc⟩ := mem_filter.mp h
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hw
      have pos := pr.pos
      have hq : p-1 ≡ a*v [MOD a*q] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [Nat.sub_add_cancel pos]
        rw [← ZMod.natCast_eq_natCast_iff]; exact hc
      have dv : a∣p-1 := Nat.modEq_zero_iff_dvd.mp
        ((hq.of_dvd (dvd_mul_right a q)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a v)))
      let n := (p-1)/a
      have hn : a*n=p-1 := Nat.mul_div_cancel' dv
      have hfn : f n=p := by dsimp [f]; rw [hn,Nat.sub_add_cancel pos]
      have near : n∈window N := by
        apply mem_Icc.mpr
        constructor
        · apply Nat.le_of_mul_le_mul_left _ ha
          change a*N≤a*n; rw [hn]; change a*N<p at lo; omega
        · apply Nat.le_of_mul_le_mul_left _ ha
          rw [hn]; change p≤a*(8*N/5)+1 at hi; omega
      refine mem_image.mpr ⟨n,mem_filter.mpr ⟨near,Nat.ModEq.mul_left_cancel' ha.ne' (hn ▸ hq),?_⟩,hfn⟩
      change (f n).Prime; rwa [hfn]
  have cc : S.card=V.card := eq ▸ (card_image_of_injective _ inj).symm
  change S.card+_=_; rw [cc]
  let F := fun p : ℕ => p.Prime ∧ (p : ZMod (a*q))=r
  let small := (range (L+1)).filter F
  have leLU : L≤U := by
    have H : N≤8*N/5 := by omega
    exact (Nat.mul_le_mul_left a H).trans (Nat.le_succ _)
  have comb : V∪small=(range (U+1)).filter F := by
    ext p; simp only [V,small,F,mem_union,mem_filter,mem_Ioc,mem_range]
    constructor
    · rintro (⟨h,hf⟩|⟨h,hf⟩)
      · exact ⟨by omega,hf⟩
      · exact ⟨by omega,hf⟩
    · rintro ⟨h,hf⟩; by_cases hl : L<p
      · exact Or.inl ⟨⟨hl,by omega⟩,hf⟩
      · exact Or.inr ⟨by omega,hf⟩
  have dis : Disjoint V small := disjoint_left.mpr fun p hv hs =>
    (not_lt_of_ge (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hs).1))) (mem_Ioc.mp (mem_filter.mp hv).1).1
  change V.card+small.card=((range (U+1)).filter F).card
  rw [← card_union_of_disjoint dis,comb]

/-- The discrepancy on a single reduced affine progression uses exactly
the two endpoint discrepancies of the library's unweighted BV theorem. -/
theorem dilated_prime_error (N a q v : ℕ) (ha : 0<a) (hq : 0<q) (hv : (a*v+1).Coprime (a*q)) :
    let U := a*(8*N/5)+1
    let L := a*N
    |(((window N).filter (fun n => n ≡ v [MOD q] ∧ (a*n+1).Prime)).card:ℝ) -
      ((U.primeCounting:ℝ)-L.primeCounting)/((a*q).totient:ℝ)|≤ E U (a*q)+E L (a*q) := by
  intro U L
  let _ : NeZero (a*q) := ⟨(Nat.mul_pos ha hq).ne'⟩
  let r := ZMod.unitOfCoprime (a*v+1) hv
  have err (x : ℕ) : |(x.primeCountingMod (a*q) r:ℝ)-(x.primeCounting:ℝ)/((a*q).totient:ℝ)| ≤ E x (a*q) :=
    le_ciSup (Finite.bddAbove_range (fun z : (ZMod (a*q))ˣ => |(x.primeCountingMod (a*q) z:ℝ)-(x.primeCounting:ℝ)/((a*q).totient:ℝ)|)) r
  have H := dilated_prime_window N a q v ha
  dsimp only at H
  have hc : (((window N).filter (fun n => n ≡ v [MOD q] ∧ (a*n+1).Prime)).card:ℝ) +
      (L.primeCountingMod (a*q) r:ℝ) = U.primeCountingMod (a*q) r := by
    dsimp only [r]; rw [ZMod.coe_unitOfCoprime]; exact_mod_cast H
  let δ := fun x : ℕ => (x.primeCountingMod (a*q) r:ℝ)-(x.primeCounting:ℝ)/((a*q).totient:ℝ)
  have eq : (((window N).filter (fun n => n ≡ v [MOD q] ∧ (a*n+1).Prime)).card:ℝ) -
      ((U.primeCounting:ℝ)-L.primeCounting)/((a*q).totient:ℝ)=δ U-δ L := by
    unfold δ; rw [sub_div]; linarith
  rw [eq]; exact (abs_sub _ _).trans (add_le_add (err U) (err L))
/-- For a compatible pair at the prime coordinate, the two error terms
are evaluated at the actual uniform-BV modulus of the constellation. -/
theorem tree_prime_window {q : ℕ→ℕ} {k W D₀ T N : ℕ} (hw : 0<W)
    (hdiv : Constellation.lcmSet (Constellation.D q k)∣W)
    (m : Constellation.D q k) {d e : Constellation.D q k→ℕ}
    (hd : d∈support T (preMod W D₀)) (he : e∈support T (preMod W D₀))
    (hc : compatible (lcms d e)) (hdm : d m=1) (hem : e m=1) :
    let P := preMod W D₀
    let A := fun i : Constellation.D q k => W/i.val
    let a := A m
    let M := a*(P*∏ i,lcms d e i)
    let U := a*(8*N/5)+1
    let L := a*N
    |progressionMass N P A d e (fun n => if (form A m n).Prime then 1 else 0) -
        ((U.primeCounting:ℝ)-L.primeCounting)/(M.totient:ℝ)| ≤ E U M+E L M := by
  classical
  intro P A a M U L
  let h := lcms d e
  let Q := P*∏ i,h i
  have hP : 0<P := Nat.mul_pos (prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp) (primorial_pos _)
  have hQ : 0<Q := Nat.mul_pos hP (prod_pos fun i _ => Nat.pos_of_ne_zero (lcm_factors hd he i).1.ne_zero)
  have md := (Constellation.member_dvd m.property).trans hdiv
  have ha : 0<a := Nat.div_pos (Nat.le_of_dvd hw md) (Nat.pos_of_dvd_of_pos md hw)
  have cop : (∏ i,h i).Coprime P := Nat.coprime_prod_left_iff.mpr fun i _ =>
    Nat.coprime_of_dvd fun p hp hi hpP => (hp.dvd_iff_not_coprime.mp hpP)
      ((mem_filter.mp ((lcm_factors hd he i).2 (Nat.mem_primeFactors.mpr ⟨hp,hi,(lcm_factors hd he i).1.ne_zero⟩))).2.2).symm
  obtain ⟨z,hz⟩ := tree_preMod_crt (D₀:=D₀) hw hdiv h cop hc
  let v := z.val
  have castlaw (n : ℕ) : (P∣n ∧ ∀ i,h i∣form A i n) ↔ n ≡ v [MOD Q] := by
    refine (hz n).trans ?_
    letI : NeZero Q := ⟨hQ.ne'⟩
    change (n:ZMod Q)=z ↔ n ≡ z.val [MOD Q]
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  have hits := (castlaw v).mpr Nat.ModEq.rfl
  have pair := constellation_moduli hdiv (fun i => form A i v) v (fun _ => dvd_rfl)
  have unit (z : ℕ) (hv : z∣a*v) : (a*v+1).Coprime z :=
    Nat.coprime_of_dvd fun p hp h₁ h₂ => hp.not_dvd_one (by simpa using Nat.dvd_sub h₁ (h₂.trans hv))
  have hcop : (a*v+1).Coprime (a*Q) := by
    apply Nat.Coprime.mul_right (unit _ (dvd_mul_right a v))
    apply Nat.Coprime.mul_right (unit _ (hits.1.trans (dvd_mul_left v a)))
    apply Nat.coprime_prod_right_iff.mpr; intro i hi
    by_cases hmi : m=i
    · subst i; simp [h,lcms,hdm,hem]
    · exact (pair hmi).of_dvd_right (hits.2 i)
  have mass : progressionMass N P A d e (fun n => if (form A m n).Prime then 1 else 0) =
    (((window N).filter (fun n => n ≡ v [MOD Q] ∧ (a*n+1).Prime)).card:ℝ) := by
    unfold progressionMass
    simp_rw [show ∀ n, (P∣n ∧ ∀ i,Nat.lcm (d i) (e i)∣form A i n) ↔ n ≡ v [MOD Q] from castlaw]
    have point (n : ℕ) : (if n ≡ v [MOD Q] then (if (form A m n).Prime then (1:ℝ) else 0) else 0) =
        (if n ≡ v [MOD Q] ∧ (a*n+1).Prime then 1 else 0) := by
      change (if _ then (if (a*n+1).Prime then (1:ℝ) else 0) else 0)=_
      split_ifs <;> simp_all
    simp_rw [point]; simp
  rw [mass]; exact dilated_prime_error N a Q v ha hQ hcop

end
end Erdos287GapTheory.AffineSieve
