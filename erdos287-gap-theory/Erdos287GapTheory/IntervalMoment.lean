import Erdos287GapTheory.LocalModelBridge

namespace Erdos287GapTheory.AffineSieve.LocalModel
open Finset
open scoped Classical
noncomputable section

/-- The endpoint error for an arbitrary residue in a half-open interval. -/
theorem class_rounding {a b q : ℕ} (hab : a≤b) (hq : 0<q) (v : ℕ) :
    |(((Ico a b).filter (fun n => n ≡ v [MOD q])).card:ℝ) - ((b:ℝ)-a)/q| ≤ 1 := by
  let A : ℚ := ((a:ℚ)-v)/q
  let B : ℚ := ((b:ℚ)-v)/q
  have h : A≤B := div_le_div_of_nonneg_right (sub_le_sub_right (show (a:ℚ)≤b by exact_mod_cast hab) _) (by positivity)
  have hc := Nat.Ico_filter_modEq_card a b hq v
  change _ = max (⌈B⌉-⌈A⌉) 0 at hc
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_le_ceil h))] at hc
  have eq : ((((Ico a b).filter (fun n => n ≡ v [MOD q])).card:ℕ):ℚ) = (⌈B⌉:ℚ)-(⌈A⌉:ℚ) := by exact_mod_cast hc
  have dif : B-A=((b:ℚ)-a)/q := by dsimp [A,B]; ring
  have H : |((((Ico a b).filter (fun n => n ≡ v [MOD q])).card:ℕ):ℚ) - ((b:ℚ)-a)/q|≤1 := by
    rw [eq,← dif,abs_le]
    constructor <;> linarith [Int.le_ceil A,Int.le_ceil B,Int.ceil_lt_add_one A,Int.ceil_lt_add_one B]
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr H

private theorem window_count {N q : ℕ} (hq : 0<q) (v : ℕ) :
    |(((window N).filter (fun n => n ≡ v [MOD q])).card:ℝ)-(3*(N:ℝ)/5)/q|≤2 := by
  let b := 8*N/5+1
  have hw : window N = Ico N b := by ext n; simp [window,b]
  have bN : N≤b := by dsimp [b]; omega
  have H := class_rounding bN hq v
  have lo : 8*N≤5*b := by dsimp [b]; omega
  have hi : 5*b≤8*N+5 := by dsimp [b]; omega
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have herr : |((b:ℝ)-N)/q - (3*(N:ℝ)/5)/q| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0<(q:ℝ)),div_le_iff₀ (by positivity : 0<(q:ℝ)),one_mul,abs_le]
    have h₁ : 8*(N:ℝ)≤5*b := by exact_mod_cast lo
    have h₂ : 5*(b:ℝ)≤8*N+5 := by exact_mod_cast hi
    constructor <;> linarith
  rw [hw]; exact (abs_sub_le _ _ _).trans (by linarith)

theorem tree_rounding {q : ℕ→ℕ} {k W D₀ T N : ℕ} (hw : 0<W)
    (hdiv : Constellation.lcmSet (Constellation.D q k)∣W)
    {d e : Constellation.D q k→ℕ} (hd : d∈support T (preMod W D₀)) (he : e∈support T (preMod W D₀)) :
    let P := preMod W D₀
    let A := fun i : Constellation.D q k => W/i.val
    |progressionMass N P A d e (fun _ => 1) -
      (3*(N:ℝ)/(5*P))*ordinaryKernel d e| ≤ 2 := by
  classical
  intro P A
  let h := lcms d e
  have hP : 0<P := Nat.mul_pos (prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp) (primorial_pos _)
  by_cases hc : compatible h
  · have hq : 0<∏ i,h i := prod_pos fun i _ => Nat.pos_of_ne_zero (lcm_factors hd he i).1.ne_zero
    have cop : (∏ i,h i).Coprime P := Nat.coprime_prod_left_iff.mpr fun i _ =>
      Nat.coprime_of_dvd fun p hp hi hpP =>
        (hp.dvd_iff_not_coprime.mp hpP) ((mem_filter.mp ((lcm_factors hd he i).2 (Nat.mem_primeFactors.mpr ⟨hp,hi,(lcm_factors hd he i).1.ne_zero⟩))).2.2).symm
    obtain ⟨z,hz⟩ := tree_preMod_crt (D₀:=D₀) hw hdiv h cop hc
    let Q := P*∏ i,h i
    have hQ : 0<Q := Nat.mul_pos hP hq
    let v := z.val
    have ht (n : ℕ) : (P∣n ∧ ∀ i, h i∣form A i n) ↔ n ≡ v [MOD Q] := by
      refine (hz n).trans ?_
      change (n:ZMod Q)=z ↔ n ≡ z.val [MOD Q]
      letI : NeZero Q := ⟨hQ.ne'⟩
      rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    have mass : progressionMass N P A d e (fun _ => 1) = (((window N).filter (fun n => n ≡ v [MOD Q])).card:ℝ) := by
      unfold progressionMass
      simp_rw [show ∀ n, (P∣n ∧ ∀ i, Nat.lcm (d i) (e i)∣form A i n) ↔ n ≡ v [MOD Q] from ht]
      simp
    rw [mass,ordinaryKernel,if_pos hc]
    convert window_count (N:=N) hQ v using 2
    simp [Q,h,Nat.cast_prod,div_eq_mul_inv]; ring
  · have ht (n : ℕ) : ¬ (P∣n ∧ ∀ i, Nat.lcm (d i) (e i)∣form A i n) :=
      fun H => hc (constellation_moduli hdiv h n H.2)
    unfold progressionMass
    simp only [if_neg (ht _),sum_const_zero,ordinaryKernel,if_neg (show ¬compatible (lcms d e) from hc),mul_zero,sub_zero,abs_zero]
    norm_num

/-- Finite first-moment estimate. The real interval is the paper's
closed window, including its last integer when the upper endpoint is integral. -/
theorem tree_first_moment {q : ℕ→ℕ} {k W D₀ T N : ℕ} (hw : 0<W)
    (hdiv : Constellation.lcmSet (Constellation.D q k)∣W) (l : (Constellation.D q k→ℕ)→ℝ) :
    let P := preMod W D₀
    let S := support T P
    let A := fun i : Constellation.D q k => W/i.val
    |(∑ n∈window N, (if P∣n then (1:ℝ) else 0)*weight A S l n) -
      (3*(N:ℝ)/(5*P))*algebraic l ordinaryKernel T P| ≤ 2*(∑ d∈S,|l d|)^2 := by
  classical
  intro P S A
  rw [moment_expansion (g:=fun _ => 1)]
  let C := 3*(N:ℝ)/(5*P)
  let M := fun d e => progressionMass N P A d e (fun _ => 1)
  change |(∑ d∈S, ∑ e∈S,l d*l e*M d e) - C*(∑ d∈S, ∑ e∈S,l d*l e*ordinaryKernel d e)|≤_
  simp_rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [pow_two,sum_mul,mul_sum]
  apply sum_le_sum; intro d hd
  rw [mul_sum,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro e he
  rw [show l d*l e*M d e-C*(l d*l e*ordinaryKernel d e) = l d*l e*(M d e-C*ordinaryKernel d e) by ring,abs_mul,abs_mul]
  have H := mul_le_mul_of_nonneg_left (tree_rounding (N:=N) hw hdiv hd he) (mul_nonneg (abs_nonneg (l d)) (abs_nonneg (l e)))
  change |l d| * |l e| * |M d e-C*ordinaryKernel d e| ≤ 2*(|l d| * |l e|)
  calc
    _ ≤ |l d| * |l e| * 2 := H
    _ = _ := by ring

end
end Erdos287GapTheory.AffineSieve.LocalModel
