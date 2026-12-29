import Erdos287GapTheory.Distribution.BombieriVinogradov
import Erdos287.Scheme11WeightedRows

/-!
Logarithmic cutoff for the actual signed rows. The conductor decomposition,
lifting and counting arguments below adapt the three local donor reductions
(CharacterReduction, WeightedReduction and CountingReduction), which credit
Jonas Whidden (@kimihiro64), Bombieri–Vinogradov in Lean,
7a1748306e026825ed6a5555516cc2f28989b2ac, Apache-2.0. The new cutoff absorbs
the root term directly and leaves the mixed term a fixed sixth-power margin.
-/
namespace Erdos287.Scheme13LogBV
open Finset Real Filter Erdos287GapTheory ElliottHalberstamConjecture
open ArithmeticFunction hiding log
open scoped Classical Topology
noncomputable section

def cut (B : ℝ) (x : ℕ) : ℕ := ⌊(x : ℝ)^(1/2 : ℝ) / (log x)^B⌋₊

lemma log_root {X A C : ℝ} {Q : ℕ}
    (hX : exp 4 ≤ X) (hC : 0 ≤ C) (hQ : 1 ≤ Q) (hQX : (Q:ℝ) ≤ X)
    (hq : (Q:ℝ) ≤ X^(1/2 : ℝ)/(log X)^(A+3)) :
    C * log (X * Q)^3 * (2 * X^(1/2:ℝ) * Q) ≤ 16*C*(X/(log X)^A) := by
  have en := (BombieriVinogradov.RealAnalysis.conductor_log_envelopes hX hQ hQX).1
  have pos : 0 < X := (exp_pos _).trans_le hX
  have l4 : 4 ≤ log X := (le_log_iff_exp_le pos).mpr hX
  have l : 0 < log X := by linarith
  calc
    _ ≤ (C * (8*(log X)^3)) * (2 * X^(1/2:ℝ) * (X^(1/2:ℝ)/(log X)^(A+3))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left en hC)
        (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      have pr : (log X)^(A+3) = (log X)^A * (log X)^3 := by
        rw [rpow_add l, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      rw [pr, ← sqrt_eq_rpow]
      field_simp
      nlinarith [sq_sqrt pos.le]

def primSum (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)

theorem primitive (B : ℝ) (hB : 0 < B) : ∃ C > (0:ℝ), ∀ x : ℕ, 2 < x →
    ∑ d ∈ Icc 1 (cut (B+3) x), primSum x d ≤ C*x/(log x)^B := by
  let P := primSum
  have small := E287Siegel.OMA.solution
  have large := E287Vaughan.OMA.solution
  obtain ⟨V,hV,vaughan⟩ := large
  have hδ : 0 < (1/6:ℝ) := by norm_num
  have hcap : (1/6:ℝ) ≤ 1/6 := le_rfl
  let A := B-2
  let E := A+8
  have epos : 0<E := by dsimp [E,A]; linarith
  have aB : A+2=B := by dsimp [A]; ring
  obtain ⟨S,hS,hs⟩ := small (B+E) E (by linarith) epos
  apply OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1_H2_R1.finite_initial_bound (fun x => ∑ d ∈ Icc 1 (cut (B+3) x), P x d) B (S+72*V) (by positivity)
  have natlim := (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs, natlim.eventually (eventually_ge_atTop (Real.exp 4)),
    natlim.eventually (BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow E hδ)] with x hs hx hsav
  let X := (x:ℝ)
  have hx4 : Real.exp 4 ≤ X := hx
  have xp : 0<X := (Real.exp_pos _).trans_le hx4
  have L4 : 4 ≤ Real.log X := (Real.le_log_iff_exp_le xp).2 hx4
  have lp : 0 < Real.log X := by linarith
  have x2 : 2 ≤ x := by
    have hh := Real.add_one_le_exp (4:ℝ)
    have : (2:ℝ) ≤ X := by linarith
    change (2:ℝ) ≤ (x:ℝ) at this
    exact_mod_cast this
  have x1 : 1 ≤ X := by change (1:ℝ) ≤ (x:ℝ); exact_mod_cast (by omega : 1≤x)
  let R := ⌊(Real.log X)^E⌋₊
  let Q := cut (B+3) x
  have cut := BombieriVinogradov.RealAnalysis.polylog_floor_cutoff_bounds (B := E) hx4
    (by dsimp [E,A]; linarith)
  have hR : 1 ≤ R := cut.1
  have hP (d : ℕ) : 0 ≤ P x d := by
    dsimp [P, primSum]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro χ _
    exact (norm_nonneg _).trans (Finset.le_sup' (fun y => ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖) (by simp : 0 ∈ range (x+1)))
  have sBound : ∑ d ∈ Icc 1 R, P x d ≤ S*X/(Real.log X)^B := by
    let K := S*X/(Real.log X)^(B+E)
    have kn : 0 ≤ K := by dsimp [K]; positivity
    have each (d : ℕ) (hd : d ∈ Icc 1 R) : P x d ≤ K := by
      have h1 := (mem_Icc.mp hd).1
      have dr : (d:ℝ) ≤ (Real.log X)^E := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans cut.2.1
      have tot : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<d)
      dsimp only [P, primSum]
      apply (div_le_iff₀ tot).2
      let T := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1
      have cc : T.card ≤ d.totient := by
        have bound := card_le_univ T
        have : NeZero d := ⟨by omega⟩
        simpa only [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using bound
      calc
        _ ≤ ∑ χ ∈ T, K := by
          dsimp only [T]
          apply sum_le_sum
          intro χ hc
          apply Finset.sup'_le
          intro y hy
          exact hs d h1 dr χ (mem_filter.mp (mem_erase.mp hc).2).2 (mem_erase.mp hc).1 y
            (by have := mem_range.mp hy; omega)
        _ = (T.card:ℝ)*K := by simp
        _ ≤ _ := by rw [mul_comm K]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast cc) kn
    calc
      _ ≤ ∑ _d ∈ Icc 1 R, K := sum_le_sum each
      _ = (R:ℝ)*K := by simp
      _ ≤ (Real.log X)^E*K := mul_le_mul_of_nonneg_right cut.2.1 kn
      _ = _ := by dsimp [K]; rw [Real.rpow_add lp B E]; field_simp
  by_cases hrq : R ≤ Q
  · have hQ : 1 ≤ Q := hR.trans hrq
    have powQ : (Q:ℝ) ≤ X^(1/2:ℝ)/(log X)^(B+3) := Nat.floor_le (by positivity)
    have qx : (Q:ℝ) ≤ X := powQ.trans ((div_le_self (by positivity)
      (Real.one_le_rpow (by linarith) (by linarith))).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (1:ℝ)/2 ≤ 1)))
    have scale := BombieriVinogradov.RealAnalysis.log_mul_nat_nonneg x1 hQ
    have tail := BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
      (fun d => (d:ℝ)*P x d) (V*Real.log (X*Q)^3) X (X^(5/6:ℝ)) (X^(1/2:ℝ))
      (by positivity) xp.le (by positivity) (by positivity) (fun d => mul_nonneg (Nat.cast_nonneg _) (hP d)) hR hrq
      (fun k hk hq => (vaughan x k x2 hk).trans (by
        have logle := BombieriVinogradov.RealAnalysis.log_mul_nat_pow_le x1 hk hq 3
        change (V*Real.log (X*k)^3)*_ ≤ (V*Real.log (X*Q)^3)*_
        gcongr))
    have cutid : ∑ d ∈ Ioc R Q, P x d = ∑ d ∈ Ioc R Q, (d:ℝ)*P x d/d := by
      apply sum_congr rfl
      intro d hd
      have pos : (0:ℝ)<d := by exact_mod_cast (by have := (mem_Ioc.mp hd).1; omega : 0<d)
      field_simp
    have iB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_inverse_term (A:=A) hx4 hV.le hQ qx cut.2.2
    have mB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_mixed_term (A:=A) hx4 hV.le hQ qx hsav hcap
    have rB := log_root (A:=B) hx4 hV.le hQ qx powQ
    rw [aB] at iB mB
    have split := BombieriVinogradov.RealAnalysis.sum_Icc_le_sum_Icc_add_sum_Ioc (P x) hP R Q
    rw [cutid] at split
    change ∑ d ∈ Icc 1 Q, P x d ≤ (S+72*V)*X/(Real.log X)^B
    refine (split.trans (add_le_add sBound tail)).trans ?_
    change V*Real.log (X*Q)^3*(2*X/(R:ℝ)) ≤ _ at iB
    ring_nf at iB mB rB ⊢
    linarith only [iB,mB,rB]
  · have sub : Icc 1 Q ⊆ Icc 1 R := Icc_subset_Icc_right (by omega)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => hP d)).trans (sBound.trans ?_)
    gcongr; linarith

lemma log_one {x : ℕ} (hx : 2<x) : 1 ≤ log x := by
  have h3 : (3:ℝ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
  exact (le_log_iff_exp_le (by linarith : 0<(x:ℝ))).mpr (Real.exp_one_lt_d9.le.trans (by linarith))

lemma cut_bound {x : ℕ} (hx : 2<x) (B : ℝ) :
    (cut B x : ℝ) ≤ (x:ℝ)^(1/2 : ℝ)/(log x)^B := by
  have l := log_one hx
  have lp : 0 < log x := by linarith
  exact Nat.floor_le (by positivity)

lemma cut_le {x : ℕ} {B : ℝ} (hx : 2<x) (hb : 0 ≤ B) : cut B x ≤ x := by
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  suffices (cut B x : ℝ) ≤ x by exact_mod_cast this
  exact (cut_bound hx B).trans ((div_le_self (by positivity)
    (Real.one_le_rpow (log_one hx) hb)).trans (by
    simpa using rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1:ℝ)/2 ≤ 1)))

theorem maximal_mangoldt : ∀ A : ℝ, 0 < A → ∃ C > (0:ℝ),
  ∀ x : ℕ, 2 < x → ∃ M : ℕ → ℝ,
  (∀ q ∈ Icc 1 (cut (A+5) x), ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
    |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
      - 1 / q.totient) * (Λ n : ℝ)| ≤ M q) ∧
  ∑ q ∈ Icc 1 (cut (A+5) x), M q ≤ C*x/(Real.log x)^A := by
  intro A ha
  have lift := E287Character.OMA.solution
  obtain ⟨C,hC,hm⟩ := primitive (A+2) (by linarith)
  rw [show A+2+3 = A+5 by ring] at hm
  have l2 : 0 < Real.log 2 := log_pos (by norm_num)
  refine ⟨4*C+1/Real.log 2, by positivity, ?_⟩
  intro x hx
  let Q := (cut (A+5) x)
  obtain ⟨M,major,total⟩ := lift x Q hx
  refine ⟨M,major,total.trans ?_⟩
  have x3 : (3:ℝ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
  have xp : (0:ℝ)<x := by linarith
  have x1 : (1:ℝ) ≤ x := by linarith
  have L : 1 ≤ Real.log x := (le_log_iff_exp_le xp).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
  have lpos : 0 < Real.log x := by linarith
  have qx : (Q:ℝ) ≤ x := by exact_mod_cast cut_le hx (show 0 ≤ A+5 by linarith)
  have lq : 0 ≤ Real.log Q ∧ Real.log Q ≤ Real.log x := by
    by_cases z : Q=0
    · simp [z, lpos.le]
    have q1 : (1:ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact ⟨log_nonneg q1,log_le_log (by linarith) qx⟩
  have logs : (1+Real.log Q)^2 ≤ 4*(Real.log x)^2 := by
    have lo : 0 ≤ 2*Real.log x-(1+Real.log Q) := by linarith [lq.2]
    have hi : 0 ≤ 2*Real.log x+(1+Real.log Q) := by linarith [lq.1]
    nlinarith [mul_nonneg lo hi]
  have prod : (Real.log x)^(A+2) = (Real.log x)^A * (Real.log x)^2 := by rw [rpow_add lpos,rpow_two]
  have liftBound := mul_le_mul_of_nonneg_left (hm x hx) (sq_nonneg (1+Real.log Q))
  refine (add_le_add liftBound (le_refl _)).trans ?_
  have lA := rpow_pos_of_pos lpos A
  have first : (1+Real.log Q)^2 * (C*x/(Real.log x)^(A+2)) ≤ 4*C*x/(Real.log x)^A := by
    calc
      _ ≤ 4*(Real.log x)^2 * (C*x/(Real.log x)^(A+2)) := by gcongr
      _ = _ := by rw [prod]; field_simp
  have second : (Q:ℝ)*Real.log Q*Real.log x/Real.log 2 ≤ (1/Real.log 2)*x/(Real.log x)^A := by
    apply (le_div_iff₀ lA).mpr
    have est : (Q:ℝ) * (Real.log x)^A * (Real.log x)^2 ≤ x := by
      rw [mul_assoc, ← prod]
      have l5 := Real.rpow_pos_of_pos lpos (A+5)
      calc
        _ ≤ (Q:ℝ) * (log x)^(A+5) := by gcongr; linarith
        _ ≤ (x:ℝ)^(1/2:ℝ) := (le_div_iff₀ l5).mp (cut_bound hx _)
        _ ≤ x := by simpa using rpow_le_rpow_of_exponent_le x1 (by norm_num : (1:ℝ)/2 ≤ 1)
    have hqmul := mul_le_mul_of_nonneg_left lq.2 (show 0 ≤ (Q:ℝ)*Real.log x*(Real.log x)^A by positivity)
    calc
      _ = ((Q:ℝ)*Real.log Q*Real.log x*(Real.log x)^A)/Real.log 2 := by ring
      _ ≤ (x:ℝ)/Real.log 2 := div_le_div_of_nonneg_right (by nlinarith) l2.le
      _ = _ := by ring
  calc
    _ ≤ 4*C*x/(Real.log x)^A + (1/Real.log 2)*x/(Real.log x)^A := add_le_add first second
    _ = _ := by ring

lemma prime_power_cost (A : ℝ) : ∃ D > (0:ℝ), ∀ x : ℕ, 2 < x →
    (cut (A+5) x : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) ≤ D*x/(log x)^A := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max c 1
  have hk : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K,hk,?_⟩
  intro x hx
  have l := log_one hx
  have lp : 0 < log x := by linarith
  have hq : (cut (A+5) x : ℝ) ≤ √x/(log x)^A := by
    rw [sqrt_eq_rpow]
    refine (cut_bound hx _).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (Real.rpow_le_rpow_of_exponent_le l (by linarith)))
  calc
    _ ≤ (cut (A+5) x : ℝ)*(K*√x) := mul_le_mul_of_nonneg_left
      ((hc x).trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (sqrt_nonneg _))) (by positivity)
    _ ≤ (√x/(log x)^A)*(K*√x) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by field_simp; nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) x)]

theorem log_bv (A : ℝ) (ha : 0 < A) : ∃ C > (0:ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Icc 1 (cut (A+5) x), E x q ≤ C*x/(log x)^A := by
  have abel := E287Abel.OMA.solution
  obtain ⟨C,hc,h⟩ := maximal_mangoldt A ha
  obtain ⟨D,hd,err⟩ := prime_power_cost A
  have log2 : 0<Real.log 2 := log_pos (by norm_num)
  refine ⟨(C+D)/Real.log 2,by positivity,?_⟩
  intro x hx
  let Q := cut (A+5) x
  obtain ⟨M,major,mean⟩ := h x hx
  let r := Chebyshev.psi x - Chebyshev.theta x
  have each (q : ℕ) (hq : q ∈ Icc 1 Q) : E x q ≤ (M q + r)/Real.log 2 := by
    obtain ⟨qpos,_⟩ := mem_Icc.mp hq
    have φ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr qpos
    unfold E
    apply ciSup_le
    intro a
    rw [← OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1.residue_sum]
    apply abel x _ (M q) (by omega) _ (major q hq a)
    intro n _
    have inv : (1:ℝ)/q.totient ≤ 1 := (div_le_one (by linarith)).mpr φ
    have nn : 0 ≤ (1:ℝ)/q.totient := by positivity
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  calc
    ∑ q ∈ Icc 1 Q, E x q ≤ ∑ q ∈ Icc 1 Q, (M q+r)/Real.log 2 := sum_le_sum each
    _ = ((∑ q ∈ Icc 1 Q, M q) + Q*r)/Real.log 2 := by
      rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp
    _ ≤ (C*x/(Real.log x)^A + D*x/(Real.log x)^A)/Real.log 2 :=
      div_le_div_of_nonneg_right (add_le_add mean (err x hx)) log2.le
    _ = _ := by ring


theorem contains_power (B : ℝ) {θ : ℝ} (ht : θ < 1/2) :
    ∀ᶠ x : ℕ in atTop, ⌊(x:ℝ)^θ⌋₊ ≤ cut B x := by
  filter_upwards [eventually_gt_atTop 2, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow B (sub_pos.mpr ht))]
    with x hx h
  have l := log_one hx
  have lp : 0 < log x := by linarith
  have xp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  apply Nat.floor_mono
  apply (le_div_iff₀ (rpow_pos_of_pos lp B)).mpr
  exact (mul_le_mul_of_nonneg_left h (rpow_nonneg xp.le θ)).trans_eq (by
    rw [← rpow_add xp]; ring_nf)

open Erdos287GapTheory.AffineSieve
open OAI.LargePrimeGaps (divisorMultiplicity sum_divisorMultiplicity_reciprocal_le)

open private class_count_upper from Erdos287GapTheory.WeightedBV

/-- The divisor expansion is over squarefree divisors, hence has only
one logarithm. This offsets the logarithm in Chebyshev's bound. -/
lemma reciprocal_density {P x : ℕ} (sq : Squarefree P) (h : P ≤ x) (hx : 2 < x) :
    (P:ℝ)/P.totient ≤ (1+2*exp 4)*log x := by
  have hp : 0<P := Nat.pos_of_ne_zero sq.ne_zero
  have xl := log_one hx
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hm := (abs_le.mp (selberg_mertens (P:=1) (by decide) hx')).2
  change sieveMass 1 x - residueDensity 1*log x ≤ (2+log (1:ℕ))*exp 4 at hm
  simp only [residueDensity,Nat.totient_one,Nat.cast_one,div_one,one_mul,Real.log_one,add_zero] at hm
  have ht : 0<(P.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hs : (∑ d ∈ P.divisors, (d.totient:ℝ)) = P := by exact_mod_cast Nat.sum_totient P
  calc
    (P:ℝ)/P.totient = ∑ d ∈ P.divisors, (d.totient:ℝ)/P.totient := by rw [← sum_div,hs]
    _ ≤ ∑ d ∈ P.divisors, (1:ℝ)/(P/d).totient := by
      apply sum_le_sum
      intro d hd
      have hdv := (Nat.mem_divisors.mp hd).1
      have hpos : 0<P/d := Nat.div_pos (Nat.le_of_dvd hp hdv) (Nat.pos_of_dvd_of_pos hdv hp)
      have hprod := Nat.totient_super_multiplicative d (P/d)
      rw [Nat.mul_div_cancel' hdv] at hprod
      apply (div_le_div_iff₀ ht (by exact_mod_cast Nat.totient_pos.mpr hpos)).mpr
      simpa only [one_mul] using (show (d.totient:ℝ)*(P/d).totient ≤ P.totient by exact_mod_cast hprod)
    _ = ∑ d ∈ P.divisors, (1:ℝ)/d.totient := Nat.sum_div_divisors P (fun d => (1:ℝ)/d.totient)
    _ ≤ sieveMass 1 x := by
      simp only [one_div,sieveMass,Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro d hd
      have dv := (Nat.mem_divisors.mp hd).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv hp,
        (Nat.le_of_dvd hp dv).trans h⟩,sq.squarefree_of_dvd dv,Nat.coprime_one_left _⟩
    _ ≤ _ := by nlinarith [mul_nonneg (exp_pos 4).le (sub_nonneg.mpr xl)]

theorem pointwise : ∃ C > (0:ℝ), ∀ x : ℕ, 2 < x → ∀ D q : ℕ, 0 < D →
    Squarefree q → D*q ≤ x → E x (D*q) ≤ C*x/q := by
  have l4 : 0 < log 4 := log_pos (by norm_num)
  have pc := OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1_H2_R1.finite_initial_bound
    (fun n => (n.primeCounting:ℝ)) 1 (log 4 + 1) (by positivity)
  obtain ⟨C,hC,h⟩ := pc (by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le zero_lt_one)] with x hx
    simpa using hx)
  let c := C*(1+2*exp 4)
  have cp : 0<c := by unfold c; positivity
  refine ⟨c+3,by positivity,?_⟩
  intro x hx D q hd hs ht
  have hp : 0 < q := Nat.pos_of_ne_zero hs.ne_zero
  have hl := Nat.mul_pos hd hp
  let _ : NeZero (D*q) := ⟨hl.ne'⟩
  have hqx := (Nat.le_mul_of_pos_left q hd).trans ht
  have uq : 0 < (q:ℝ) := by exact_mod_cast hp
  have hq₁ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hq₂ : (q.totient:ℝ) ≤ (D*q).totient := by
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hl)
      (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))
  have hq₃ := hq₁.trans_le hq₂
  have xp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have lp : 0 < log x := zero_lt_one.trans_le (log_one hx)
  have πx : (x.primeCounting:ℝ) ≤ C*x/log x := by simpa using h x hx
  have av : (x.primeCounting:ℝ)/(D*q).totient ≤ c*x/q := by
    apply (le_div_iff₀ uq).mpr
    rw [div_mul_eq_mul_div, mul_div_assoc]
    calc
      _ ≤ C*x/log x * ((1+2*exp 4)*log x) :=
        mul_le_mul πx ((div_le_div_of_nonneg_left uq.le hq₁ hq₂).trans
          (reciprocal_density hs hqx hx)) (by positivity) (by positivity)
      _ = _ := by unfold c; field_simp
  apply ciSup_le
  intro a
  have count := class_count_upper (x := x) hl (a : ZMod (D*q))
  have divbound := Nat.div_mul_le_self (x+1) (D*q)
  have divbound' : (x+1)/(D*q)*q ≤ x+1 :=
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hl (dvd_mul_left _ _))).trans divbound
  have hcq := Nat.mul_le_mul_right q count
  have cnt : (x.primeCountingMod (D*q) a:ℝ) ≤ 3*x/q := by
    apply (le_div_iff₀ uq).mpr
    exact_mod_cast (by nlinarith : x.primeCountingMod (D*q) a*q ≤ 3*x)
  rw [add_mul,add_div,abs_le]
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) (x.primeCountingMod (D*q) a),
      show (0:ℝ) ≤ 3*x/q by positivity]
  · linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) x.primeCounting) hq₃.le,
      show (0:ℝ) ≤ c*x/q by positivity]

def loss (k a r m : ℕ) : ℕ := (r*k+a)*m + a


def exponent (k a : ℕ) := loss k a 3 (Nat.log 3 k + 1) + 5

def covered (k a x D q : ℕ) : Prop :=
  D*q ≤ cut (exponent k a) x ∨
    (D*q ≤ x ∧ (log x)^(3*k+a) ≤ (3:ℝ)^q.primeFactors.card)

theorem exponent_pos (k a : ℕ) : 0 < (exponent k a : ℝ) := by
  unfold exponent
  positivity

theorem covered_length {k a x D q : ℕ} (hx : 2 < x) (h : covered k a x D q) : D*q ≤ x :=
  h.elim (fun t => t.trans (cut_le hx (exponent_pos k a).le)) And.left

/-- Split at a logarithmic threshold on r^ω. This avoids a quadratic
logarithmic loss in the multiplicity parameter k. -/
lemma split_weight {k a r m : ℕ} (hk : k ≤ r^m) {e X L : ℝ}
    (he : 0 ≤ e) (hX : 0 ≤ X) (hl : 0 < L)
    {q : ℕ} (hs : Squarefree q) (hp : e ≤ X/q)
    (p : Prop) [Decidable p] (h : p ∨ L^(r*k+a) ≤ (r:ℝ)^q.primeFactors.card) :
    e * (k:ℝ)^q.primeFactors.card ≤ L^((r*k+a)*m) * (if p then e else 0) +
      X/L^(r*k+a) * ((divisorMultiplicity (r*k) q:ℝ)/q) := by
  let n := q.primeFactors.card
  let b := r*k+a
  by_cases hn : (r:ℝ)^n < L^b
  · rw [if_pos (h.resolve_right (not_le.mpr hn))]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_comm e, pow_mul]
    apply mul_le_mul_of_nonneg_right _ he
    calc
      _ ≤ ((r:ℝ)^m)^n := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) _
      _ = ((r:ℝ)^n)^m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm m n]
      _ ≤ (L^b)^m := pow_le_pow_left₀ (by positivity) hn.le _
  · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (by split <;> simp [he])) ?_
    refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
    rw [multiplicity_squarefree _ _ hs]
    push_cast
    calc
      _ ≤ X / (q:ℝ) * (k:ℝ)^n * ((r:ℝ)^n/L^b) := by
        exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr (le_of_not_gt hn))
      _ = _ := by simp only [n,b,mul_pow]; ring

set_option maxHeartbeats 900000 in
theorem log_saving (k a : ℕ) (ha : 0 < a) :
    ∃ c > (0:ℝ), ∀ x : ℕ, 2 < x → ∀ D : ℕ, 0 < D → ∀ S : Finset ℕ,
      (∀ q ∈ S, Squarefree q) → (∀ q ∈ S, covered k a x D q) →
      (∑ q ∈ S, E x (D*q)*(k:ℝ)^q.primeFactors.card) ≤ c*(x/(log x)^a) := by
  let m := Nat.log 3 k + 1
  let t := 3*k
  let A := loss k a 3 m
  have ha' : 0 < (A:ℝ) := by unfold A loss; positivity
  obtain ⟨C,hC,bv⟩ := log_bv A ha'
  obtain ⟨V,hV,pv⟩ := pointwise
  refine ⟨C+V*2^t,by positivity,?_⟩
  intro x hx D hD S sf hc
  have hl := log_one hx
  have lp : 0 < log x := by linarith
  have sub : S ⊆ Icc 1 x := fun q hq => mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero (sf q hq).ne_zero,
      (Nat.le_mul_of_pos_left q hD).trans (covered_length hx (hc q hq))⟩
  let Q := cut (exponent k a) x
  have bnd : (∑ q ∈ S, if D*q ≤ Q then E x (D*q) else 0) ≤ C*x/(log x)^A := by
    rw [← Finset.sum_filter]
    have hh := bv x hx
    rw [← show (exponent k a:ℝ) = (A:ℝ) + 5 by unfold exponent A m; push_cast; rfl,
      Real.rpow_natCast] at hh
    refine le_trans ?_ hh
    apply dilated_BV_sum hD _ (E x) (fun l h => count_error_minorant (mem_Icc.mp h).1)
    intro q hq
    obtain ⟨u,z⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨Nat.mul_pos hD (Nat.pos_of_ne_zero (sf q u).ne_zero),z⟩
  have tail : (∑ q ∈ S, (divisorMultiplicity t q : ℝ)/q) ≤ (2*log x)^t := by
    have hn : (0:ℝ) ≤ harmonic x := (Real.log_nonneg (show 1≤((x+1:ℕ):ℝ)
      by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) x])).trans (log_add_one_le_harmonic x)
    exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans
      ((sum_divisorMultiplicity_reciprocal_le t x).trans
        (pow_le_pow_left₀ hn ((harmonic_le_one_add_log x).trans (by linarith)) _))
  have hk : k ≤ 3^m := (Nat.lt_pow_succ_log_self (by decide : 1<3) k).le
  refine le_trans (sum_le_sum (fun q hq => split_weight (a:=a) hk
    (count_error_minorant (x:=x) (Nat.mul_pos hD (Nat.pos_of_ne_zero (sf q hq).ne_zero)))
    (by positivity) lp (sf q hq) (pv x hx D q hD (sf q hq)
      (covered_length hx (hc q hq))) (D*q ≤ Q)
      ((hc q hq).imp_right (fun z => by simpa using z.2)))) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left bnd (by positivity))
    (mul_le_mul_of_nonneg_left tail (by positivity))).trans_eq ?_
  change (log x)^((t+a)*m) * (C*x/(log x)^((t+a)*m+a)) +
    V*x/(log x)^(t+a)*(2*log x)^t = _
  rw [pow_add _ _ a, pow_add _ t a, mul_pow]
  field_simp


lemma outside {k a x D q : ℕ} (h : ¬covered k a x D q) :
    cut (exponent k a) x < D*q ∧
      (D*q ≤ x → (3:ℝ)^q.primeFactors.card < (log x)^(3*k+a)) :=
  ⟨lt_of_not_ge (fun u => h (.inl u)),
    fun u => lt_of_not_ge (fun v => h (.inr ⟨u,v⟩))⟩

lemma outside_above {θ : ℝ} (ht : θ < 1/2) (k a : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ D q, ¬covered k a x D q → (x:ℝ)^θ < (D*q:ℕ) := by
  filter_upwards [contains_power (exponent k a) ht] with x h D q hv
  exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by
    push_cast
    exact_mod_cast (Nat.succ_le_of_lt (lt_of_le_of_lt h (outside hv).1)))

lemma exponent_formula (K : ℕ) :
    exponent (3*K) (K+1) = (10*K+1) * (Nat.log 3 (3*K)+1) + K+6 := by
  unfold exponent loss
  ring

end
end Erdos287.Scheme13LogBV
