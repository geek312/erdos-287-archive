import Erdos287PrimeTheory.DirectionOne.Principal
import Erdos287PrimeTheory.DirectionOne.Lift
import Erdos287PrimeTheory.DirectionOne.Large
import Erdos287PrimeTheory.DirectionOne.Small

/-! The dyadic switched mean from the primitive large sieve and small-modulus
prime estimates. The cofactor in the character lift remains fixed inside
each primitive mean. -/
open Finset Filter Real OAI.LargePrimeGaps
open scoped Classical Topology
namespace Erdos287PrimeTheory.Chen
noncomputable section

private theorem complete_conductor_sum {N m Q : ℕ} {C : ℝ} (hC : 0<C)
    (X L : ℝ) (hX : 0<X) (hL : 1≤L)
    (minor : ∀ d : ℕ, 0<d → (d:ℝ)≤L^15 → maskedPrimitiveMass N m d/d.totient ≤ C*X/L^21)
    (major : (∑ d ∈ (Icc 1 Q).filter (fun d : ℕ => L^15 < d), maskedPrimitiveMass N m d/d.totient) ≤ 96000*X/L^6) :
    (∑ d ∈ Icc 1 Q, maskedPrimitiveMass N m d/d.totient) ≤ (C+96000)*X/L^6 := by
  let s := (Icc 1 Q).filter (fun d : ℕ => ¬ L^15 < d)
  let f (d : ℕ) := maskedPrimitiveMass N m d/(d.totient:ℝ)
  have incl : s ⊆ Icc 1 ⌊L^15⌋₊ := by
    intro d hd
    obtain ⟨h,h'⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,Nat.le_floor (le_of_not_gt h')⟩
  have number : (s.card:ℝ) ≤ L^15 := calc
    _ ≤ ((Icc 1 ⌊L^15⌋₊).card:ℝ) := by exact_mod_cast card_le_card incl
    _ = (⌊L^15⌋₊:ℝ) := by simp
    _ ≤ _ := Nat.floor_le (by positivity)
  have lp : 0<L := by linarith
  have low : (∑ d ∈ s, f d) ≤ C*X/L^6 := calc
    _ ≤ ∑ _d ∈ s, C*X/L^21 := sum_le_sum (fun d hd => minor _ (mem_Icc.mp (mem_filter.mp hd).1).1
      (le_of_not_gt (mem_filter.mp hd).2))
    _ = (s.card:ℝ)*(C*X/L^21) := by simp
    _ ≤ L^15*(C*X/L^21) := mul_le_mul_of_nonneg_right number (by positivity)
    _ = _ := by field_simp <;> ring
  have pair := Finset.sum_filter_add_sum_filter_not (Icc 1 Q) (fun d : ℕ => L^15 < d) f
  change (∑ d ∈ Icc 1 Q, f d) ≤ _
  rw [← pair]
  apply (add_le_add major low).trans_eq
  ring

private theorem prime_window_mean_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ oddSwitchModuli 14 N,
        |(switchAP N j:ℝ) - coprimeRowModel (switchRows N) (clippedLiRow N) j|) ≤
        E*windowX N/(Real.log (windowX N))^4 := by
  obtain ⟨C,hC,rows⟩ := row_errors_mean (K:=15) (A:=21) (small_prime_character_interval 15 22)
  have xinf : Tendsto windowX atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num)
  refine ⟨4*(2*C+96000),by positivity,?_⟩
  filter_upwards [rows,large_masked_primitive_mean,(Real.tendsto_log_atTop.comp xinf).eventually_ge_atTop 1,
    xinf.eventually_ge_atTop 1] with N row large hL hX
  let X := windowX N
  let L := Real.log X
  let Q := ⌊X^(1/2:ℝ)/L^14⌋₊
  let J := oddSwitchModuli 14 N
  change 1 ≤ L at hL
  have lp : 0<L := by linarith
  have xp : 0<X := by dsimp [X]; linarith
  have qlevel : (Q:ℝ) ≤ X^(1/2:ℝ)/L^14 := Nat.floor_le (by positivity)
  have qX : (Q:ℝ) ≤ X := qlevel.trans ((div_le_self (by positivity) (one_le_pow₀ hL)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1/2:ℝ) ≤ 1)))
  have qN : Q ≤ 2*N := by dsimp only [X,windowX] at qX; exact_mod_cast qX
  have support (j : ℕ) (hj : j ∈ J) : 4*j ≤ Q := by
    have lt := (mem_filter.mp hj).2.2
    change (j:ℝ) < X^(1/2:ℝ)/(4*L^14) at lt
    apply Nat.le_floor
    push_cast
    linarith only [lt,show X^(1/2:ℝ)/L^14=4*(X^(1/2:ℝ)/(4*L^14)) by ring]
  have hfirst := oddSwitchModuli_lift N 14 Q support
  have divisor (m : ℕ) (hm : m ∈ Icc 1 Q) :
      (∑ d ∈ Icc 1 Q, maskedPrimitiveMass N m d/d.totient) ≤ (C+96000)*X/L^6 := by
    apply complete_conductor_sum hC X L xp hL _ (large m Q qlevel)
    intro d hd hlevel
    apply small_character_mass hd (by positivity)
    intro χ hc _
    exact row m d χ (mem_Icc.mp hm).1 ((by exact_mod_cast (mem_Icc.mp hm).2 : (m:ℝ)≤Q).trans qX) hd hc hlevel
  have harmonicCap (k : ℕ) (hk : k ≤ 2*N) :
      (∑ d ∈ Icc 1 k, 1/(d.totient:ℝ)) ≤ (2*L)^2 := by
    apply (sum_totient_reciprocal_le k).trans
    have H := harmonic_le_twice_log hk (by simpa [L,X,windowX] using hL)
    have hnon : 0≤(harmonic k:ℝ) := by
      by_cases h : k=0
      · subst k; simp [harmonic]
      · exact_mod_cast (harmonic_pos h).le
    have hh : (harmonic k:ℝ) ≤ 2*L := by simpa [L,X,windowX] using H
    exact sq_le_sq' (by linarith) hh
  have nonprincipal : (∑ j ∈ J, |(switchAP N j:ℝ)-principalMass N (4*j)/(4*j).totient|) ≤
      (2*L)^2*((C+96000)*X/L^6) := by
    apply hfirst.trans
    calc
      _ ≤ ∑ m ∈ Icc 1 Q, (1/(m.totient:ℝ))*((C+96000)*X/L^6) :=
        sum_le_sum (fun m hm => mul_le_mul_of_nonneg_left (divisor m hm) (by positivity))
      _ = _ := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (harmonicCap Q qN) (by positivity)
  have onele : (1:ℝ) ≤ L^15 := one_le_pow₀ hL
  have main (j : ℕ) (hj : j ∈ J) :
      |principalMass N (4*j)/(4*j).totient - coprimeRowModel (switchRows N) (clippedLiRow N) j| ≤
        (1/(j.totient:ℝ))*(C*X/L^6) := by
    have oddj := (mem_filter.mp hj).2.1
    have jp : 0<j := (mem_Icc.mp (mem_filter.mp hj).1).1
    have mj : 0<4*j := by omega
    have jX : ((4*j:ℕ):ℝ) ≤ X := (by exact_mod_cast support j hj : ((4*j:ℕ):ℝ)≤Q).trans qX
    have r := row (4*j) 1 (1 : DirichletCharacter ℂ 1) mj jX (by decide)
      DirichletCharacter.isPrimitive_one_level_one (by simpa using onele)
    have powle : L^6 ≤ L^21 := pow_le_pow_right₀ hL (by norm_num)
    have up : C*X/L^21 ≤ C*X/L^6 := div_le_div_of_nonneg_left (by positivity) (by positivity) powle
    have tot : j.totient ≤ (4*j).totient := Nat.le_of_dvd (Nat.totient_pos.mpr mj)
      (Nat.totient_dvd_of_dvd (dvd_mul_left j 4))
    apply (principal_deviation oddj).trans
    calc
      _ ≤ (C*X/L^6)/(4*j).totient := div_le_div_of_nonneg_right (r.trans up) (by positivity)
      _ ≤ (C*X/L^6)/j.totient := div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast Nat.totient_pos.mpr jp) (by exact_mod_cast tot)
      _ = _ := by ring
  have incl : J ⊆ Icc 1 N := fun j hj => (mem_filter.mp hj).1
  have principal := (sum_le_sum main).trans
    (sum_le_sum_of_subset_of_nonneg incl (fun j _ _ => by positivity))
  have comb := (sum_le_sum (s:=J) (fun j _ => abs_sub_le (switchAP N j:ℝ)
    (principalMass N (4*j)/(4*j).totient) (coprimeRowModel (switchRows N) (clippedLiRow N) j))).trans
    (le_of_eq sum_add_distrib)
  apply comb.trans
  rw [← sum_mul] at principal
  have p := principal.trans (mul_le_mul_of_nonneg_right (harmonicCap N (by omega)) (show 0≤C*X/L^6 by positivity))
  apply (add_le_add nonprincipal p).trans_eq
  change _ = 4*(2*C+96000)*X/L^4
  field_simp <;> ring

/-- Cai and Lu's mean estimate on the balanced switched support. -/
theorem caiLu_mean : CaiLuDyadicMean := by
  obtain ⟨E,hE,mean⟩ := prime_window_mean_bound
  refine ⟨14,?_⟩
  intro ε he
  have lnN := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have big := ((tendsto_pow_atTop (by decide : 2≠0)).comp lnN).eventually_ge_atTop (2*E/ε)
  filter_upwards [mean,big,eventually_ge_atTop (2:ℕ)] with N H large hn
  have npos : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have lp := Real.log_pos npos
  have comp := Real.log_le_log (by linarith : (0:ℝ)<N) (show (N:ℝ)≤windowX N by dsimp [windowX]; linarith)
  have four := pow_le_pow_left₀ lp.le comp 4
  apply H.trans
  calc
    _ ≤ E*windowX N/(Real.log N)^4 := div_le_div_of_nonneg_left (by positivity) (by positivity) four
    _ ≤ _ := by
      change 2*E/ε ≤ (Real.log N)^2 at large
      have h := (div_le_iff₀ he).mp large
      field_simp [lp.ne']

      linarith only [h]

theorem dyadic_chen_erdos287_unconditional :
    ∀ᶠ N : ℕ in atTop, (13:ℝ)/500*N/(Real.log N)^2 ≤
      ((((Ioc (N/2) N).filter fun q => q.Prime ∧ (2*q-1).primeFactorsList.length ≤ 2 ∧
        ∀ r : ℕ, r.Prime → r ∣ 2*q-1 → (2*(N:ℝ))^(1/10:ℝ) ≤ r)).card : ℝ) :=
  eventually_atTop.mpr (dyadic_chen_of_caiLu_mean caiLu_mean)

end
end Erdos287PrimeTheory.Chen
