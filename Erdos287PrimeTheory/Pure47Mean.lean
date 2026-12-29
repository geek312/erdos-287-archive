import Erdos287PrimeTheory.Pure47Progression
import Erdos287PrimeTheory.Pure47Large
import Erdos287PrimeTheory.Pure47Small
import Erdos287PrimeTheory.Pure47Lift

/-! Unconditional average progression error for ordered rough triples. -/
open Finset Filter Real OAI.LargePrimeGaps Erdos287PrimeTheory.Chen
open scoped Classical Topology
namespace Erdos287PrimeTheory.Pure47
noncomputable section
private theorem complete_conductor_sum {N m Q : ℕ} {C : ℝ} (hC : 0<C)
    (X L : ℝ) (hX : 0<X) (hL : 1≤L)
    (minor : ∀ d : ℕ, 0<d → (d:ℝ)≤L^15 → primitiveMass N m d/d.totient ≤ C*X/L^21)
    (major : (∑ d ∈ (Icc 1 Q).filter (fun d : ℕ => L^15 < d), primitiveMass N m d/d.totient) ≤ 96000*X/L^6) :
    (∑ d ∈ Icc 1 Q, primitiveMass N m d/d.totient) ≤ (C+96000)*X/L^6 := by
  let s := (Icc 1 Q).filter (fun d : ℕ => ¬ L^15 < d)
  let f (d : ℕ) := primitiveMass N m d/(d.totient:ℝ)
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

theorem rough_triprime_mean :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ oddSwitchModuli 14 N,
        |(rowProgression N j:ℝ) - coprimeRowModel (rows N) (clippedLiRow N) j|) ≤
        E*windowX N/(Real.log (windowX N))^4 := by
  obtain ⟨C,hC,rowBounds⟩ := rough_row_errors 15 21
  have xinf : Tendsto windowX atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num)
  refine ⟨4*(2*C+96000),by positivity,?_⟩
  filter_upwards [rowBounds,large_conductors,(Real.tendsto_log_atTop.comp xinf).eventually_ge_atTop 1,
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
  have hfirst := rough_moduli_lift N 14 Q support
  have divisor (m : ℕ) (hm : m ∈ Icc 1 Q) :
      (∑ d ∈ Icc 1 Q, primitiveMass N m d/d.totient) ≤ (C+96000)*X/L^6 := by
    apply complete_conductor_sum hC X L xp hL _ (large m Q qlevel)
    intro d hd hlevel
    apply small_character_mass47 hd (by positivity)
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
  have nonprincipal : (∑ j ∈ J, |(rowProgression N j:ℝ)-rowPrincipalMass N (4*j)/(4*j).totient|) ≤
      (2*L)^2*((C+96000)*X/L^6) := by
    apply hfirst.trans
    calc
      _ ≤ ∑ m ∈ Icc 1 Q, (1/(m.totient:ℝ))*((C+96000)*X/L^6) :=
        sum_le_sum (fun m hm => mul_le_mul_of_nonneg_left (divisor m hm) (by positivity))
      _ = _ := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (harmonicCap Q qN) (by positivity)
  have onele : (1:ℝ) ≤ L^15 := one_le_pow₀ hL
  have main (j : ℕ) (hj : j ∈ J) :
      |rowPrincipalMass N (4*j)/(4*j).totient - coprimeRowModel (rows N) (clippedLiRow N) j| ≤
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
    apply (principal_deviation47 oddj).trans
    calc
      _ ≤ (C*X/L^6)/(4*j).totient := div_le_div_of_nonneg_right (r.trans up) (by positivity)
      _ ≤ (C*X/L^6)/j.totient := div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast Nat.totient_pos.mpr jp) (by exact_mod_cast tot)
      _ = _ := by ring
  have incl : J ⊆ Icc 1 N := fun j hj => (mem_filter.mp hj).1
  have principal := (sum_le_sum main).trans
    (sum_le_sum_of_subset_of_nonneg incl (fun j _ _ => by positivity))
  have comb := (sum_le_sum (s:=J) (fun j _ => abs_sub_le (rowProgression N j:ℝ)
    (rowPrincipalMass N (4*j)/(4*j).totient) (coprimeRowModel (rows N) (clippedLiRow N) j))).trans
    (le_of_eq sum_add_distrib)
  apply comb.trans
  rw [← sum_mul] at principal
  have p := principal.trans (mul_le_mul_of_nonneg_right (harmonicCap N (by omega)) (show 0≤C*X/L^6 by positivity))
  apply (add_le_add nonprincipal p).trans_eq
  change _ = 4*(2*C+96000)*X/L^4
  field_simp <;> ring


/-- The two-prime coefficient lies in the bilinear range up to X^(2/3). -/
theorem rough_product_range {N r s : ℕ} (h : (r,s) ∈ rows N) :
    (windowX N)^(6/11:ℝ) < (r:ℝ)*s ∧ (r:ℝ)*s < (windowX N)^(2/3:ℝ) := by
  obtain ⟨_,_,hr,_,hs,_,cut,hrs,endpt⟩ := mem_rows.mp h
  have xp : 0<windowX N := by dsimp [windowX]; exact_mod_cast (show 0<2*N by omega)
  have sc : (windowX N)^(3/11:ℝ) < s := cut.trans_le (by exact_mod_cast hrs)
  constructor
  · rw [show (6/11:ℝ)=3/11+3/11 by norm_num,Real.rpow_add xp]
    exact mul_lt_mul cut sc.le (Real.rpow_pos_of_pos xp _) (Nat.cast_nonneg r)
  · have bound : (r*s)^3 < (2*N)^2 := calc
      (r*s)^3 = r*(r^2*s^3) := by ring
      _ ≤ s*(r^2*s^3) := Nat.mul_le_mul_right _ hrs
      _ = (r*s^2)^2 := by ring
      _ < _ := Nat.pow_lt_pow_left endpt (by decide)
    have cap : ((r:ℝ)*s)^3 < (windowX N)^2 := by dsimp [windowX]; exact_mod_cast bound
    by_contra! bad
    have lower := pow_le_pow_left₀ (Real.rpow_nonneg xp.le _) bad 3
    have id : ((windowX N)^(2/3:ℝ))^3 = (windowX N)^2 := by
      rw [←Real.rpow_natCast,←Real.rpow_mul xp.le,show (2/3:ℝ)*(3:ℕ)=2 by norm_num,Real.rpow_ofNat]
    linarith only [lower,id,cap]

/-- The third-prime endpoint in every occupied row exceeds X^(1/3)/2. -/
theorem rough_third_lower {N r s t : ℕ} (h : (r,s) ∈ rows N) (hp : t.Prime) (hl : N≤r*s*t) :
    (windowX N)^(1/3:ℝ)/2 < t := by
  have xp : 0<windowX N := by
    have hcap := (mem_rows.mp h).2.2.2.2.2.2.2.2
    dsimp [windowX]
    exact_mod_cast (show 0<2*N by omega)
  have rx := (rough_product_range h).2
  have lo : (N:ℝ) ≤ (r:ℝ)*s*t := by exact_mod_cast hl
  have mid := mul_lt_mul_of_pos_right rx (show 0<(t:ℝ) by exact_mod_cast hp.pos)
  have id : (windowX N)^(1/3:ℝ)*(windowX N)^(2/3:ℝ)=windowX N := by
    rw [←Real.rpow_add xp,show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one]
  have upper : (windowX N)^(1/3:ℝ)*(windowX N)^(2/3:ℝ) <
      (2*(t:ℝ))*(windowX N)^(2/3:ℝ) := by
    rw [id]
    change 2*(N:ℝ) < _
    nlinarith only [lo,mid]
  have := (mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos xp (2/3:ℝ))).mp upper
  linarith

/-- The distribution estimate on the exact unsieved sequence used by the
upper Rosser sieve, including its modulo-four restriction. -/
theorem rough_triprime_progression_mean :
    ∃ E : ℝ, 0<E ∧ ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ oddSwitchModuli 14 N, |(ParameterizedChen.tripleProgression N (3/11) j:ℝ) -
        coprimeRowModel (rows N) (clippedLiRow N) j|) ≤ E*windowX N/(Real.log (windowX N))^4 := by
  obtain ⟨E,hE,mean⟩ := rough_triprime_mean
  refine ⟨E,hE,?_⟩
  filter_upwards [mean] with N h
  calc
    _ = ∑ j ∈ oddSwitchModuli 14 N, |(rowProgression N j:ℝ) -
        coprimeRowModel (rows N) (clippedLiRow N) j| := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [progression_eq_sum_rows N j (mem_filter.mp hj).2.1,rowProgression]
    _ ≤ _ := h

end
end Erdos287PrimeTheory.Pure47

