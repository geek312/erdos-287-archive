import Erdos287PrimeTheory.Sieve.FifthProgressions
import Erdos287PrimeTheory.Sieve.RoughParameters

open Filter Finset Chen.LinearSieve Erdos287PrimeTheory.RoughSieve
open scoped Topology Classical
namespace Erdos287PrimeTheory.FifthSieve
noncomputable section

def reverseCount (N z : ℕ) : ℕ :=
  ((block N).filter fun p => p%4=1 ∧ (RoughSieve.primorial z).Coprime ((p+1)/2)).card

private theorem signed_upper (N z : ℕ) (D : ℝ) :
    (∑ d ∈ (RoughSieve.primorial z).divisors, weight z D d * mass N (4*d)) ≤
      (reverseCount N z : ℝ)*Real.log (2*N:ℕ) := by
  have hodd := odd_primorial z
  have e (d : ℕ) (hd : d ∈ (RoughSieve.primorial z).divisors) (p : ℕ) :
      p % (4*d) = residueClass (4*d) ↔ p%4=1 ∧ d ∣ (p+1)/2 := by
    have ho := Odd.of_dvd_nat hodd (Nat.mem_divisors.mp hd).1
    have pos := Nat.pos_of_mem_divisors hd
    rw [class_at ho]
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show 2*d-1 < 4*d by omega)] using residue (n:=p) ho
  calc
    _ = ∑ p ∈ block N, (∑ d ∈ (RoughSieve.primorial z).divisors,
        if p%4=1 ∧ d ∣ (p+1)/2 then weight z D d else 0)*Real.log p := by
      simp only [mass,Finset.mul_sum,Finset.sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro d hd
      exact if_congr (e d hd p) rfl rfl
    _ ≤ ∑ p ∈ block N, if p%4=1 ∧ (RoughSieve.primorial z).Coprime ((p+1)/2) then Real.log (2*N:ℕ) else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hI,pr⟩ := mem_filter.mp hp
      have ple := (mem_Ioc.mp hI).2
      have hlog := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pr.one_le)
      have h := mul_le_mul_of_nonneg_right (pointwise z D ((p+1)/2)) hlog
      by_cases h4 : p%4=1
      · simp only [h4,true_and] at *
        split_ifs at h ⊢ with hc
        · simpa only [one_mul] using h.trans (by simpa only [one_mul] using
            (Real.log_le_log (show (0:ℝ) < p by exact_mod_cast pr.pos)
              (show (p:ℝ) ≤ ((2*N:ℕ):ℝ) by exact_mod_cast ple)))
        · simpa only [zero_mul] using h
      · simp [h4]
    _ = _ := by rw [← Finset.sum_filter]; simp [reverseCount]

theorem reverse_count_times_log {N z Q : ℕ} {D : ℝ} (hD : 1 < D) (hQ : 4*D < (Q:ℝ)+1) :
    (N:ℝ)/2*rosserEval (oddPrimes z) primeDensity (z+1) false D -
      (∑ b ∈ Icc 1 Q, deviation N b) ≤ (reverseCount N z:ℝ)*Real.log (2*N:ℕ) := by
  have main := rosser_main_sum (oddPrimes z) (fun _ => primes) (z+1) false D primeDensity density_mult
  change (∑ d ∈ (RoughSieve.primorial z).divisors, weight z D d*primeDensity d) = _ at main
  have hsum : |(∑ d ∈ (RoughSieve.primorial z).divisors, weight z D d*mass N (4*d)) -
      (N:ℝ)/2*rosserEval (oddPrimes z) primeDensity (z+1) false D| ≤
      ∑ b ∈ Icc 1 Q, deviation N b := by
    rw [← main,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    let S := (RoughSieve.primorial z).divisors.filter (fun d => 4*d ≤ Q)
    have inc : S.image (4*·) ⊆ Icc 1 Q := by
      intro b hb
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
      have hh := mem_filter.mp hd
      have hp := Nat.pos_of_mem_divisors hh.1
      exact mem_Icc.mpr ⟨by omega,hh.2⟩
    have inj : ∀ a ∈ S, ∀ b ∈ S, 4*a=4*b → a=b := by intros; omega
    have major := Finset.sum_le_sum_of_subset_of_nonneg inc (fun b _ _ => abs_nonneg
      (mass N b - (N:ℝ)/b.totient))
    change (∑ b ∈ S.image (4*·), deviation N b) ≤ _ at major
    rw [sum_image (fun a ha b hb eq => inj a ha b hb eq),Finset.sum_filter] at major
    apply le_trans _ major
    apply sum_le_sum
    intro d hd
    by_cases hdQ : 4*d ≤ Q
    · rw [if_pos hdQ]
      have ho := Odd.of_dvd_nat (odd_primorial z) (Nat.mem_divisors.mp hd).1
      have hcop : Nat.Coprime 4 d := by simpa using (Nat.coprime_two_left.mpr ho).pow_left 2
      have phi : ((4*d).totient : ℝ) = 2*(d.totient:ℝ) := by
        rw [Nat.totient_mul hcop,show Nat.totient 4=2 by decide]
        push_cast
        rfl
      unfold deviation
      rw [phi,show weight z D d*mass N (4*d) - (N:ℝ)/2*(weight z D d*primeDensity d) =
        weight z D d*(mass N (4*d)-(N:ℝ)/(2*d.totient)) by rw [primeDensity_apply]; ring,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_rosserCoefficient_le_one _ _ _ _ _)
    · have hb : (Q:ℝ)+1 ≤ 4*(d:ℝ) := by exact_mod_cast (show Q+1 ≤ 4*d by omega)
      have hzero := rosserCoefficient_eq_zero_of_level (oddPrimes z) (fun _ => primes)
        (z+1) false D hD d (by linarith)
      simp [weight,hzero,hdQ]
  linarith [(abs_le.mp hsum).1,signed_upper N z D]

/-- The parity condition and the somewhat stronger (2N)^(1/5) cutoff imply the
registered roughness test on the closed interval [N,2N]. -/
theorem reverse_le_fifth (N : ℕ) (hN : 3 ≤ N) : reverseCount N (rootCutoff 5 N) ≤
    (((Ioc N (2*N)).filter Nat.Prime).filter (fun p => p%4=1 ∧ N < ((p+1)/2).minFac^5)).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hb,h4,hc⟩ := mem_filter.mp hp
  obtain ⟨hI,pr⟩ := mem_filter.mp hb
  obtain ⟨hpN,hp2N⟩ := mem_Ioc.mp hI
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpN,hp2N⟩,pr⟩,h4,?_⟩
  let m := (p+1)/2
  let r := m.minFac
  change N < r^5
  by_contra! hn
  have hm : m ≠ 1 := by dsimp [m]; omega
  have hr : r.Prime := Nat.minFac_prime hm
  have hd : r ∣ m := Nat.minFac_dvd _
  have hgt : 2 < r := by
    have h2 := hr.two_le
    by_contra! hle
    have eq : r=2 := by omega
    rw [eq] at hd
    dsimp [m] at hd
    omega
  have hpow : (r:ℝ)^5 ≤ 2*(N:ℝ) := by exact_mod_cast (hn.trans (show N ≤ 2*N by omega))
  have hcut : r ≤ rootCutoff 5 N := by
    apply Nat.le_floor
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (r:ℝ)^5) hpow (by norm_num : (0:ℝ) ≤ 1/5)
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg r)] at h
    norm_num at h ⊢
    exact h
  have hmem : r ∈ oddPrimes (rootCutoff 5 N) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hcut⟩,hr⟩
  exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt (Finset.dvd_prod_of_mem id hmem) hd) hc

/-- The model excess absorbs the factor-four support padding and the loss from
the dyadic logarithmic weight. The count has the endpoints of the registry. -/
theorem fifth_of_polynomial (massBound : ∀ᶠ N : ℕ in atTop, 2*(104/100+1/1000:ℝ) ≤
    rosserEval (oddPrimes (rootCutoff 5 N)) primeDensity (rootCutoff 5 N+1) false
      (sieveLevel 5 (999/400) N)*Real.log N) :
    ∀ᶠ N : ℕ in atTop, (104/100:ℝ)*N/(Real.log N)^2 ≤
      ((((Ioc N (2*N)).filter Nat.Prime).filter (fun p => p%4=1 ∧ N < ((p+1)/2).minFac^5)).card : ℝ) := by
  let z := rootCutoff 5
  let D := sieveLevel 5 (999/400)
  have pad := ((tendsto_rpow_atTop (show (0:ℝ)<1/10000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4
  have large := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2000*Real.log 2)
  filter_upwards [massBound,reverse_bv (β:=4997/10000) (η:=1/10000)
    (by norm_num) (by norm_num) (by norm_num),level_gt_one 5 (by decide) (s:=999/400) (by norm_num),
    level_supported 5 (s:=999/400) (β:=4996/10000) (by norm_num) (by norm_num),pad,large,
    eventually_ge_atTop (3:ℕ)] with N mass remn lev hs hp hlarge hN
  have np : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1<N by omega))
  change (4:ℝ) ≤ (N:ℝ)^(1/10000:ℝ) at hp
  have hpad : 4*D N ≤ (N:ℝ)^(4997/10000:ℝ) := calc
    4*D N ≤ (N:ℝ)^(1/10000:ℝ)*(N:ℝ)^(4996/10000:ℝ) :=
      mul_le_mul hp hs (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add np]; norm_num
  have aux := reverse_count_times_log (N:=N) (z:=z N) lev
    (hpad.trans_lt (Nat.lt_floor_add_one _))
  have h := mul_le_mul_of_nonneg_right ((sub_le_sub_left remn _).trans aux) hl.le
  rw [sub_mul,div_mul_cancel₀ _ hl.ne'] at h
  have log2 : Real.log ((2*N:ℕ):ℝ) ≤ (1+1/2000)*Real.log N := by
    push_cast
    rw [Real.log_mul (by norm_num) np.ne']
    change 2000*Real.log 2 ≤ Real.log N at hlarge
    linarith
  have hsieve := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α:=ℝ) N)
  have hcount := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) (reverseCount N (z N)))) hl.le
  have target : (104/100:ℝ)*N/(Real.log N)^2 ≤ (reverseCount N (z N):ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
    change _ ≤ _ at hsieve
    change _ ≤ _ at h
    dsimp only [D,z] at *
    nlinarith only [hsieve,h,hcount,np.le]
  exact target.trans (by exact_mod_cast reverse_le_fifth N hN)


end
end Erdos287PrimeTheory.FifthSieve
