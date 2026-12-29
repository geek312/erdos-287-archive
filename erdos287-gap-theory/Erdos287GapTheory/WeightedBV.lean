import Erdos287GapTheory.MaynardBridge

namespace Erdos287GapTheory.AffineSieve
open Finset OAI.LargePrimeGaps ElliottHalberstamConjecture

private theorem multiplicity_prime (k p : ℕ) (hp : p.Prime) :
    divisorMultiplicity k p = k := by
  induction k with
  | zero => simp [divisorMultiplicity,hp.ne_one]
  | succ k ih =>
    have h1 : divisorMultiplicity k 1 = 1 := ArithmeticFunction.isMultiplicative_zeta.pow.map_one
    rw [divisorMultiplicity_succ,hp.divisors,sum_insert (by simp [hp.ne_one.symm]),
      sum_singleton,h1,ih]
    omega

theorem multiplicity_squarefree (k q : ℕ) (hq : Squarefree q) :
    divisorMultiplicity k q = k^q.primeFactors.card := by
  have hh := ArithmeticFunction.IsMultiplicative.map_prod_of_prime
    (f := ArithmeticFunction.zeta^k) ArithmeticFunction.isMultiplicative_zeta.pow
    q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [Nat.prod_primeFactors_of_squarefree hq] at hh
  refine hh.trans ?_
  calc
    _ = ∏ _p ∈ q.primeFactors, k := prod_congr rfl fun p hp =>
      multiplicity_prime k p (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp

/-- Weighted Cauchy--Schwarz with the divisor harmonic bound used in BV.
Only the unweighted prime error and its pointwise majorant enter. -/
theorem weighted_progression_bound (S : Finset ℕ) {Q k : ℕ}
    (hs : S ⊆ Icc 1 Q) (hsq : ∀ q ∈ S, Squarefree q)
    (e : ℕ → ℝ) {X H : ℝ} (hx : 0≤X) (he : ∀ q ∈ S, 0 ≤ e q)
    (hpoint : ∀ q ∈ S, e q ≤ X*(2:ℝ)^q.primeFactors.card/q)
    (hBV : ∑ q ∈ S, e q ≤ H) :
    (∑ q ∈ S, e q*(k:ℝ)^q.primeFactors.card)^2 ≤
      H*(X*(harmonic Q:ℝ)^(2*k^2)) := by
  have hc := weighted_sum_mul_sq_le S e (fun _ => (1:ℝ)) (fun q => (k:ℝ)^q.primeFactors.card) he
  simp only [one_mul,one_pow,mul_one] at hc
  have hp (q : ℕ) (hq : q∈S) : e q*((k:ℝ)^q.primeFactors.card)^2 ≤
      X*((divisorMultiplicity (2*k^2) q:ℝ)/q) := by
    apply (mul_le_mul_of_nonneg_right (hpoint q hq) (sq_nonneg _)).trans
    rw [multiplicity_squarefree _ _ (hsq q hq)]
    push_cast
    simp only [mul_pow,← pow_mul,div_eq_mul_inv]
    rw [Nat.mul_comm q.primeFactors.card 2]
    apply le_of_eq
    ring
  have ht : (∑ q ∈ S, e q*((k:ℝ)^q.primeFactors.card)^2) ≤ X*(harmonic Q:ℝ)^(2*k^2) := by
    apply (sum_le_sum hp).trans
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hx
    exact (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)).trans
      (sum_divisorMultiplicity_reciprocal_le _ _)
  exact hc.trans (mul_le_mul hBV ht (sum_nonneg fun i hi => mul_nonneg (he i hi) (sq_nonneg _))
    (le_trans (sum_nonneg he) hBV))

theorem dilated_BV_sum {Q D : ℕ} (hD : 0<D) {S : Finset ℕ}
    (hS : ∀ q ∈ S, D*q ∈ Icc 1 Q) (e : ℕ → ℝ)
    (h : ∀ q ∈ Icc 1 Q, 0 ≤ e q) :
    (∑ q ∈ S, e (D*q)) ≤ ∑ q ∈ Icc 1 Q, e q := by
  classical
  have hi : Function.Injective (D*·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hD he
  rw [← sum_image (f := e) (g := (D*·)) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hS) (fun q hq _ => h q hq)

private theorem squarefree_totient_lower {q : ℕ} (hs : Squarefree q) :
    q ≤ 2^q.primeFactors.card * q.totient := by
  have hq := hs.ne_zero
  have h := Nat.prod_primeFactors_of_squarefree hs
  rw [Nat.totient_eq_div_primeFactors_mul,h,Nat.div_self (Nat.pos_of_ne_zero hq),one_mul]
  calc
    q = ∏ p ∈ q.primeFactors, p := h.symm
    _ ≤ ∏ p ∈ q.primeFactors, 2*(p-1) := by
      apply prod_le_prod'
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem count_error_minorant {x l : ℕ} (hl : 0<l) : 0 ≤ E x l := by
  let _ : NeZero l := ⟨hl.ne'⟩
  exact (abs_nonneg _).trans (le_ciSup_of_le (Finite.bddAbove_range _) (1 : (ZMod l)ˣ) le_rfl)

private theorem class_count_upper {x l : ℕ} (hl : 0<l) (a : ZMod l) :
    x.primeCountingMod l a ≤ (x+1)/l+1 := by
  let _ : NeZero l := ⟨hl.ne'⟩
  have hcard : x.primeCountingMod l a ≤ (x+1).count (fun n => n ≡ a.val [MOD l]) := by
    rw [Nat.count_eq_card_filter_range]
    apply card_le_card
    intro n hn
    obtain ⟨hxn,_,he⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hxn,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    simpa using he
  rw [Nat.count_modEq_card (x+1) hl] at hcard
  split_ifs at hcard <;> omega

theorem prime_progression_pointwise {x D q : ℕ} (hD : 0<D) (hs : Squarefree q)
    (h : D*q ≤ x) : E x (D*q) ≤ 3*(x:ℝ)*2^q.primeFactors.card/q := by
  have hq : 0<q := Nat.pos_of_ne_zero hs.ne_zero
  have hl := Nat.mul_pos hD hq
  let _ : NeZero (D*q) := ⟨hl.ne'⟩
  have hqx : q ≤ x := (Nat.le_of_dvd hl (dvd_mul_left q D)).trans h
  have hxl : 0<x := hl.trans_le h
  have invbound := squarefree_totient_lower hs
  have hp := Nat.le_of_dvd (Nat.totient_pos.mpr hl) (Nat.totient_dvd_of_dvd (dvd_mul_left q D))
  have hw : (q:ℝ) ≤ (2:ℝ)^q.primeFactors.card*(D*q).totient := by
    exact_mod_cast invbound.trans (Nat.mul_le_mul_left _ hp)
  have hx' : (x.primeCounting:ℝ) ≤ 2*x := by
    have hc : x.primeCounting ≤ x+1 := Nat.count_le _
    exact_mod_cast (by omega : x.primeCounting ≤ 2*x)
  apply ciSup_le
  intro a
  rw [abs_le]
  have hp' : 0 < ((D*q).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
  have q' : 0 < (q:ℝ) := by exact_mod_cast hq
  have big : (1:ℝ) ≤ 2^q.primeFactors.card := one_le_pow₀ (by norm_num)
  have main : (x.primeCounting:ℝ)/(D*q).totient ≤ 2*x*2^q.primeFactors.card/q := by
    apply (div_le_div_iff₀ hp' q').mpr
    calc
      _ ≤ (2*(x:ℝ))*q := mul_le_mul_of_nonneg_right hx' q'.le
      _ ≤ 2*x*(2^q.primeFactors.card*(D*q).totient) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have count := class_count_upper (x := x) hl (a : ZMod (D*q))
  have divbound := Nat.div_mul_le_self (x+1) (D*q)
  have divbound' : (x+1)/(D*q)*q ≤ x+1 := (Nat.mul_le_mul_left _ (Nat.le_of_dvd hl (dvd_mul_left _ _))).trans divbound
  have hcq := Nat.mul_le_mul_right q count
  have cnt : (x.primeCountingMod (D*q) a:ℝ) ≤ 3*x/q := by
    apply (le_div_iff₀ q').mpr
    exact_mod_cast (by nlinarith : x.primeCountingMod (D*q) a*q ≤ 3*x)
  have hu : 3*(x:ℝ)/q ≤ 3*x*2^q.primeFactors.card/q :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) big) q'.le
  constructor
  · have he : 2*(x:ℝ)*2^q.primeFactors.card/q ≤ 3*x*2^q.primeFactors.card/q := by gcongr; norm_num
    linarith [Nat.cast_nonneg (α:=ℝ) (x.primeCountingMod (D*q) a)]
  · linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) x.primeCounting) hp'.le]

/-- An actual weighted consequence of the library's exponent-0.49 prime
distribution theorem. The dilation D can vary with x. -/
theorem squarefree_weighted_BV (A : ℝ) (hA : 0<A) (k : ℕ) :
    ∃ C>0, ∀ x : ℕ, 2<x → ∀ D Q : ℕ, 0<D → ∀ S : Finset ℕ,
      S ⊆ Icc 1 Q → (∀ q∈S, Squarefree q) →
      (∀ q∈S, D*q ∈ Icc 1 ⌊(x:ℝ)^(49/100:ℝ)⌋₊) →
      (∀ q∈S, D*q ≤ x) →
      (∑ q ∈ S, E x (D*q)*(k:ℝ)^q.primeFactors.card)^2 ≤
        (C*x/(Real.log x)^A)*(3*x*(harmonic Q:ℝ)^(2*k^2)) := by
  obtain ⟨C,hC,hbv⟩ := distribution_49 A hA
  refine ⟨C,hC,?_⟩
  intro x hx D Q hD S hS hs hcut hlen
  have hd := dilated_BV_sum hD hcut (E x) (fun l hl => count_error_minorant (mem_Icc.mp hl).1)
  exact weighted_progression_bound S hS hs _ (by positivity)
    (fun q hq => count_error_minorant (mem_Icc.mp (hcut q hq)).1)
    (fun q hq => prime_progression_pointwise hD (hs q hq) (hlen q hq))
    (hd.trans (hbv x hx))

end Erdos287GapTheory.AffineSieve
