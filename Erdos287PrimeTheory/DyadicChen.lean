import Erdos287PrimeTheory.Certificates.ChenSplineCert

/-! A finite Chen inequality for the actual dyadic sequence. Square factors are charged
separately so that the divisor loss counts distinct primes, as in the sieve. -/
namespace Erdos287PrimeTheory.Chen

abbrev companion (q : ℕ) := 2*q - 1

/-- Count prime factors at or above the cube-root switch, with multiplicity. -/
private def high (X : ℕ) (l : List ℕ) := l.countP (fun p => X ≤ p^3)

private theorem high_product (X : ℕ) (l : List ℕ) (hp : ∀ p ∈ l, 1 ≤ p) :
    X^(high X l) ≤ l.prod^3 := by
  induction l with
  | nil => simp [high]
  | cons p l ih =>
    have hp' := hp p (by simp)
    have H := ih (fun x hx => hp x (by simp [hx]))
    by_cases hx : X ≤ p^3
    · have hc : high X (p :: l) = high X l + 1 := by simp [high, hx]
      rw [hc, pow_succ, List.prod_cons, mul_pow, Nat.mul_comm (p^3)]
      exact Nat.mul_le_mul H hx
    · simp [high,hx,mul_pow] at H ⊢
      exact H.trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem high_le_two {m X : ℕ} (hm : 0 < m) (hx : m < X) :
    high X m.primeFactorsList ≤ 2 := by
  have h := high_product X m.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).one_lt.le)
  rw [Nat.prod_primeFactorsList hm.ne'] at h
  by_contra! hc
  have hp : X^3 ≤ X^(high X m.primeFactorsList) :=
    Nat.pow_le_pow_right (by omega) hc
  exact (not_le_of_gt (Nat.pow_lt_pow_left hx (by decide : 3 ≠ 0))) (hp.trans h)

/-- Condition Ω(m)≤2 for rough companions. -/
def almost (m : ℕ) : Bool := m.primeFactorsList.length ≤ 2

/-- The switched triple has exactly two cube-root-or-larger prime factors. -/
def switched (X m : ℕ) : Bool :=
  m.primeFactorsList.length = 3 ∧ high X m.primeFactorsList = 2

/-- Number of distinct factors below the switching point. -/
def charge (X m : ℕ) : ℕ :=
  let l := m.primeFactorsList.dedup
  l.length - high X l

def repeated (m : ℕ) : Bool := !decide m.primeFactorsList.Nodup

/-- With unit charges scaled by two this is the finite pointwise Chen inequality. -/
theorem chen_pointwise {m X : ℕ} (hm : 0 < m) (hx : m < X) :
    2 ≤ (if almost m then 2 else 0) + charge X m +
        (if switched X m then 1 else 0) + (if repeated m then 2 else 0) := by
  by_cases hrep : m.primeFactorsList.Nodup
  · have H := high_le_two hm hx
    simp [almost, charge, switched, repeated, hrep, List.dedup_eq_self.mpr hrep]
    split_ifs <;> omega
  · simp [repeated,hrep]

/-- Dyadic primes whose companion is (2N)^(1/10)-rough, expressed by integer powers. -/
def roughPrimes (N : ℕ) : Finset ℕ :=
  ((Finset.Ioc (N/2) N).filter Nat.Prime).filter fun q =>
    (companion q).primeFactorsList.all (fun p => decide (2*N ≤ p^10))

def goodCount (N : ℕ) : ℕ :=
  ((roughPrimes N).filter (fun q => almost (companion q))).card

def distinctLoss (N : ℕ) : ℕ := ∑ q ∈ roughPrimes N, charge (2*N) (companion q)

def tripleCount (N : ℕ) : ℕ :=
  ((roughPrimes N).filter (fun q => switched (2*N) (companion q))).card

def squarefulCount (N : ℕ) : ℕ :=
  ((roughPrimes N).filter (fun q => repeated (companion q))).card

/-- The entire arithmetic reduction is unconditional, for every N including 0. -/
theorem chen_count_reduction (N : ℕ) :
    2 * (roughPrimes N).card ≤ 2*goodCount N + distinctLoss N +
      tripleCount N + 2*squarefulCount N := by
  have H (q : ℕ) (hq : q ∈ roughPrimes N) := by
    have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1)
    have hb := (Finset.mem_Ioc.mp hq'.1).2
    have hp := hq'.2.two_le
    exact chen_pointwise (m := companion q) (X := 2*N) (by unfold companion; omega) (by unfold companion; omega)
  have hs := Finset.sum_le_sum H
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hs
  have indicator (f : ℕ → Bool) (c : ℕ) :
      (∑ q ∈ roughPrimes N, if f q then c else 0) =
        ((roughPrimes N).filter fun q => f q).card * c := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  rw [indicator (fun q => almost (companion q)) 2,
      indicator (fun q => switched (2*N) (companion q)) 1,
      indicator (fun q => repeated (companion q)) 2] at hs
  simpa [goodCount,distinctLoss,tripleCount,squarefulCount,Nat.mul_comm] using hs

/-- The scalar transfer preserves a strictly positive lower bound when the three
arithmetic estimates are available. Counts on the right are actual finite sums. -/
theorem dyadic_chen_of_bounds (N : ℕ) {scale base loss switch error : ℝ}
    (hrough : base*scale ≤ ((roughPrimes N).card : ℝ))
    (hloss : (distinctLoss N : ℝ) ≤ 2*loss*scale)
    (htriple : (tripleCount N : ℝ) ≤ 2*switch*scale)
    (hsq : (squarefulCount N : ℝ) ≤ error*scale) :
    (base-loss-switch-error)*scale ≤ (goodCount N : ℝ) := by
  have h : 2 * ((roughPrimes N).card : ℝ) ≤ 2*(goodCount N : ℝ) +
      (distinctLoss N : ℝ) + (tripleCount N : ℝ) + 2*(squarefulCount N : ℝ) := by
    exact_mod_cast chen_count_reduction N
  linarith


private def squareFibre (N p : ℕ) :=
  (roughPrimes N).filter fun q => p*p ∣ companion q

private theorem fibre_le (N p : ℕ) (hp : 0 < p) :
    (squareFibre N p).card ≤ 2*N/(p*p) := by
  calc
    _ ≤ (Finset.Ioc 0 (2*N/(p*p))).card := by
      apply Finset.card_le_card_of_injOn (fun q => companion q/(p*p))
      · intro q hq
        obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hq
        obtain ⟨hI,hp'⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr).1
        have hqN := (Finset.mem_Ioc.mp hI).2
        have hpq := hp'.two_le
        have hm : 0 < companion q := by unfold companion; omega
        have hprod : 0 < p*p := by positivity
        apply Finset.mem_Ioc.mpr
        exact ⟨Nat.div_pos (Nat.le_of_dvd hm hd) hprod,
          Nat.div_le_div_right (by unfold companion; omega)⟩
      · intro q hq r hr h
        have hq' := (Finset.mem_filter.mp hq).2
        have hr' := (Finset.mem_filter.mp hr).2
        have ht := congrArg (fun j => j*(p*p)) h
        change companion q/(p*p)*(p*p) = companion r/(p*p)*(p*p) at ht
        rw [Nat.div_mul_cancel hq', Nat.div_mul_cancel hr'] at ht
        unfold companion at ht
        omega
    _ = _ := by simp

private theorem squareful_cover {N z : ℕ}
    (hz : ∀ p : ℕ, 2*N ≤ p^10 → z ≤ p) :
    squarefulCount N ≤ ∑ p ∈ Finset.Ico z (2*N+1), 2*N/(p*p) := by
  calc
    _ ≤ ((Finset.Ico z (2*N+1)).biUnion (squareFibre N)).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hr,hsq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hpI,hR⟩ := Finset.mem_filter.mp hr
      obtain ⟨hI,hprime⟩ := Finset.mem_filter.mp hpI
      have hqN := (Finset.mem_Ioc.mp hI).2
      have hq2 := hprime.two_le
      have hm : 0 < companion q := by unfold companion; omega
      have hn : ¬Squarefree (companion q) := by
        simpa [repeated, Nat.squarefree_iff_nodup_primeFactorsList hm.ne'] using hsq
      rw [Nat.squarefree_iff_prime_squarefree] at hn
      push Not at hn
      obtain ⟨p,hp,hd⟩ := hn
      have hd' : p ∣ companion q := (dvd_mul_right p p).trans hd
      have hmemp := (Nat.mem_primeFactorsList_iff_dvd hm.ne' hp).mpr hd'
      have hpz : z ≤ p := hz p (by simpa using List.all_eq_true.mp hR p hmemp)
      have hpm := Nat.le_of_dvd hm hd'
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ico.mpr ⟨hpz,by unfold companion at hpm; omega⟩,
        Finset.mem_filter.mpr ⟨hr,hd⟩⟩
    _ ≤ ∑ p ∈ Finset.Ico z (2*N+1), (squareFibre N p).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p _
      by_cases h : p = 0
      · subst p
        have he : squareFibre N 0 = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro q hq
          obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hq
          have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.two_le
          simp [companion] at hd
          omega
        simp [he]
      · exact fibre_le N p (Nat.pos_of_ne_zero h)

private theorem square_sum {z b : ℕ} (hz : 0 < z) (hb : z ≤ b) :
    (∑ p ∈ Finset.Ico z b, 1/(p : ℝ)^2) ≤ 2/(z : ℝ)-2/(b : ℝ) := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hp : 0 < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le hz hb)
    have hnext : 0 < (b : ℝ)+1 := by positivity
    have hstep : 1/(b : ℝ)^2 ≤ 2/b - 2/(b+1) := by
      field_simp
      have h1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      nlinarith [sq_nonneg ((b : ℝ)-1), mul_nonneg (sub_nonneg.mpr h1) hp.le]
    rw [Finset.sum_Ico_succ_top hb]
    push_cast
    linarith

/-- Uniform elementary error in the Chen decomposition; no distribution hypothesis. -/
theorem squareful_error_bound (N : ℕ) (hN : 0 < N) :
    (squarefulCount N : ℝ) ≤ 2*(2*(N : ℝ))^(9/10 : ℝ) := by
  let X : ℝ := 2*N
  let z := ⌈X^(1/10 : ℝ)⌉₊
  have hx : 0 < X := by dsimp [X]; positivity
  have hr : 0 < X^(1/10 : ℝ) := Real.rpow_pos_of_pos hx _
  have hz : 0 < z := Nat.ceil_pos.mpr hr
  have cutoff (p : ℕ) (h : 2*N ≤ p^10) : z ≤ p := by
    apply Nat.ceil_le.mpr
    have h' : X ≤ (p : ℝ)^10 := by dsimp [X]; exact_mod_cast h
    rw [one_div]
    apply (Real.rpow_inv_le_iff_of_pos hx.le (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) < 10)).mpr
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h'
  have hbound (p : ℕ) : ((2*N/(p*p) : ℕ) : ℝ) ≤ X * (1/(p : ℝ)^2) := by
    by_cases hp : p = 0
    · simp [hp]
    · have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
      have h := Nat.div_mul_le_self (2*N) (p*p)
      have hc : ((2*N/(p*p) : ℕ) : ℝ)*((p : ℝ)*(p : ℝ)) ≤ X := by dsimp [X]; exact_mod_cast h
      rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]; simpa [pow_two] using hc
  have hzb : z ≤ 2*N+1 := by
    apply Nat.le_trans (cutoff (2*N) ?_) (by omega)
    exact Nat.le_self_pow (by norm_num) (2*N)
  have hrz : X^(1/10 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  calc
    (squarefulCount N : ℝ) ≤ ∑ p ∈ Finset.Ico z (2*N+1), ((2*N/(p*p) : ℕ) : ℝ) := by
      exact_mod_cast squareful_cover cutoff
    _ ≤ ∑ p ∈ Finset.Ico z (2*N+1), X*(1/(p : ℝ)^2) :=
      Finset.sum_le_sum fun p _ => hbound p
    _ ≤ X*(2/(z : ℝ)) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hx.le
      have h := square_sum hz hzb
      have hv : 0 ≤ (2 : ℝ)/(↑(2*N+1) : ℝ) := by positivity
      linarith
    _ ≤ X*(2/X^(1/10 : ℝ)) := by gcongr
    _ = 2*(2*(N : ℝ))^(9/10 : ℝ) := by
      change X*(2/X^(1/10 : ℝ)) = 2*X^(9/10 : ℝ)
      rw [show (9/10 : ℝ) = 1-1/10 by norm_num, Real.rpow_sub hx, Real.rpow_one]
      ring


open Filter Asymptotics in
/-- The squareful error is negligible on the natural N/log²N scale. -/
theorem squareful_negligible :
    (fun N : ℕ => (squarefulCount N : ℝ)) =o[atTop]
      (fun N : ℕ => (N : ℝ)/(Real.log N)^2) := by
  apply isLittleO_iff.mpr
  intro c hc
  have hg := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1/10)).bound
    (show 0 < c/4 by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hg,
      eventually_ge_atTop (2 : ℕ)] with N hlog hN
  have npos : 0 < N := by omega
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hl := Real.log_pos hn
  have hcut : 2^(9/10 : ℝ) ≤ (2 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ 2 by norm_num) (show (9/10 : ℝ) ≤ 1 by norm_num)
  have hit : (Real.log N)^2 ≤ c/4*(N : ℝ)^(1/10 : ℝ) := by
    simpa only [Function.comp_apply,Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log N)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hlog
  have pairs : (N : ℝ)^(9/10 : ℝ)*(N : ℝ)^(1/10 : ℝ) = N := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hs := squareful_error_bound N npos
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)] at hs
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (squarefulCount N)),
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) N) (sq_nonneg (Real.log N)))]
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hl)]
  calc
    _ ≤ (4*(N : ℝ)^(9/10 : ℝ))*(Real.log N)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hcut (Real.rpow_nonneg (Nat.cast_nonneg N) (9/10 : ℝ))]
    _ ≤ 4*(N : ℝ)^(9/10 : ℝ)*(c/4*(N : ℝ)^(1/10 : ℝ)) := by gcongr
    _ = c*N := by linear_combination c*pairs

/-- Three remaining arithmetic bounds suffice; the squareful error is explicit. -/
theorem dyadic_chen_three_estimates (N : ℕ) (hN : 0 < N) {scale base loss switch : ℝ}
    (hrough : base*scale ≤ ((roughPrimes N).card : ℝ))
    (hloss : (distinctLoss N : ℝ) ≤ 2*loss*scale)
    (htriple : (tripleCount N : ℝ) ≤ 2*switch*scale) :
    (base-loss-switch)*scale - 2*(2*(N : ℝ))^(9/10 : ℝ) ≤ (goodCount N : ℝ) := by
  have h : 2 * ((roughPrimes N).card : ℝ) ≤ 2*(goodCount N : ℝ) +
      (distinctLoss N : ℝ) + (tripleCount N : ℝ) + 2*(squarefulCount N : ℝ) := by
    exact_mod_cast chen_count_reduction N
  linarith [squareful_error_bound N hN]


open Filter in
/-- A conditional positive dyadic P₂ conclusion from the rough lower sieve and
the combined divisor and switched-triple upper sieve, with explicit error budgets.
Take k to be the twin-prime constant in the intended arithmetic application. -/
theorem dyadic_chen_of_model_estimates {k : ℝ} (hk : 0 < k)
    (hrough : ∀ᶠ N : ℕ in atTop, (4*Real.log 4-1/100)*(k*((N : ℝ)/(Real.log N)^2))
      ≤ ((roughPrimes N).card : ℝ))
    (hupper : ∀ᶠ N : ℕ in atTop, (distinctLoss N : ℝ) + (tripleCount N : ℝ) ≤
      2*((∫ t in (1/10 : ℝ)..(1/3), chenLoss t)+1/100)*(k*((N : ℝ)/(Real.log N)^2))) :
    ∀ᶠ N : ℕ in atTop, (1/25 : ℝ)*(k*((N : ℝ)/(Real.log N)^2)) ≤ (goodCount N : ℝ) := by
  have he := squareful_negligible.bound (show 0 < k/100 by positivity)
  filter_upwards [hrough,hupper,he] with N hr hl hs
  let u : ℝ := (N : ℝ)/(Real.log N)^2
  have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg N) (sq_nonneg _)
  have hsq : (squarefulCount N : ℝ) ≤ k/100*u := by
    change ‖(squarefulCount N : ℝ)‖ ≤ k/100*‖u‖ at hs
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (squarefulCount N)),abs_of_nonneg hu] using hs
  have hc : 2 * ((roughPrimes N).card : ℝ) ≤ 2*(goodCount N : ℝ) +
      (distinctLoss N : ℝ) + (tripleCount N : ℝ) + 2*(squarefulCount N : ℝ) := by
    exact_mod_cast chen_count_reduction N
  change (4*Real.log 4-1/100)*(k*u) ≤ _ at hr
  change _ ≤ 2*((∫ t in (1/10 : ℝ)..(1/3), chenLoss t)+1/100)*(k*u) at hl
  change 1/25*(k*u) ≤ _
  have hm := mul_le_mul_of_nonneg_right chen_model_margin (mul_nonneg hk.le hu)
  linarith

end Erdos287PrimeTheory.Chen
