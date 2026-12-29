import Erdos287.SharedBasic
import Erdos287.Scheme1Constellation
import Erdos287.Scheme2ParityLock

/-! Prime-power obstructions and two-sided harmonic bounds for unit fractions.
The estimates use adjacent integer pairs and elementary log inequalities. -/
namespace Erdos287.Scheme3

open Finset Scheme1 Scheme2

/-! ### Prime powers and the two parity classes -/

/-- A positive prime-power level is attained by the lcm exactly when a member attains it. -/
theorem prime_pow_dvd_finset_lcm_iff {p t : ℕ} (hp : Nat.Prime p) (ht : 1 ≤ t)
    {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) :
    p ^ t ∣ S.lcm id ↔ ∃ b ∈ S, p ^ t ∣ b := by
  have nonzero : ∀ x ∈ S, id x ≠ 0 := fun x hx => (hS x hx).ne'
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr nonzero),
    factorization_lcm nonzero, Finset.le_sup_iff (show (⊥ : ℕ) < t from ht)]
  exact exists_congr fun b => and_congr_right fun hb =>
    (hp.pow_dvd_iff_le_factorization (k := t) (hS b hb).ne').symm

/-- Removing one denominator leaves a rational whose reduced denominator is exactly
the removed number. It must divide the lcm of the survivors. -/
theorem not_unique_prime_pow_dvd_of_sum_eq_one
    {A : Finset ℕ} (pos : ∀ b ∈ A, 0 < b)
    (sum_eq_one : (∑ b ∈ A, (1:ℚ) / b) = 1)
    {p t a₀ : ℕ} (hp : Nat.Prime p) (ht : 1 ≤ t) (ha₀ : a₀ ∈ A) (hdvd : p ^ t ∣ a₀) :
    ∃ b ∈ A, b ≠ a₀ ∧ p ^ t ∣ b := by
  have rest : ∑ b ∈ A.erase a₀, (1:ℚ) / b = 1 - 1 / (a₀:ℚ) := by
    rw [Finset.sum_erase_eq_sub ha₀, sum_eq_one]
  have div : a₀ ∣ (A.erase a₀).lcm id := by
    have den := Finset.Rat.den_sum_dvd_lcm_den (A.erase a₀) (fun b => (1:ℚ) / b)
    rw [rest, Rat.ofNat_sub_den, one_div, Rat.inv_natCast_den_of_pos (pos _ ha₀)] at den
    apply den.trans
    apply Finset.lcm_dvd
    intro b hb
    rw [one_div, Rat.inv_natCast_den_of_pos (pos b (mem_of_mem_erase hb))]
    exact Finset.dvd_lcm (f := id) hb
  obtain ⟨b,hb,dvd⟩ := (prime_pow_dvd_finset_lcm_iff hp ht
    (S := A.erase a₀) (fun b hb => pos b (mem_of_mem_erase hb))).mp (hdvd.trans div)
  exact ⟨b,mem_of_mem_erase hb,(mem_erase.mp hb).1,dvd⟩

theorem not_unique_prime_pow_dvd
    {A : Finset ℕ} (hA : IsExceptionalSet A)
    {p t a₀ : ℕ} (hp : Nat.Prime p) (ht : 1 ≤ t) (ha₀ : a₀ ∈ A) (hdvd : p ^ t ∣ a₀) :
    ∃ b ∈ A, b ≠ a₀ ∧ p ^ t ∣ b :=
  not_unique_prime_pow_dvd_of_sum_eq_one
    (fun b hb => lt_of_lt_of_le (by decide) (hA.two_le b hb)) hA.sum_inv_eq_one hp ht ha₀ hdvd

theorem prime_pow_not_mem_of_two_mul_gt
    {A : Finset ℕ} (hA : IsExceptionalSet A)
    {p t : ℕ} (hp : Nat.Prime p) (ht : 1 ≤ t) (hM : A.max' hA.nonempty < 2 * p ^ t) :
    p ^ t ∉ A := by
  intro mem
  obtain ⟨b,hb,ne,div⟩ := not_unique_prime_pow_dvd hA hp ht mem dvd_rfl
  have less := (A.le_max' _ hb).trans_lt hM
  have lower := hA.two_le _ hb
  obtain ⟨c,rfl⟩ := div
  rw [mul_comm (p ^ t)] at less
  have small := (Nat.mul_lt_mul_right (pow_pos hp.pos t)).mp less
  interval_cases c <;> simp_all

theorem highest_two_pow_not_mem
    {A : Finset ℕ} (hA : IsExceptionalSet A) :
    2 ^ Nat.log 2 (A.max' hA.nonempty) ∉ A := by
  have large := hA.two_le _ (A.max'_mem hA.nonempty)
  apply prime_pow_not_mem_of_two_mul_gt hA Nat.prime_two (Nat.log_pos (by decide) large)
  simpa only [pow_succ', Nat.succ_eq_add_one] using
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (A.max' hA.nonempty)

theorem highest_two_pow_neighbors_mem
    {A : Finset ℕ} (hA : IsExceptionalSet A)
    (hmin : A.min' hA.nonempty < 2 ^ Nat.log 2 (A.max' hA.nonempty))
    (hmax : 2 ^ Nat.log 2 (A.max' hA.nonempty) < A.max' hA.nonempty) :
    2 ^ Nat.log 2 (A.max' hA.nonempty) - 1 ∈ A ∧
    2 ^ Nat.log 2 (A.max' hA.nonempty) + 1 ∈ A := by
  have absent := highest_two_pow_not_mem hA
  refine ⟨?_,(hA.gap_le_two _ hmin.le hmax).resolve_left absent⟩
  apply (hA.gap_le_two _ (by omega) (by omega)).resolve_right
  rwa [Nat.sub_add_cancel (by omega)]

private theorem min_le_card_of_sum_one {A : Finset ℕ} (hA : IsExceptionalSet A) :
    A.min' hA.nonempty ≤ A.card := by
  let a := A.min' hA.nonempty
  have a2 : 2 ≤ a := hA.two_le _ (A.min'_mem _)
  have ap : (0:ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have bound : (1:ℚ) ≤ ∑ _x ∈ A, (1:ℚ)/a := by
    nth_rw 1 [← hA.sum_inv_eq_one]
    exact sum_le_sum fun x hx => one_div_le_one_div_of_le ap
      (by exact_mod_cast (show a ≤ x from A.min'_le _ hx))
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, le_div_iff₀ ap, one_mul] at bound
  change a ≤ A.card
  exact_mod_cast bound

/-- When all successive gaps are two, dividing the displacement from the
minimum by two injects the set into at most one position per pair of integers. -/
private theorem min_span_of_no_unit_step {A : Finset ℕ} (hA : IsExceptionalSet A)
    (parity : ∀ x ∈ A, Even (x - A.min' hA.nonempty)) :
    3 * A.min' hA.nonempty ≤ A.max' hA.nonempty + 2 := by
  let a := A.min' hA.nonempty
  have a2 : 2 ≤ a := hA.two_le _ (A.min'_mem _)
  have size : a ≤ A.card := min_le_card_of_sum_one hA
  by_contra! short
  have count : A.card ≤ (range (a-1)).card := by
    apply card_le_card_of_injOn (fun x => (x-a)/2)
    · intro x hx
      have hi := A.le_max' x hx
      apply mem_range.mpr
      change (x-a)/2 < a-1
      change A.max' hA.nonempty + 2 < 3 * a at short
      omega
    · intro x hx y hy heq
      have lx : a ≤ x := A.min'_le x hx
      have ly : a ≤ y := A.min'_le y hy
      have ex : Even (x-a) := parity x hx
      have ey : Even (y-a) := parity y hy
      rw [Nat.even_iff] at ex ey
      change (x-a)/2 = (y-a)/2 at heq
      omega
  rw [card_range] at count
  omega

/-- A pure step-two progression cannot represent one. The two parities are
obstructed by the largest power of two or three respectively. -/
theorem unitSteps_pos
    {A : Finset ℕ} (hA : IsExceptionalSet A) :
    1 ≤ unitSteps A := by
  let a := A.min' hA.nonempty
  let M := A.max' hA.nonempty
  have low : 2 ≤ a := hA.two_le _ (A.min'_mem _)
  have high : a ≤ M := A.min'_le _ (A.max'_mem _)
  by_contra bad
  have no (m : ℕ) (_ : a ≤ m) (_ : m < M) : ¬ (m ∈ A ∧ m+1 ∈ A) := by
    intro pair
    exact bad (card_pos.mpr (show (unitStepFinset A).Nonempty from ⟨m,mem_filter.mpr pair⟩))
  have classify (x : ℕ) (lo : a ≤ x) (hi : x ≤ M) : x ∈ A ↔ Even (x-a) := by
    rw [mem_iff_parity_of_no_unit_step hA le_rfl le_rfl no lo hi]
    simp [show a ∈ A from A.min'_mem _,a]
  have same (x : ℕ) (hx : x ∈ A) : Even (x-a) :=
    (classify x (A.min'_le _ hx) (A.le_max' _ hx)).mp hx
  have span : 3*a ≤ M+2 := min_span_of_no_unit_step hA same
  by_cases ev : Even a
  · have top := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
    rw [pow_succ'] at top
    have lo : a ≤ 2 ^ Nat.log 2 M := by omega
    have power : Even (2 ^ Nat.log 2 M) :=
      Nat.even_pow.mpr ⟨by decide, (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ M)).ne'⟩
    exact highest_two_pow_not_mem hA ((classify _ lo (Nat.pow_log_le_self _ (by omega))).mpr
      ((Nat.even_sub lo).mpr (iff_of_true power ev)))
  · have a3 : 3 ≤ a := by rw [Nat.even_iff] at ev; omega
    have ht := Nat.log_pos (by decide : 1 < 3) (a3.trans high)
    have top := Nat.lt_pow_succ_log_self (by decide : 1 < 3) M
    rw [pow_succ'] at top
    have lo : a ≤ 3 ^ Nat.log 3 M := by omega
    have power : ¬ Even (3 ^ Nat.log 3 M) := fun h => (by decide : ¬ Even (3:ℕ)) (Nat.even_pow.mp h).1
    have mem := (classify _ lo (Nat.pow_log_le_self _ (by omega))).mpr
      ((Nat.even_sub lo).mpr (iff_of_false power ev))
    obtain ⟨b,hb,ne,div⟩ := not_unique_prime_pow_dvd hA Nat.prime_three ht mem dvd_rfl
    have odd := ((Nat.even_sub (show a ≤ b from A.min'_le _ hb)).mp (same b hb)).not.mpr ev
    have less := (A.le_max' _ hb).trans_lt top
    have lower := hA.two_le _ hb
    obtain ⟨c,rfl⟩ := div
    rw [mul_comm (3 ^ Nat.log 3 M)] at less
    have small := (Nat.mul_lt_mul_right (by positivity : 0 < 3 ^ Nat.log 3 M)).mp less
    interval_cases c
    · simp at lower
    · exact ne (mul_one _)
    · exact odd ⟨_,by rw [mul_two]⟩

/-- The highest power of two is always interior. Indeed, the reciprocal
sum bounds the minimum by the cardinality, and the enclosing interval
then puts the minimum at or below the highest power of two. -/
theorem highest_two_pow_neighbors {A : Finset ℕ} (hA : IsExceptionalSet A) :
    2 ^ Nat.log 2 (A.max' hA.nonempty) - 1 ∈ A ∧
    2 ^ Nat.log 2 (A.max' hA.nonempty) + 1 ∈ A := by
  let a := A.min' hA.nonempty
  let M := A.max' hA.nonempty
  let q := 2 ^ Nat.log 2 M
  have aM : a ≤ M := A.le_max' _ (A.min'_mem _)
  have amin : 2 ≤ a := hA.two_le _ (A.min'_mem _)
  have count : a ≤ (Icc a M).card :=
    (min_le_card_of_sum_one hA).trans (card_le_card fun m hm =>
      mem_Icc.mpr ⟨A.min'_le m hm, A.le_max' m hm⟩)
  rw [Nat.card_Icc] at count
  have upper : M < 2 * q := by
    simpa only [q, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have lower : q ≤ M := Nat.pow_log_le_self _ (by omega)
  have absent : q ∉ A := highest_two_pow_not_mem hA
  have left : a ≠ q := fun eq => absent (eq ▸ show a ∈ A from A.min'_mem _)
  have right : q ≠ M := fun eq => absent (eq.symm ▸ show M ∈ A from A.max'_mem _)
  exact highest_two_pow_neighbors_mem hA (show a < q by omega) (show q < M by omega)

/-! ### Step conservation and the minimum denominator -/

/-- In a sum over consecutive pairs the endpoints occur once and the interior
terms twice. Two occupied sites contribute both weights. A single occupied
site contributes between the right and left weights. -/
private theorem pair_weight_bounds {A : Finset ℕ} (hA : IsExceptionalSet A)
    (f : ℕ → ℚ) (dec : ∀ m, A.min' hA.nonempty ≤ m → f (m+1) ≤ f m) :
    let a := A.min' hA.nonempty
    let M := A.max' hA.nonempty
    let total := 2 * (∑ m ∈ A, f m) - f a - f M
    (∑ m ∈ Ioc a M, f m) + (∑ m ∈ unitStepFinset A, f m) ≤ total ∧
    total ≤ (∑ m ∈ Ioc a M, f m) + f a - f M +
      (∑ m ∈ unitStepFinset A, f (m+1)) := by
  intro a M total
  let g (m : ℕ) := if m ∈ A then f m else 0
  have amin : a ∈ A := A.min'_mem _
  have amax : M ∈ A := A.max'_mem _
  have le : a ≤ M := A.min'_le _ amax
  have left : (Ico a M).filter (· ∈ A) = A.erase M := by
    ext m
    simp only [mem_filter,mem_Ico,mem_erase]
    exact ⟨fun ⟨⟨_,lt⟩,mem⟩ => ⟨lt.ne,mem⟩,
      fun ⟨ne,mem⟩ => ⟨⟨A.min'_le _ mem,lt_of_le_of_ne (A.le_max' _ mem) ne⟩,mem⟩⟩
  have steps : (Ico a M).filter (· ∈ unitStepFinset A) = unitStepFinset A := by
    ext m
    rw [mem_filter]
    refine and_iff_right_of_imp ?_
    intro hm
    obtain ⟨hl,hr⟩ := mem_filter.mp hm
    exact mem_Ico.mpr ⟨A.min'_le _ hl,A.le_max' _ hr⟩
  have shift (F : ℕ → ℚ) :
      (∑ m ∈ Ico a M, F (m+1)) - (∑ m ∈ Ico a M, F m) = F M - F a := by
    rw [← sum_sub_distrib, sum_Ico_sub _ le]
  have single : (∑ m ∈ Ico a M, g m) = (∑ m ∈ A, f m) - f M := by
    dsimp [g]
    rw [← sum_filter, left, sum_erase_eq_sub amax]
  have double : (∑ m ∈ Ico a M, (g m + g (m+1))) = total := by
    have telescoped := shift g
    rw [show g M = f M by simp [g,amax], show g a = f a by simp [g,amin]] at telescoped
    rw [sum_add_distrib]
    dsimp [total]
    linarith only [single,telescoped]
  have right : (∑ m ∈ Ico a M, f (m+1)) = ∑ m ∈ Ioc a M, f m := by
    rw [sum_Ico_add' f a M 1]
    congr 1
    ext m
    simp only [mem_Ico,mem_Ioc]
    omega
  have bounds (m : ℕ) (hm : m ∈ Ico a M) :
      f (m+1) + (if m ∈ unitStepFinset A then f m else 0) ≤ g m + g (m+1) ∧
      g m + g (m+1) ≤ f m + (if m ∈ unitStepFinset A then f (m+1) else 0) := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hm
    have cover := hA.gap_le_two m lo hi
    by_cases hl : m ∈ A
    · by_cases hr : m+1 ∈ A
      · simp [g,unitStepFinset,hl,hr,add_comm]
      · simp [g,unitStepFinset,hl,hr,dec m lo]
    · have hr := cover.resolve_left hl
      simp [g,unitStepFinset,hl,hr,dec m lo]
  have lower := sum_le_sum (s := Ico a M) fun m hm => (bounds m hm).1
  have upper := sum_le_sum (s := Ico a M) fun m hm => (bounds m hm).2
  rw [double,sum_add_distrib,← sum_filter,steps,right] at lower
  rw [double,sum_add_distrib,← sum_filter,steps] at upper
  refine ⟨lower,?_⟩
  rw [← right]
  linarith only [shift f,upper]

theorem min_add_two_mul_card_sub_one
    {A : Finset ℕ} (hA : IsExceptionalSet A) :
    A.min' hA.nonempty + 2 * (A.card - 1) = A.max' hA.nonempty + unitSteps A := by
  obtain ⟨lower,upper⟩ := pair_weight_bounds hA (fun _ => 1) (fun _ _ => le_rfl)
  have le := A.min'_le _ (A.max'_mem hA.nonempty)
  have hc := card_pos.mpr hA.nonempty
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.cast_sub le] at lower upper
  unfold unitSteps
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ A.card from hc)]
  push_cast
  linarith only [lower,upper]

private theorem reciprocal_decreases {A : Finset ℕ} (hA : IsExceptionalSet A)
    (m : ℕ) (lo : A.min' hA.nonempty ≤ m) : (1:ℚ) / (m+1) ≤ (1:ℚ) / m := by
  have pos := (hA.two_le _ (A.min'_mem hA.nonempty)).trans lo
  exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m by omega)) (by linarith)

theorem harmonic_unitStep_lower
    {A : Finset ℕ} (hA : IsExceptionalSet A) :
    (∑ m ∈ Finset.Ioc (A.min' hA.nonempty) (A.max' hA.nonempty), (1 : ℚ) / m) +
      (∑ m ∈ unitStepFinset A, (1 : ℚ) / m) ≤
      2 - (1 : ℚ) / (A.min' hA.nonempty) - (1 : ℚ) / (A.max' hA.nonempty) := by
  have bounds := pair_weight_bounds hA (fun m => 1 / m)
    (fun m lo => by push_cast; exact reciprocal_decreases hA m lo)
  simpa only [hA.sum_inv_eq_one,mul_one] using bounds.1

theorem harmonic_unitStep_upper
    {A : Finset ℕ} (hA : IsExceptionalSet A) :
    (2 : ℚ) ≤ (2 : ℚ) / (A.min' hA.nonempty) +
      (∑ m ∈ Finset.Ioc (A.min' hA.nonempty) (A.max' hA.nonempty), (1 : ℚ) / m) +
      (∑ m ∈ unitStepFinset A, (1 : ℚ) / (m + 1)) := by
  have upper := (pair_weight_bounds hA (fun m => 1 / m)
    (fun m lo => by push_cast; exact reciprocal_decreases hA m lo)).2
  simp only [hA.sum_inv_eq_one,mul_one,Nat.cast_add,Nat.cast_one] at upper
  simp only [div_eq_mul_inv,one_mul] at upper ⊢
  linarith only [upper]

private theorem sum_recip_Ioc_lt_log {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (∑ m ∈ Finset.Ioc a b, (1 : ℝ) / m) < Real.log ((b : ℝ) / a) := by
  let F (m : ℕ) := Real.log ((m : ℝ) - 1)
  have hb := ha.trans hab
  have tel : (∑ m ∈ Ioc a b, (F (m+1) - F m)) = Real.log ((b : ℝ) / a) := by
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_sub F (Nat.add_le_add_right hab.le 1),
      Real.log_div (by positivity) (by positivity)]
    simp [F]
  rw [← tel]
  refine sum_lt_sum_of_nonempty ⟨b, mem_Ioc.mpr ⟨hab, le_rfl⟩⟩ fun m hm => ?_
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 ≤ a from ha).trans_lt (mem_Ioc.mp hm).1
  have hm0 : (0 : ℝ) < m := by linarith
  have hp : (0 : ℝ) < m - 1 := by linarith
  have step := Real.log_lt_sub_one_of_pos (div_pos hp hm0)
    ((div_lt_one hm0).mpr (by linarith)).ne
  rw [Real.log_div hp.ne' hm0.ne', show ((m : ℝ)-1)/m - 1 = -(1/(m : ℝ)) by
    field_simp; ring] at step
  simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  linarith

private theorem log_lt_sum_recip_Icc {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / a) < ∑ m ∈ Icc a b, (1 : ℝ) / m := by
  let F (m : ℕ) := Real.log (m : ℝ)
  have tel : (∑ m ∈ Icc a b, (F (m+1) - F m)) = Real.log (((b : ℝ)+1) / a) := by
    rw [sum_Icc_sub hab F, Real.log_div (by positivity) (by positivity)]
    simp [F]
  rw [← tel]
  refine sum_lt_sum_of_nonempty ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩ fun m hm => ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (ha.trans_le (mem_Icc.mp hm).1)
  have hp : (0 : ℝ) < m + 1 := by positivity
  have step := Real.log_lt_sub_one_of_pos (div_pos hp hm0)
    ((one_lt_div hm0).mpr (by linarith)).ne'
  rw [Real.log_div hp.ne' hm0.ne', show ((m : ℝ)+1)/m - 1 = 1/(m : ℝ) by
    field_simp; ring] at step
  simpa only [F, Nat.cast_add, Nat.cast_one] using step

theorem min_transcendental_sandwich
    {A : Finset ℕ} (hA : IsExceptionalSet A) :
    ((A.max' hA.nonempty : ℝ) + 1 < Real.exp 2 * (A.min' hA.nonempty : ℝ)) ∧
    (Real.exp 1 * ((A.min' hA.nonempty : ℝ) - 1) < (A.max' hA.nonempty : ℝ)) := by
  let a := A.min' hA.nonempty
  let b := A.max' hA.nonempty
  have ha : 2 ≤ a := hA.two_le _ (A.min'_mem _)
  have hab : a ≤ b := A.le_max' _ (A.min'_mem _)
  have ha' : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have ap : (0 : ℝ) < a := by linarith
  have bp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have enclosed : (1 : ℚ) ≤ ∑ m ∈ Icc a b, (1 : ℚ) / m := by
    nth_rw 1 [← hA.sum_inv_eq_one]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      exact mem_Icc.mpr ⟨A.min'_le m hm, A.le_max' m hm⟩
    · intros; positivity
  have covered : (∑ m ∈ Icc a b, (1 : ℚ) / m) ≤ 2 := by
    rw [← add_sum_Ioc_eq_sum_Icc hab]
    have extra : 0 ≤ ∑ m ∈ unitStepFinset A, (1 : ℚ) / m := by positivity
    have hb : (0 : ℚ) ≤ 1 / (b : ℚ) := by positivity
    have low := harmonic_unitStep_lower hA
    change (∑ m ∈ Ioc a b, (1 : ℚ) / m) + _ ≤ 2 - 1 / (a : ℚ) - 1 / (b : ℚ) at low
    linarith only [low, extra, hb]
  have upper := (Rat.cast_le (K := ℝ)).mpr covered
  have lower := (Rat.cast_le (K := ℝ)).mpr enclosed
  push_cast at upper lower
  constructor
  · have logbound := (log_lt_sum_recip_Icc (by omega : 0 < a) hab).trans_le upper
    exact (div_lt_iff₀ ap).mp ((Real.log_lt_iff_lt_exp (by positivity)).mp logbound)
  · have logbound := sum_recip_Ioc_lt_log (a := a-1) (b := b) (by omega) (by omega)
    have eq : Ioc (a-1) b = Icc a b := by
      ext m
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [eq, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at logbound
    have pos : 0 < (a : ℝ) - 1 := by linarith
    exact (lt_div_iff₀ pos).mp ((Real.lt_log_iff_exp_lt (div_pos bp pos)).mp
      (lower.trans_lt logbound))

theorem eight_mul_min_gt_max
    {A : Finset ℕ} (hA : IsExceptionalSet A) (hM : 1000 ≤ A.max' hA.nonempty) :
    A.max' hA.nonempty < 8 * A.min' hA.nonempty := by
  have expBound : Real.exp 2 < 8 := by
    -- Apply the exponential tangent at -1/16 and raise to the 32nd power.
    have tangent : (15 : ℝ) / 16 ≤ Real.exp (-(1 / 16)) := by
      linarith only [Real.add_one_le_exp (-(1 / 16))]
    have small : (1 : ℝ) / 8 < Real.exp (-2) := by
      calc
        _ < ((15 : ℝ) / 16)^32 := by norm_num
        _ ≤ Real.exp (-(1 / 16))^32 := pow_le_pow_left₀ (by norm_num) tangent _
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, ← one_div] at small
    exact (one_div_lt_one_div (by norm_num) (Real.exp_pos _)).mp small
  have bound := (min_transcendental_sandwich hA).1
  have small := mul_le_mul_of_nonneg_right expBound.le
    (Nat.cast_nonneg (α := ℝ) (A.min' hA.nonempty))
  have large : (1000 : ℝ) ≤ A.max' hA.nonempty := by exact_mod_cast hM
  exact_mod_cast (show (A.max' hA.nonempty : ℝ) < 8 * (A.min' hA.nonempty : ℝ) by
    linarith only [bound, small, large])

/-! ### The contribution from high unit gaps -/

open Real

/-- Count a unit gap by its left endpoint, including the cutoff itself. -/
def highUnitStepFinset (A : Finset ℕ) (hne : A.Nonempty) : Finset ℕ :=
  stepsAbove A (2 * (A.max' hne / 5 + 1))

def highUnitSteps (A : Finset ℕ) (hne : A.Nonempty) : ℕ :=
  (highUnitStepFinset A hne).card

theorem highUnitSteps_ge_of_almost_all_short_primes
    {A : Finset ℕ} (hA : IsExceptionalSet A) {δ : ℕ}
    (hM : 1000 ≤ A.max' hA.nonempty) (hδ : 20 * δ ≤ A.max' hA.nonempty)
    (hJia : AlmostAllShortIntervalPrimes (A.max' hA.nonempty) δ) :
    A.max' hA.nonempty / (5 * δ) ≤ highUnitSteps A hA.nonempty :=
  high_steps_ge_of_almost_all_short_primes hA hM hδ hJia

/-- The separation of the two endpoints gives a uniform saving per high gap. -/
private theorem high_gap_saving {a m M : ℕ} (ha : 2 ≤ a) (hM : 1000 ≤ M)
    (small : 8 * (a - 1) < 3 * M) (high : 2 * (M / 5 + 1) ≤ m) :
    (1 : ℚ) / (7 * M) ≤ 1 / a - 1 / (m + 1) := by
  have ap : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have mp : (1 : ℚ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have bound : 8 * (a : ℚ) ≤ 3 * M + 7 := by exact_mod_cast (show 8*a ≤ 3*M+7 by omega)
  have gap : 2 * (M : ℚ) + 7 ≤ 5 * (m + 1 : ℚ) := by
    exact_mod_cast (show 2*M+7 ≤ 5*(m+1) by omega)
  have h₁ := mul_le_mul_of_nonneg_left gap (show (0 : ℚ) ≤ 7*M-a by linarith)
  have h₂ := mul_le_mul_of_nonneg_right bound (show (0 : ℚ) ≤ 37*M+7 by positivity)
  have pos : (0 : ℚ) < M := by linarith
  field_simp
  nlinarith only [h₁, h₂, mp, sq_nonneg (M : ℚ)]

private theorem sum_gap_savings {A : Finset ℕ} (hA : IsExceptionalSet A)
    (hM : 1000 ≤ A.max' hA.nonempty) :
    let a := A.min' hA.nonempty
    let M := A.max' hA.nonempty
    (highUnitSteps A hA.nonempty : ℚ) / (7 * M) ≤
      (unitSteps A : ℚ) / a - ∑ m ∈ unitStepFinset A, (1 : ℚ) / (m + 1) := by
  intro a M
  let savings (m : ℕ) := (1 : ℚ) / a - 1 / (m + 1)
  have ha : 2 ≤ a := hA.two_le _ (A.min'_mem _)
  have small := eight_mul_min_sub_one_lt_three_mul_max hA (by omega)
  calc
    _ = ∑ _m ∈ highUnitStepFinset A hA.nonempty, (1 : ℚ) / (7 * M) := by
      simp [highUnitSteps, div_eq_mul_inv]
    _ ≤ ∑ m ∈ highUnitStepFinset A hA.nonempty, savings m :=
      sum_le_sum fun _ hm => high_gap_saving ha hM small (mem_filter.mp hm).2
    _ ≤ ∑ m ∈ unitStepFinset A, savings m := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro m hm _
      have lo : a ≤ m := A.min'_le m (mem_filter.mp hm).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le
        (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast (show a ≤ m+1 by omega)))
    _ = _ := by simp [savings, sum_sub_distrib, unitSteps, div_eq_mul_inv]

/-- The missing initial harmonic segment pays for all unit gaps. Each
high gap saves at least 1/(7M), while both endpoint terms cost less than 16/M. -/
private theorem high_gap_log_bound {A : Finset ℕ} (hA : IsExceptionalSet A)
    (hM : 1000 ≤ A.max' hA.nonempty) {b : ℕ} (hb : 0 < b)
    (span : b + 2 * A.card = A.max' hA.nonempty + 2)
    (many : 112 ≤ highUnitSteps A hA.nonempty) :
    let M := A.max' hA.nonempty
    2 + ((highUnitSteps A hA.nonempty : ℝ) - 112) / (7 * M) <
      log ((M : ℝ) / b) := by
  intro M
  let a := A.min' hA.nonempty
  let H := highUnitSteps A hA.nonempty
  have ha : 2 ≤ a := hA.two_le _ (A.min'_mem _)
  have aM : a ≤ M := A.le_max' _ (A.min'_mem _)
  have counts : H ≤ unitSteps A := card_le_card (filter_subset _ _)
  have shift : a = b + unitSteps A := by
    have eq := min_add_two_mul_card_sub_one hA
    have := card_pos.mpr hA.nonempty
    dsimp [a]
    omega
  have ba : b ≤ a := by omega
  have bM : b < M := by omega
  have paid : (unitSteps A : ℚ) / a ≤ ∑ m ∈ Ioc b a, (1 : ℚ) / m := by
    calc
      _ = ∑ _m ∈ Ioc b a, (1 : ℚ) / a := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, show a-b = unitSteps A by omega]
        simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply sum_le_sum
        intro m hm
        obtain ⟨lo,hi⟩ := mem_Ioc.mp hm
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m by omega))
          (by exact_mod_cast hi)
  have endpoints : (2 : ℚ) / a < 112 / (7 * M) := by
    have hp : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
    have mp : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
    have hlt : (M : ℚ) < 8 * a := by exact_mod_cast eight_mul_min_gt_max hA hM
    apply (div_lt_div_iff₀ hp (by positivity)).mpr
    linarith
  have bound : (2 : ℚ) + ((H : ℚ) - 112) / (7 * M) <
      ∑ m ∈ Ioc b M, (1 : ℚ) / m := by
    rw [sub_div, ← sum_Ioc_consecutive _ ba aM]
    linarith only [harmonic_unitStep_upper hA, sum_gap_savings hA hM, paid, endpoints]
  have realBound := Rat.cast_lt (K := ℝ) |>.mpr bound
  push_cast at realBound
  exact realBound.trans (sum_recip_Ioc_lt_log hb bM)

private theorem ratio_from_scaled_span {M k E η : ℝ} (kp : 0 < k)
    (one : 1 < E) (lo : 0 ≤ η) (hi : η < 1)
    (scaled : (M - 2*k) * (E * (1 + η)) < M) :
    M / k < 2 * E / (E - 1) - η / (E - 1) := by
  have ep : 0 < E := by linarith
  have dp : 0 < E - 1 := by linarith
  have pos : 0 < E - 1 + E * η := by positivity
  rw [← sub_div]
  calc
    _ < 2 * E * (1 + η) / (E - 1 + E * η) := by
      apply (div_lt_div_iff₀ kp pos).mpr
      linarith only [scaled]
    _ ≤ _ := by
      apply (div_le_div_iff₀ pos dp).mpr
      have margin := mul_nonneg lo (show 0 ≤ E * (1 - η) + 1 by
        have := sub_pos.mpr hi
        positivity)
      linarith only [margin]

theorem ratio_lt_harmonic_limit_sub_of_highUnitSteps
    {A : Finset ℕ} (hA : IsExceptionalSet A)
    (hM : 1000 ≤ A.max' hA.nonempty)
    (hU : 112 ≤ highUnitSteps A hA.nonempty) :
    let η : ℝ := ((highUnitSteps A hA.nonempty : ℝ) - 112) / (7 * (A.max' hA.nonempty : ℝ))
    ((A.max' hA.nonempty : ℝ) / (A.card : ℝ)) <
      (2 * Real.exp 2) / (Real.exp 2 - 1) - η / (Real.exp 2 - 1) := by
  intro η
  let M := A.max' hA.nonempty
  have mp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have bound : highUnitSteps A hA.nonempty ≤ M := by
    rw [← card_range M]
    apply card_le_card
    intro m hm
    have next := (mem_filter.mp (mem_filter.mp hm).1).2
    exact mem_range.mpr (A.le_max' (m+1) next)
  have lo : 0 ≤ η := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hU)) (by positivity)
  have hi : η < 1 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 7 * M)).mpr
    linarith [show (highUnitSteps A hA.nonempty : ℝ) ≤ M by exact_mod_cast bound]
  apply ratio_from_scaled_span (by exact_mod_cast card_pos.mpr hA.nonempty)
    (Real.one_lt_exp_iff.mpr (by norm_num)) lo hi
  have scale : 0 < exp 2 * (1 + η) := by positivity
  by_cases dense : M + 2 ≤ 2 * A.card
  · have le : (M : ℝ) ≤ 2 * A.card := by exact_mod_cast (show M ≤ 2*A.card by omega)
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) scale.le).trans_lt mp
  let b := M + 2 - 2 * A.card
  have bp : 0 < b := by dsimp [b]; omega
  have eq : b + 2 * A.card = M + 2 := by dsimp [b]; omega
  have gain : 2 + η < log ((M : ℝ) / b) := high_gap_log_bound hA hM bp eq hU
  have bp' : (0 : ℝ) < b := by exact_mod_cast bp
  have ex := (Real.lt_log_iff_exp_lt (div_pos mp bp')).mp gain
  rw [Real.exp_add] at ex
  have eη : 1 + η ≤ exp η := by simpa [add_comm] using Real.add_one_le_exp η
  have scaled := (mul_le_mul_of_nonneg_left eη (Real.exp_pos 2).le).trans_lt ex
  have beq : (b : ℝ) + 2 * A.card = M + 2 := by exact_mod_cast eq
  calc
    _ < (b : ℝ) * (exp 2 * (1 + η)) :=
      mul_lt_mul_of_pos_right (by linarith only [beq]) scale
    _ < _ := (lt_div_iff₀' bp').mp scaled

theorem ratio_lt_harmonic_limit_sub_of_almost_all_short_primes
    {A : Finset ℕ} (hA : IsExceptionalSet A) {δ : ℕ}
    (hδM : 1200 * δ ≤ A.max' hA.nonempty)
    (hJia : AlmostAllShortIntervalPrimes (A.max' hA.nonempty) δ) :
    ((A.max' hA.nonempty : ℝ) / (A.card : ℝ)) <
      (2 * Real.exp 2) / (Real.exp 2 - 1) - 1 / (70 * (Real.exp 2 - 1) * (δ : ℝ)) := by
  let M := A.max' hA.nonempty
  let H := highUnitSteps A hA.nonempty
  let Q := M / (5 * δ)
  have dp := hJia.1
  have large : 1000 ≤ M := by omega
  have count : Q ≤ H := highUnitSteps_ge_of_almost_all_short_primes hA large (by omega) hJia
  have pos : 0 < 5 * δ := by omega
  have enough : 240 ≤ Q := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have next : M < 5 * δ * (Q + 1) := Nat.lt_mul_div_succ _ pos
  have size : M + 1120 * δ < 10 * δ * H := by
    have twice := Nat.mul_le_mul_left (5 * δ) (show Q + 1 + 224 ≤ 2 * H by omega)
    nlinarith only [next, twice]
  refine (ratio_lt_harmonic_limit_sub_of_highUnitSteps hA large (by omega)).trans ?_
  apply sub_lt_sub_left
  have mp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have dp' : (0 : ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  have e : 0 < exp 2 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have sz : (M : ℝ) + 1120 * δ < 10 * (δ : ℝ) * H := by exact_mod_cast size
  change 1 / (70 * (exp 2 - 1) * (δ : ℝ)) < ((H : ℝ) - 112) / (7 * M) / (exp 2 - 1)
  field_simp
  linarith only [sz]

end Erdos287.Scheme3
