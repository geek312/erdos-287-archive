import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The finite inclusion in Theorem 1.3

Use the integer parts of the cutoffs X and Y. Raising the prime-power test
to the twelfth power replaces the exponent g+1/2 by 12g+6. The proof
works for every M with Y² ≤ M, independently of the analytic construction
of the forbidden set or the number of weighted solutions.
-/

namespace Paper287.Rounded
open Finset
open scoped Classical

/-- The odd denominator lattice of Theorem 1.1. -/
def oddLcm (Y : ℕ) : ℕ := ((Icc 1 Y).filter Odd).lcm id

/-- Exact branch of (1/n versus floor(Q/n)/Q), including the exceptional powers test. -/
def ExactSite (M X n : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ n → p ≤ X) ∧
  ∀ p g : ℕ, p.Prime → 2 ≤ g → p ^ g ∣ n → p ^ (12 * g + 6) ≤ M ^ 11

/-- The rounded weights with an arbitrary positive grid denominator Q. -/
noncomputable def weight (M X Q n : ℕ) : ℚ :=
  if ExactSite M X n then 1 / (n : ℚ) else ((Q / n : ℕ) : ℚ) / Q

/-- No prime larger than Y divides the grid denominator. -/
theorem oddLcm_valid (Y : ℕ) :
    0 < oddLcm Y ∧ ∀ q : ℕ, q.Prime → Y < q → ¬ q ∣ oddLcm Y := by
  constructor
  · apply Nat.pos_of_ne_zero
    refine lcm_ne_zero_iff.mpr fun n hn => ?_
    exact Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hn).1).1
  intro q hq hY
  suffices ∀ S : Finset ℕ, S ⊆ Icc 1 Y → ¬ q ∣ S.lcm id from
    this _ (filter_subset _ _)
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hq.not_dvd_one
  | @insert n T _ ih =>
    intro hT
    rw [lcm_insert]
    apply hq.not_dvd_lcm
    · obtain ⟨lo,hi⟩ := mem_Icc.mp (hT (mem_insert_self n T))
      exact fun hd => (not_le.mpr (hi.trans_lt hY)) (Nat.le_of_dvd lo hd)
    · exact ih (fun _ hn => hT (mem_insert_of_mem hn))

/-- Exact single-site error including the strict upper bound at a nonintegral site. -/
theorem weight_error {M X Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n) :
    0 ≤ 1 / (n : ℚ) - weight M X Q n ∧
    1 / (n : ℚ) - weight M X Q n < 1 / (Q : ℚ) := by
  unfold weight
  split
  · rw [sub_self]
    exact ⟨le_rfl, by positivity⟩
  have hn' : 0 < (n : ℚ) := by positivity
  have hQ' : 0 < (Q : ℚ) := by positivity
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_div_iff₀ hQ' hn', one_mul]
    exact_mod_cast Nat.div_mul_le_self Q n
  · rw [sub_lt_iff_lt_add, ← add_div, div_lt_div_iff₀ hn' hQ', one_mul]
    have ub : Q < (1 + Q / n) * n := by
      rw [add_mul, one_mul, Nat.mul_comm (Q / n)]
      have rem := Nat.mod_lt Q hn
      have div := Nat.mod_add_div Q n
      omega
    exact_mod_cast ub

/-- Summing the errors loses at most one grid step per occupied site. -/
theorem total_error {M X Q : ℕ} {A : Finset ℕ} (hQ : 0 < Q)
    (inside : A ⊆ Icc 1 M) (one : ∑ n ∈ A, weight M X Q n = 1) :
    0 ≤ (∑ n ∈ A, 1 / (n : ℚ)) - 1 ∧
      (∑ n ∈ A, 1 / (n : ℚ)) - 1 < (A.card : ℚ) / Q := by
  have hA : A.Nonempty := by
    by_contra! he
    simp [he] at one
  have point := fun n (hn : n ∈ A) =>
    weight_error (M := M) (X := X) hQ (mem_Icc.mp (inside hn)).1
  have error : (∑ n ∈ A, 1 / (n : ℚ)) - 1 =
      ∑ n ∈ A, (1 / (n : ℚ) - weight M X Q n) := by
    rw [sum_sub_distrib, one]
  rw [error]
  refine ⟨sum_nonneg fun n hn => (point n hn).1, ?_⟩
  calc
    _ < ∑ _n ∈ A, 1 / (Q : ℚ) := sum_lt_sum_of_nonempty hA fun n hn => (point n hn).2
    _ = (A.card : ℚ) / Q := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- Every multiple of a tested prime belongs to the exact branch. -/
theorem exact_multiple {M X q m : ℕ} (hq : q.Prime)
    (large : M < q ^ 2) (tested : q ≤ X) (pos : 0 < q*m) (bound : q*m ≤ M) :
    ExactSite M X (q*m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at pos)
  have small : m < q := by
    by_contra! h
    exact not_le.mpr large (by simpa only [sq] using (Nat.mul_le_mul_left q h).trans bound)
  constructor
  · intro p hp hdiv
    by_cases eq : p = q
    · exact eq ▸ tested
    have hpm := ((Nat.coprime_primes hp hq).mpr eq).dvd_of_dvd_mul_left hdiv
    exact (Nat.le_of_dvd hm hpm).trans (small.le.trans tested)
  intro p g hp hg hdiv
  have hne : p ≠ q := by
    rintro rfl
    exact not_le.mpr large ((Nat.pow_le_pow_right hp.pos hg).trans
      ((Nat.le_of_dvd pos hdiv).trans bound))
  have hpow := (((Nat.coprime_primes hp hq).mpr hne).pow_left g).dvd_of_dvd_mul_left hdiv
  have hsquare : m ^ 2 ≤ M := by
    rw [sq]
    exact (Nat.mul_le_mul_right m small.le).trans bound
  calc
    _ ≤ p ^ (g * 22) := Nat.pow_le_pow_right hp.pos (by omega)
    _ = (p ^ g) ^ 22 := pow_mul p g 22
    _ ≤ m ^ 22 := Nat.pow_le_pow_left (Nat.le_of_dvd hm hpow) 22
    _ = (m ^ 2) ^ 11 := pow_mul m 2 11
    _ ≤ M ^ 11 := Nat.pow_le_pow_left hsquare 11

/-- A common numerator and denominator for a rational quantity and its reduction.
The nonzero condition is stated in the residue field, where it is needed. -/
private def Reduces (q : ℕ) [Fact q.Prime] (x : ℚ) (r : ZMod q) : Prop :=
  ∃ a b : ℕ, (b : ZMod q) ≠ 0 ∧ x = (a : ℚ) / b ∧ r = (a : ZMod q) / b

private theorem Reduces.add {q : ℕ} [Fact q.Prime] {x y : ℚ} {r s : ZMod q}
    (hx : Reduces q x r) (hy : Reduces q y s) : Reduces q (x+y) (r+s) := by
  obtain ⟨a,b,hb,rfl,rfl⟩ := hx
  obtain ⟨c,d,hd,rfl,rfl⟩ := hy
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hb)
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hd)
  refine ⟨a*d+b*c, b*d, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact mul_ne_zero hb hd
  · rw [div_add_div _ _ hb' hd']
    push_cast
    rfl
  · rw [div_add_div _ _ hb hd]
    push_cast
    rfl

private theorem Reduces.sum {q : ℕ} [Fact q.Prime] {A : Finset ℕ}
    {f : ℕ → ℚ} {g : ℕ → ZMod q} (h : ∀ i ∈ A, Reduces q (f i) (g i)) :
    Reduces q (∑ i ∈ A, f i) (∑ i ∈ A, g i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,1,by simp, by simp, by simp⟩
  | @insert n T hn ih =>
    rw [sum_insert hn, sum_insert hn]
    exact (h n (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem Reduces.zero {q : ℕ} [Fact q.Prime] {r : ZMod q}
    (h : Reduces q (q : ℚ) r) : r = 0 := by
  obtain ⟨a,b,hb,e,rfl⟩ := h
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hb)
  have ha : a = q*b := by exact_mod_cast (eq_div_iff hb').mp e |>.symm
  rw [ha, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_div]

/-- Reduction of q times an individual weight, distinguishing the two denominators
that can occur at a site outside the q-layer. -/
private theorem site_residue {M X Q q n : ℕ} [Fact q.Prime] (hq : q.Prime)
    (large : M < q ^ 2) (tested : q ≤ X) (grid : ¬ q ∣ Q)
    (hn : n ∈ Icc 1 M) :
    Reduces q ((q : ℚ) * weight M X Q n)
      (if q ∣ n then ((n / q : ℕ) : ZMod q)⁻¹ else 0) := by
  obtain ⟨pos,bound⟩ := mem_Icc.mp hn
  by_cases hqn : q ∣ n
  · rw [if_pos hqn]
    obtain ⟨m,rfl⟩ := hqn
    rw [Nat.mul_div_cancel_left m hq.pos, weight,
      if_pos (exact_multiple hq large tested pos bound)]
    have hm : (m : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have h2 : q ^ 2 ∣ q*m := by rw [sq]; exact Nat.mul_dvd_mul_left q hd
      exact not_le.mpr large ((Nat.le_of_dvd pos h2).trans bound)
    refine ⟨1,m,hm,?_,by simp⟩
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    rw [Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hq', Nat.cast_one]
  rw [if_neg hqn, weight]
  split
  · refine ⟨q,n,mt (ZMod.natCast_eq_zero_iff n q).mp hqn,?_,?_⟩
    · rw [← mul_div_assoc, mul_one]
    · rw [ZMod.natCast_self, zero_div]
  · refine ⟨q*(Q/n),Q,mt (ZMod.natCast_eq_zero_iff Q q).mp grid,?_,?_⟩
    · rw [← mul_div_assoc, Nat.cast_mul]
    · rw [Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_div]

/-- The exact cofactor index set, without a floor convention. -/
def cofactors (A : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (A.filter (q ∣ ·)).image (· / q)

theorem mem_cofactors {A : Finset ℕ} {q m : ℕ} (hq : 0 < q) :
    m ∈ cofactors A q ↔ q*m ∈ A := by
  unfold cofactors
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_filter.mp hn
    rwa [Nat.mul_div_cancel' b]
  · intro h
    exact mem_image.mpr ⟨q*m, mem_filter.mpr ⟨h,dvd_mul_right q m⟩,
      Nat.mul_div_cancel_left m hq⟩

/-- True local congruence for any grid denominator prime to q. -/
theorem true_congruence {M X Q q : ℕ} {A : Finset ℕ} (hq : q.Prime)
    (large : M < q ^ 2) (tested : q ≤ X) (grid : ¬ q ∣ Q)
    (inside : A ⊆ Icc 1 M) (one : ∑ n ∈ A, weight M X Q n = 1) :
    ∑ m ∈ cofactors A q, (m : ZMod q)⁻¹ = 0 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have inj : Set.InjOn (· / q) ↑(A.filter (q ∣ ·)) := by
    intro a ha b hb he
    have e := congrArg (q * ·) (show a / q = b / q from he)
    rwa [Nat.mul_div_cancel' (mem_filter.mp ha).2,
      Nat.mul_div_cancel' (mem_filter.mp hb).2] at e
  have h := Reduces.sum (A := A) (f := fun n => (q : ℚ) * weight M X Q n)
    (g := fun n => if q ∣ n then ((n / q : ℕ) : ZMod q)⁻¹ else 0)
    (fun _ hn => site_residue hq large tested grid (inside hn))
  rw [← mul_sum, one, mul_one] at h
  rw [cofactors, sum_image inj, sum_filter]
  exact h.zero

/-- Upper and lower endpoint conditions together with the pair-cover form
of the gap bound. Ambient containment is enforced by the powersets below. -/
def Covers (L M : ℕ) (A : Finset ℕ) : Prop :=
  L+1 ∈ A ∧ M ∈ A ∧ ∀ n : ℕ, L < n → n < M → n ∈ A ∨ n+1 ∈ A

/-- Arithmetic conclusions of the unweighted model. -/
def NearUnit (M X Y : ℕ) (A : Finset ℕ) : Prop :=
  (0 ≤ (∑ n ∈ A, 1 / (n : ℚ)) - 1 ∧
    (∑ n ∈ A, 1 / (n : ℚ)) - 1 < (M : ℚ) / oddLcm Y) ∧
  ∀ q : ℕ, q.Prime → M < q ^ 2 → q ≤ X → ∑ m ∈ cofactors A q, (m : ZMod q)⁻¹ = 0

/-- Family counted by N_M, with no restriction on the forbidden set B. -/
noncomputable def weighted (L M X Y : ℕ) (B : Finset ℕ) : Finset (Finset ℕ) :=
  ((Ioc L M \ B).powerset).filter fun A =>
    Covers L M A ∧ ∑ n ∈ A, weight M X (oddLcm Y) n = 1

/-- Family counted by Theorem 1.2. -/
noncomputable def unweighted (L M X Y : ℕ) : Finset (Finset ℕ) :=
  (Ioc L M).powerset.filter fun A => Covers L M A ∧ NearUnit M X Y A

/-- Theorem 1.3, the arithmetic transfer. The only size hypothesis on Y is
Y² ≤ M. Neither an entropy bound nor a short-interval theorem is used. -/
theorem weighted_imp_nearUnit {L M X Y : ℕ} {A : Finset ℕ}
    (small : Y ^ 2 ≤ M) (inside : A ⊆ Ioc L M)
    (one : ∑ n ∈ A, weight M X (oddLcm Y) n = 1) :
    NearUnit M X Y A := by
  have sub : A ⊆ Icc 1 M := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (inside hn)
    exact mem_Icc.mpr ⟨by omega,hi⟩
  obtain ⟨hQ,grid⟩ := oddLcm_valid Y
  obtain ⟨lo,hi⟩ := total_error hQ sub one
  have hc : A.card ≤ M := (card_le_card sub).trans (by simp)
  refine ⟨⟨lo,hi.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hc)
    (Nat.cast_nonneg _))⟩, ?_⟩
  intro q hq large tested
  have hy : Y < q := by
    by_contra! h
    exact not_le.mpr large ((Nat.pow_le_pow_left h 2).trans small)
  exact true_congruence hq large tested (grid q hq hy) sub one

/-- The inclusion of the full families in Theorem 1.3. -/
theorem family_inclusion {L M X Y : ℕ} {B : Finset ℕ} (small : Y ^ 2 ≤ M) :
    weighted L M X Y B ⊆ unweighted L M X Y := by
  intro A hA
  obtain ⟨inside,covers,one⟩ := mem_filter.mp hA
  have sub : A ⊆ Ioc L M := (mem_powerset.mp inside).trans sdiff_subset
  exact mem_filter.mpr ⟨mem_powerset.mpr sub,covers,weighted_imp_nearUnit small sub one⟩

theorem family_card_le {L M X Y : ℕ} {B : Finset ℕ} (small : Y ^ 2 ≤ M) :
    (weighted L M X Y B).card ≤ (unweighted L M X Y).card :=
  card_le_card (family_inclusion small)

noncomputable def mass (D : Finset ℕ) : ℝ := ((∑ n ∈ D, 1 / (n : ℚ)) : ℚ)

/-- Unrestricted endpoint-preserving deletion sets. -/
noncomputable def independent (L M : ℕ) : Finset (Finset ℕ) :=
  (Ioc L M).powerset.filter fun D =>
    L+1 ∉ D ∧ M ∉ D ∧ ∀ n ∈ D, n+1 ∉ D

noncomputable def partition (L M : ℕ) (b : ℝ) : ℝ :=
  ∑ D ∈ independent L M, Real.exp (-b * M * mass D)

private theorem complement_valid {L M : ℕ} {A : Finset ℕ} (covers : Covers L M A) :
    Ioc L M \ A ∈ independent L M := by
  obtain ⟨left,right,pair⟩ := covers
  refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, by simp [left],
    by simp [right], ?_⟩
  intro n hn hs
  obtain ⟨hn,ha⟩ := mem_sdiff.mp hn
  obtain ⟨hs,hb⟩ := mem_sdiff.mp hs
  exact hb ((pair n (mem_Ioc.mp hn).1 (mem_Ioc.mp hs).2).resolve_left ha)

private theorem mass_complement {L M : ℕ} {A : Finset ℕ} (sub : A ⊆ Ioc L M) :
    mass (Ioc L M \ A) = mass (Ioc L M) - mass A := by
  unfold mass
  rw [sum_sdiff_eq_sub sub, Rat.cast_sub]

/-- A finite version of the upper bound in Step 4. The error uses the actual
harmonic sum of the ambient interval, and is uniform in the sign of b. -/
theorem partition_bound (L M X Y : ℕ) (b : ℝ) :
    ((unweighted L M X Y).card : ℝ) * Real.exp
      (-b * M * (mass (Ioc L M) - 1) - |b| * M * (M / (oddLcm Y : ℝ))) ≤
      partition L M b := by
  let F := unweighted L M X Y
  let I := Ioc L M
  let d := fun A : Finset ℕ => I \ A
  let f := fun D => Real.exp (-b * M * mass D)
  have sub {A : Finset ℕ} (h : A ∈ F) : A ⊆ I := mem_powerset.mp (mem_filter.mp h).1
  have inj : Set.InjOn d ↑F := by
    intro A hA B hB h
    have e := congrArg (fun T => I \ T) h
    simpa only [d, Finset.sdiff_sdiff_eq_self (sub hA), Finset.sdiff_sdiff_eq_self (sub hB)] using e
  have all : F.image d ⊆ independent L M := by
    intro D hD
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
    exact complement_valid (mem_filter.mp hA).2.1
  let e := -b * M * (mass I - 1) - |b| * M * (M / (oddLcm Y : ℝ))
  change (F.card : ℝ) * Real.exp e ≤ ∑ D ∈ independent L M, f D
  calc
    _ = ∑ _A ∈ F, Real.exp e := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ A ∈ F, f (d A) := by
      apply sum_le_sum
      intro A hA
      obtain ⟨hl,hu⟩ := (mem_filter.mp hA).2.2.1
      have hm : 0 ≤ mass A - 1 := by unfold mass; exact_mod_cast hl
      have hM : mass A - 1 < (M : ℝ) / oddLcm Y := by
        have h := (Rat.cast_lt (K := ℝ)).mpr hu
        simpa only [mass, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using h
      apply Real.exp_le_exp.mpr
      have lower := mul_le_mul_of_nonneg_right (neg_abs_le b) hm
      have hupper := mul_le_mul_of_nonneg_left hM.le (abs_nonneg b)
      have h := mul_le_mul_of_nonneg_left (le_trans (neg_le_neg hupper)
        (by simpa only [neg_mul] using lower)) (Nat.cast_nonneg (α := ℝ) M)
      unfold d
      rw [mass_complement (sub hA)]
      unfold e I
      linarith only [h]
    _ = ∑ D ∈ F.image d, f D := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg all fun D _ _ => (Real.exp_pos _).le

theorem log_card_bound {L M X Y : ℕ} (b : ℝ) (hM : 0 < M)
    (hA : (unweighted L M X Y).Nonempty) :
    Real.log (unweighted L M X Y).card / M ≤
      Real.log (partition L M b) / M + b * (mass (Ioc L M) - 1) +
      |b| * (M / (oddLcm Y : ℝ)) := by
  have hM' : 0 < (M : ℝ) := by positivity
  have ha : 0 < ((unweighted L M X Y).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hA)
  have h := Real.log_le_log (mul_pos ha (Real.exp_pos _)) (partition_bound L M X Y b)
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  rw [div_le_iff₀ hM', add_mul, add_mul, div_mul_cancel₀ _ hM'.ne']
  linarith only [h]

open Filter Topology

/-- Lower endpoint for the model in the paper. -/
noncomputable def lower (ρ : ℝ) (M : ℕ) := ⌊(M : ℝ) / ρ⌋₊

/-- The harmonic mass has the required limit at the actual floored endpoint. -/
theorem mass_tendsto {ρ : ℝ} (hr : 1 < ρ) :
    Tendsto (fun M : ℕ => mass (Ioc (lower ρ M) M)) atTop (𝓝 (Real.log ρ)) := by
  have hr0 : 0 < ρ := by linarith
  have ht : Tendsto (lower ρ) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hr0)
  have hratio : Tendsto (fun M : ℕ => (lower ρ M : ℝ) / M) atTop (𝓝 ρ⁻¹) := by
    simpa only [lower, Function.comp_def, div_eq_inv_mul] using
      (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr hr0.le)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (Real.tendsto_harmonic_sub_log.sub
    (Real.tendsto_harmonic_sub_log.comp ht)).sub (hratio.log (by positivity))
  rw [sub_self, Real.log_inv, zero_sub, neg_neg] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0)] with M hM hL
  have le : lower ρ M ≤ M := by
    have h : (lower ρ M : ℝ) ≤ M :=
      (Nat.floor_le (div_nonneg (Nat.cast_nonneg M) hr0.le)).trans
        (div_le_self (Nat.cast_nonneg M) hr.le)
    exact_mod_cast h
  have I : (Ioc (lower ρ M) M : Finset ℕ) = Icc 1 M \ Icc 1 (lower ρ M) := by
    ext n
    simp only [mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
    omega
  have sub : Icc 1 (lower ρ M) ⊆ Icc 1 M := Icc_subset_Icc le_rfl le
  simp only [Function.comp_apply, Real.log_div (by positivity : (lower ρ M : ℝ) ≠ 0)
    (by positivity : (M : ℝ) ≠ 0), I, mass, one_div, sum_sdiff_eq_sub sub,
    Rat.cast_sub, harmonic_eq_sum_Icc]
  ring

/-- Theorem 1.3's rate and the unrestricted pressure bound imply Theorem 1.2's
rate. The two analytic inputs are stated explicitly, as are positivity and the
size assumptions on the grid. No differentiation under the limit is required. -/
theorem rate_transfer {ρ b P : ℝ} (hr : 1 < ρ)
    (X Y : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (small : ∀ᶠ M in atTop, Y M ^ 2 ≤ M)
    (grid : Tendsto (fun M : ℕ => (M : ℝ) / oddLcm (Y M)) atTop (𝓝 0))
    (exists_w : ∀ᶠ M in atTop, (weighted (lower ρ M) M (X M) (Y M) (B M)).Nonempty)
    (weighted_rate : Tendsto (fun M =>
      Real.log (weighted (lower ρ M) M (X M) (Y M) (B M)).card / M)
      atTop (𝓝 (P + b * (Real.log ρ - 1))))
    (pressure : Tendsto (fun M => Real.log (partition (lower ρ M) M b) / M) atTop (𝓝 P)) :
    Tendsto (fun M => Real.log (unweighted (lower ρ M) M (X M) (Y M)).card / M)
      atTop (𝓝 (P + b * (Real.log ρ - 1))) := by
  have top := (pressure.add (((mass_tendsto hr).sub_const 1).const_mul b)).add
    (grid.const_mul |b|)
  rw [mul_zero, add_zero] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' weighted_rate top
  · filter_upwards [small, exists_w] with M hs hw
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (Nat.cast_pos.mpr (card_pos.mpr hw)) (Nat.cast_le.mpr (family_card_le hs))) (Nat.cast_nonneg _)
  · filter_upwards [small, exists_w, eventually_gt_atTop 0] with M hs hw hm
    exact log_card_bound b hm (hw.mono (family_inclusion hs))

/-- Removing even numbers from the lcm costs at most one factor of Y. -/
theorem two_pow_le_oddLcm {Y : ℕ} (hY : 0 < Y) :
    2 ^ Y ≤ (Y+1) * (Y * oddLcm Y) := by
  have div : Nat.lcmUpto Y ∣ 2 ^ Nat.log 2 Y * oddLcm Y := by
    refine lcm_dvd fun n hn => ?_
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    obtain ⟨k,m,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
    have le1 := (Nat.le_of_dvd lo (dvd_mul_right (2^k) m)).trans hi
    have le2 := (Nat.le_of_dvd lo (dvd_mul_left m (2^k))).trans hi
    have pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at lo)
    refine Nat.mul_dvd_mul (pow_dvd_pow _ (Nat.le_log_of_pow_le (by decide) le1)) ?_
    exact dvd_lcm (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,le2⟩,odd⟩)
  have qty := (oddLcm_valid Y).1
  have h := Nat.le_of_dvd (by positivity) div
  exact (Chebyshev.two_pow_le_mul_lcmUpto Y).trans (Nat.mul_le_mul_left (Y+1)
    (h.trans (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hY.ne'))))

/-- A polynomial lower bound on the lcm for the entire relevant range of cutoffs. -/
theorem oddLcm_large {Y M : ℕ} (hm : 2 ≤ M) (hl : 8 * Real.log M ≤ Y)
    (hu : Y ^ 2 ≤ M) : M ^ 2 ≤ oddLcm Y := by
  have hm' : 1 < (M : ℝ) := by exact_mod_cast hm
  have hp : 0 < Real.log M := Real.log_pos hm'
  have hy : 0 < (Y : ℝ) := by linarith
  have hy' : 0 < Y := by exact_mod_cast hy
  have hpow : M ^ 4 ≤ 2 ^ Y := by
    have h : (M : ℝ) ^ 4 ≤ (2 : ℝ) ^ Y := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hlog : (1:ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast
      nlinarith [mul_lt_mul_of_pos_left hlog hy]
    exact_mod_cast h
  have hY : Y+1 ≤ M := by
    by_cases y : Y = 1
    · omega
    nlinarith
  have h : M^2 * M^2 ≤ M^2 * oddLcm Y := by
    rw [← pow_add, show 2+2=4 from rfl]
    refine hpow.trans ((two_pow_le_oddLcm hy').trans ?_)
    rw [← mul_assoc, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by omega))
  exact le_of_mul_le_mul_left h (by positivity)

/-- The actual cutoffs from Theorems 1.1–1.3, floored for the integer tests. -/
noncomputable def paperY (M : ℕ) : ℕ :=
  ⌊Real.exp (3 * Real.log M * Real.log (Real.log (Real.log M)) /
    Real.log (Real.log M))⌋₊

noncomputable def paperX (M : ℕ) : ℕ := ⌊(M : ℝ) / Real.log M ^ 6⌋₊

private theorem quadratic_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 2 * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 2
  norm_num [Nat.factorial] at h
  linarith

/-- The cutoff grows faster than needed for the grid error, but stays below √M. -/
theorem paperY_bounds :
    ∀ᶠ M : ℕ in atTop, paperY M ^ 2 ≤ M ∧ M ^ 2 ≤ oddLcm (paperY M) := by
  have tx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have tl := Real.tendsto_log_atTop.comp tx
  have tz := Real.tendsto_log_atTop.comp tl
  filter_upwards [eventually_ge_atTop 2, tx.eventually (eventually_ge_atTop 12),
    tl.eventually (eventually_gt_atTop 0), tz.eventually (eventually_ge_atTop 12)]
    with M hm hx hl hz
  let x := Real.log M
  let l := Real.log x
  let z := Real.log l
  let t := 3*x*z/l
  change 12 ≤ x at hx
  change 0 < l at hl
  change 12 ≤ z at hz
  have hx0 : 0 < x := by linarith
  have he : Real.exp l = x := Real.exp_log hx0
  have hz' : Real.exp z = l := Real.exp_log hl
  have hl2 : l^2 ≤ 2*x := by simpa only [he] using quadratic_exp hl.le
  have hz2 : z^2 ≤ 2*l := by
    simpa only [hz'] using quadratic_exp (show 0 ≤ z by linarith)
  have hzl : 6*z ≤ l := by nlinarith
  have ht : 2*l ≤ t := by
    apply (le_div_iff₀ hl).mpr
    nlinarith
  have ht' : t+t ≤ x := by
    unfold t
    rw [← add_div, div_le_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_left hzl hx0.le]
  have hu : paperY M ^ 2 ≤ M := by
    have hu' : (paperY M : ℝ)^2 ≤ M := calc
      _ ≤ (Real.exp t)^2 := by
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos t).le) _
      _ = Real.exp (t+t) := by rw [sq, Real.exp_add]
      _ ≤ Real.exp x := Real.exp_le_exp.mpr ht'
      _ = M := Real.exp_log (by positivity)
    exact_mod_cast hu'
  refine ⟨hu,oddLcm_large hm ?_ hu⟩
  have lower_exp : x^2 ≤ Real.exp t := by
    calc
      _ = Real.exp (2*l) := by rw [two_mul, Real.exp_add, he, sq]
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht
  change 8*x ≤ (⌊Real.exp t⌋₊ : ℝ)
  nlinarith [Nat.lt_floor_add_one (Real.exp t)]

theorem paper_grid :
    Tendsto (fun M : ℕ => (M : ℝ) / oddLcm (paperY M)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [paperY_bounds, eventually_gt_atTop 0] with M bounds hM
  have hm : 0 < (M : ℝ) := by positivity
  have hq : 0 < (oddLcm (paperY M) : ℝ) := Nat.cast_pos.mpr (oddLcm_valid _).1
  rw [div_le_div_iff₀ hq hm, one_mul, ← sq]
  exact_mod_cast bounds.2

/-- The inclusion for the exact parameters of Theorem 1.3, uniformly in B. -/
theorem paper_inclusion :
    ∀ᶠ M : ℕ in atTop, ∀ L : ℕ, ∀ B : Finset ℕ,
      weighted L M (paperX M) (paperY M) B ⊆ unweighted L M (paperX M) (paperY M) := by
  filter_upwards [paperY_bounds] with M bounds
  exact fun _ _ => family_inclusion bounds.1

/-- Conditional rate theorem at the cutoffs in the paper. The remaining
inputs are the existence and growth of weighted solutions (Theorem 1.3)
and a single pressure limit at b (Proposition 4.2 with only endpoints frozen). -/
theorem paper_rate {ρ b P : ℝ} (hr : 1 < ρ) (B : ℕ → Finset ℕ)
    (exists_w : ∀ᶠ M in atTop,
      (weighted (lower ρ M) M (paperX M) (paperY M) (B M)).Nonempty)
    (weighted_rate : Tendsto (fun M =>
      Real.log (weighted (lower ρ M) M (paperX M) (paperY M) (B M)).card / M)
      atTop (𝓝 (P + b * (Real.log ρ - 1))))
    (pressure : Tendsto (fun M => Real.log (partition (lower ρ M) M b) / M) atTop (𝓝 P)) :
    Tendsto (fun M =>
      Real.log (unweighted (lower ρ M) M (paperX M) (paperY M)).card / M)
      atTop (𝓝 (P + b * (Real.log ρ - 1))) :=
  rate_transfer hr paperX paperY B (paperY_bounds.mono fun _ h => h.1)
    paper_grid exists_w weighted_rate pressure

end Paper287.Rounded
