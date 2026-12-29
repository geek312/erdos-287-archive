import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Factoring the signed remainder in the eleven-group sieve

For a single well-factorable weight at level D, convolution by a one-bounded
sequence of length E ≤ D preserves factorability at DE at the cost of a
single divisor function in the factor bounds. Equalities of convolutions
are required only at squarefree arguments, exactly as in the sieve.
The auxiliary modulus and its root enter after choosing the factors.
-/

namespace Erdos287.Scheme9
open Finset

variable {K : Type*} [NormedCommRing K]
variable {D E R S : ℝ} {f g : ArithmeticFunction K}

def Supported (R : ℝ) (f : ArithmeticFunction K) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → (n : ℝ) ≤ R

def OneBounded (f : ArithmeticFunction K) : Prop :=
  ∀ n : ℕ, ‖f n‖ ≤ 1

def DivisorBounded (f : ArithmeticFunction K) : Prop :=
  ∀ n : ℕ, ‖f n‖ ≤ (n.divisors.card : ℝ)

def Split (R S : ℝ) (f : ArithmeticFunction K)
    (bound : ArithmeticFunction K → Prop) : Prop :=
  ∃ a b : ArithmeticFunction K,
    Supported R a ∧ Supported S b ∧ bound a ∧ bound b ∧
    ∀ n : ℕ, Squarefree n → f n = (a*b) n

def WellFactorable (D : ℝ) (f : ArithmeticFunction K) : Prop :=
  ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R*S = D → Split R S f OneBounded

def Admissible (D : ℝ) (f : ArithmeticFunction K) : Prop :=
  (∀ n : ℕ, Squarefree n → f n ≠ 0 → (n : ℝ) ≤ D) ∧
  ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R*S = D → Split R S f DivisorBounded

theorem Supported.convolution (hf : Supported R f) (hg : Supported S g) :
    Supported (R*S) (f*g) := by
  intro n hn
  by_contra bad
  apply hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro x hx
  by_cases h : f x.1 = 0
  · rw [h, zero_mul]
  by_cases k : g x.2 = 0
  · rw [k, mul_zero]
  have hmul := mul_le_mul (hf _ h) (hg _ k) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hf _ h))
  rw [← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hx).1] at hmul
  exact (bad hmul).elim

theorem OneBounded.divisor (hf : OneBounded f) : DivisorBounded f := by
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  apply (hf n).trans
  exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)

theorem OneBounded.convolution (hf : OneBounded f) (hg : OneBounded g) :
    DivisorBounded (f*g) := by
  intro n
  rw [ArithmeticFunction.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ n.divisorsAntidiagonal, (1:ℝ) := by
      refine sum_le_sum fun x _ => (norm_mul_le _ _).trans ?_
      simpa using mul_le_mul (hf x.1) (hg x.2) (norm_nonneg _) zero_le_one
    _ = _ := by rw [← Nat.map_div_right_divisors]; simp

private theorem squarefree_congr {a b : ArithmeticFunction K}
    (h : ∀ n : ℕ, Squarefree n → f n = (a*b) n)
    {n : ℕ} (hn : Squarefree n) : (f*g) n = ((a*b)*g) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun x hx => ?_
  have d : x.1 ∣ n := ⟨x.2,(Nat.mem_divisorsAntidiagonal.mp hx).1.symm⟩
  rw [h _ (hn.squarefree_of_dvd d)]

private theorem extend_right (hf : WellFactorable D f) (hg : Supported E g)
    (hb : OneBounded g) (one : 1 ≤ E) (hr : 1 ≤ R) (hs : E ≤ S)
    (eq : R*S = D*E) : Split R S (f*g) DivisorBounded := by
  have he : 0 < E := by linarith
  obtain ⟨a,b,ha,hb',ba,bb,h⟩ := hf R (S/E) hr ((one_le_div he).mpr hs)
    (by rw [← mul_div_assoc,eq,mul_div_cancel_right₀ D he.ne'])
  refine ⟨a,b*g,ha,?_,ba.divisor,bb.convolution hb,?_⟩
  · simpa only [div_mul_cancel₀ S he.ne'] using hb'.convolution hg
  · intro n hn
    rw [squarefree_congr h hn,mul_assoc]

private theorem extend_ordered (hf : WellFactorable D f) (hg : Supported E g)
    (hb : OneBounded g) (one : 1 ≤ E) (small : E ≤ D)
    (hr : 1 ≤ R) (ord : R ≤ S) (eq : R*S = D*E) : Split R S (f*g) DivisorBounded := by
  apply extend_right hf hg hb one hr _ eq
  by_contra! lt
  have hs : 0 < S := by linarith
  exact (mul_lt_mul_of_pos_left lt hs).not_ge
    ((mul_le_mul_of_nonneg_right (lt.le.trans small) (by linarith : 0 ≤ E)).trans
      (eq ▸ mul_le_mul_of_nonneg_right ord hs.le))

/-- The larger capacity in each split absorbs the short sequence.
The proof is independent of any prime distribution estimate. -/
theorem admissible_short_convolution (hf : WellFactorable D f) (hg : Supported E g)
    (hb : OneBounded g) (one : 1 ≤ E) (small : E ≤ D) :
    Admissible (D*E) (f*g) := by
  have hd := one.trans small
  have level : 1 ≤ D*E := one_le_mul_of_one_le_of_one_le hd one
  have splits (R S : ℝ) (hr : 1 ≤ R) (hs : 1 ≤ S) (eq : R*S = D*E) :
      Split R S (f*g) DivisorBounded := by
    rcases le_total R S with h | h
    · exact extend_ordered hf hg hb one small hr h eq
    obtain ⟨a,b,ha,hb',ba,bb,factor⟩ := extend_ordered hf hg hb one small hs h
      ((mul_comm _ _).trans eq)
    exact ⟨b,a,hb',ha,bb,ba,fun n hn => by rw [factor n hn,mul_comm]⟩
  refine ⟨?_,splits⟩
  obtain ⟨a,b,ha,hb',_,_,factor⟩ := splits 1 _ le_rfl level (one_mul _)
  intro n hn ne
  rw [factor n hn] at ne
  simpa using ha.convolution hb' n ne


/-- A mask on the argument, e.g. removing primes outside the sieving
interval or moduli sharing a factor with the auxiliary modulus. -/
noncomputable def mask (P : ℕ → Prop) (f : ArithmeticFunction K) : ArithmeticFunction K := by
  classical
  exact ⟨fun n => if P n then f n else 0,by simp⟩

private theorem mask_yes {P : ℕ → Prop} {n : ℕ} (h : P n) : mask P f n = f n := by
  classical
  exact if_pos h

private theorem mask_no {P : ℕ → Prop} {n : ℕ} (h : ¬P n) : mask P f n = 0 := by
  classical
  exact if_neg h

theorem mask_convolution (P : ℕ → Prop) (mulP : ∀ m n, P (m*n) ↔ P m ∧ P n)
    (a b : ArithmeticFunction K) :
    mask P (a*b) = mask P a * mask P b := by
  ext n
  by_cases test : P n
  · rw [mask_yes test,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨l,r⟩ := (mulP x.1 x.2).mp ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm ▸ test)
    rw [mask_yes l,mask_yes r]
  · rw [mask_no test,ArithmeticFunction.mul_apply]
    symm
    refine sum_eq_zero fun x hx => ?_
    by_cases l : P x.1
    · have r : ¬P x.2 := fun h => test
        ((Nat.mem_divisorsAntidiagonal.mp hx).1 ▸ (mulP _ _).mpr ⟨l,h⟩)
      rw [mask_no r,mul_zero]
    · rw [mask_no l,zero_mul]

private theorem mask_preserves (P : ℕ → Prop) (hs : Supported R f) (hb : OneBounded f) :
    Supported R (mask P f) ∧ OneBounded (mask P f) := by
  constructor
  · intro n hn
    by_cases h : P n
    · rw [mask_yes h] at hn
      exact hs n hn
    · exact (hn (mask_no h)).elim
  · intro n
    by_cases h : P n
    · rw [mask_yes h]
      exact hb n
    · rw [mask_no h,norm_zero]
      exact zero_le_one

/-- The product of sieving primes may include any prescribed list.
For example, take P p to mean y < p < z and p does not divide W. -/
def AllowedPrimes (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → P p

theorem restrict_sieving_primes (hf : WellFactorable D f) (P : ℕ → Prop) :
    WellFactorable D (mask (AllowedPrimes P) f) := by
  have mulP (m n : ℕ) : AllowedPrimes P (m*n) ↔ AllowedPrimes P m ∧ AllowedPrimes P n := by
    constructor
    · intro h
      exact ⟨fun p hp hd => h p hp (hd.trans (dvd_mul_right _ _)),
             fun p hp hd => h p hp (hd.trans (dvd_mul_left _ _))⟩
    · rintro ⟨ha,hb⟩ p hp hd
      exact (hp.dvd_mul.mp hd).elim (ha p hp) (hb p hp)
  intro R S hr hs eq
  obtain ⟨a,b,ha,hb,ba,bb,h⟩ := hf R S hr hs eq
  obtain ⟨sa,ca⟩ := mask_preserves (AllowedPrimes P) ha ba
  obtain ⟨sb,cb⟩ := mask_preserves (AllowedPrimes P) hb bb
  refine ⟨_,_,sa,sb,ca,cb,?_⟩
  intro n hn
  rw [← mask_convolution _ mulP]
  by_cases test : AllowedPrimes P n
  · rw [mask_yes test,mask_yes test,h n hn]
  · rw [mask_no test,mask_no test]

/-- At each split one pair of factors works for *all* auxiliary roots.
Only the elementary coprimality mask depends on q, and neither factor
depends on the root u or on its coefficient. The coefficient can have
arbitrary sign. This is an exact finite identity, before estimation. -/
theorem common_factors_for_roots (hf : WellFactorable D f) (hg : Supported E g)
    (hb : OneBounded g) (one : 1 ≤ E) (small : E ≤ D) (P : ℕ → Prop)
    (hr : 1 ≤ R) (hs : 1 ≤ S) (eq : R*S = D*E) :
    ∃ a b : ArithmeticFunction K,
      Supported R a ∧ Supported S b ∧ DivisorBounded a ∧ DivisorBounded b ∧
      ∀ (F q u : ℕ) (γ : ℕ → ℕ → K) (t : ℕ), Squarefree t →
       γ q u * mask (Nat.Coprime (F*q)) (mask (AllowedPrimes P) f * g) t =
         ∑ x ∈ t.divisorsAntidiagonal,
           γ q u * (mask (Nat.Coprime (F*q)) a x.1 * mask (Nat.Coprime (F*q)) b x.2) := by
  have hw := admissible_short_convolution (restrict_sieving_primes hf P) hg hb one small
  obtain ⟨a,b,ha,hb',ba,bb,h⟩ := hw.2 R S hr hs eq
  refine ⟨a,b,ha,hb',ba,bb,?_⟩
  intro F q u γ t ht
  rw [← mul_sum, ← ArithmeticFunction.mul_apply,
    ← mask_convolution _ (fun _ _ => Nat.coprime_mul_iff_right)]
  by_cases test : (F*q).Coprime t
  · rw [mask_yes test,mask_yes test,h t ht]
  · rw [mask_no test,mask_no test]

end Erdos287.Scheme9
