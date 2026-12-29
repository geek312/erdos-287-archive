import Erdos287.Scheme12WellFactorableCollapse
import Erdos287.Scheme10FarRosser

/-! Independent thinning of finite prime sets and the actual upper Rosser
coefficients. The product cutoff in the vendored definition is exclusive. -/
namespace Erdos287.Scheme12ContractedRosser
open Finset Chen.LinearSieve Scheme10Far
open scoped Classical
noncomputable section

def prob (r : ℕ → ℝ) (S A : Finset ℕ) : ℝ :=
  (∏ p ∈ A, r p) * ∏ p ∈ S \ A, (1-r p)

theorem prob_nonneg {r : ℕ → ℝ} (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1) (S A : Finset ℕ) :
    0 ≤ prob r S A :=
  mul_nonneg (prod_nonneg fun p _ => (hr p).1)
    (prod_nonneg fun p _ => sub_nonneg.mpr (hr p).2)

theorem total_prob (r : ℕ → ℝ) (S : Finset ℕ) :
    ∑ A ∈ S.powerset, prob r S A = 1 := by
  unfold prob
  rw [← prod_add]
  simp

theorem retention (r : ℕ → ℝ) {S B : Finset ℕ} (h : B ⊆ S) :
    (∑ A ∈ S.powerset, if B ⊆ A then prob r S A else 0) = ∏ p ∈ B, r p := by
  let g := fun p => if p ∈ B then 0 else 1-r p
  have a : (∏ p ∈ S, (r p + g p)) = ∏ p ∈ B, r p := by
    rw [← prod_subset (f:=fun p => r p + g p) h (fun p _ hp => by simp [g,hp])]
    exact prod_congr rfl fun p hp => by simp [g,hp]
  rw [← a, prod_add]
  refine sum_congr rfl fun A _ => ?_
  by_cases k : B ⊆ A
  · rw [if_pos k,prob]
    congr 1
    exact prod_congr rfl fun p hp => (if_neg fun hb => (mem_sdiff.mp hp).2 (k hb)).symm
  · obtain ⟨p,hb,hp⟩ := not_subset.mp k
    rw [if_neg (fun h => hp (h hb)), prod_eq_zero
      (mem_sdiff.mpr ⟨h hb,hp⟩) (by simp [g,hb]),mul_zero]

/-- Exact finite expectation of a divisor sum on the independently
retained subset of prime divisors of v. Signs of c are unrestricted. -/
theorem finite_thinning (c r : ℕ → ℝ) (v : ℕ) (hv : v ≠ 0)
    (hs : ∀ d ∈ v.divisors, c d ≠ 0 → Squarefree d) :
    (∑ d ∈ v.divisors, c d * ∏ p ∈ d.primeFactors, r p) =
      ∑ A ∈ v.primeFactors.powerset, prob r v.primeFactors A *
        ∑ d ∈ (∏ p ∈ A,p).divisors, c d := by
  have law (A : Finset ℕ) (hA : A ∈ v.primeFactors.powerset) :
      (∑ d ∈ (∏ p ∈ A,p).divisors, c d) =
        ∑ d ∈ v.divisors, if d.primeFactors ⊆ A then c d else 0 := by
    have sub := mem_powerset.mp hA
    have pr (p : ℕ) (hp : p ∈ A) := (Nat.mem_primeFactors.mp (sub hp)).1
    have pos : (∏ p ∈ A,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (pr p hp).ne_zero
    have dv : (∏ p ∈ A,p) ∣ v := (prod_dvd_prod_of_subset _ _ id sub).trans
      (Nat.prod_primeFactors_dvd v)
    apply sum_subset_zero_on_sdiff
    · intro d hd; exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans dv,hv⟩
    · intro d hd
      obtain ⟨a,b⟩ := mem_sdiff.mp hd
      split
      · rename_i h
        by_contra ne
        apply b
        rw [Nat.mem_divisors]
        exact ⟨by rw [← Nat.prod_primeFactors_of_squarefree (hs d a ne)]
                  exact prod_dvd_prod_of_subset _ _ id h,pos⟩
      · rfl
    · intro d hd
      exact (if_pos (by rw [← Nat.primeFactors_prod pr]
                        exact Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 pos)).symm
  rw [sum_congr (s₁:=v.primeFactors.powerset) rfl
    (fun A ha => congrArg (prob r v.primeFactors A * ·) (law A ha))]
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← retention r (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hv),Finset.mul_sum]
  exact sum_congr rfl fun A _ => by split_ifs <;> simp [mul_comm]

def coeff (R : RosserCut) (r : ℕ → ℝ) (d : ℕ) : ℝ :=
  rosserCoefficient R.P R.z true R.D d * ∏ p ∈ d.primeFactors,r p

def contracted (R : RosserCut) (r : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ d ∈ v.divisors, coeff R r d

theorem supported_squarefree (R : RosserCut) {d : ℕ}
    (hd : rosserCoefficient R.P R.z true R.D d ≠ 0) : Squarefree d := by
  have sf : Squarefree (∏ p ∈ R.P,p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (R.prime p hp) (R.prime q hq)).mpr ne))
      (fun p hp => (R.prime p hp).squarefree)
  have witness : ∃ ps ∈ rosserTerms R.P R.z true R.D, ps.prod = d := by
    by_contra h
    exact hd (by rw [rosserCoefficient,dif_neg h])
  obtain ⟨ps,h,rfl⟩ := witness
  exact sf.squarefree_of_dvd (rosserTerms_prod_dvd _ _ _ _ h)

theorem contracted_thinning (R : RosserCut) (r : ℕ → ℝ) {v : ℕ} (hv : v ≠ 0) :
    contracted R r v = ∑ A ∈ v.primeFactors.powerset,
      prob r v.primeFactors A * R.sift (∏ p ∈ A,p) := by
  refine finite_thinning (rosserCoefficient R.P R.z true R.D) r v hv ?_
  intro d _ hd
  exact supported_squarefree R hd

theorem coeff_bound (R : RosserCut) {r : ℕ → ℝ} (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1) (d : ℕ) :
    |coeff R r d| ≤ 1 := by
  rw [coeff,abs_mul,abs_of_nonneg (prod_nonneg (s:=d.primeFactors) (f:=r) (fun p _ => (hr p).1))]
  exact mul_le_one₀ (abs_rosserCoefficient_le_one _ _ _ _ _)
    (prod_nonneg fun p _ => (hr p).1) (prod_le_one (fun p _ => (hr p).1) (fun p _ => (hr p).2))

theorem contracted_eval (R : RosserCut) (r : ℕ → ℝ) {v : ℕ} (hv : v ≠ 0) :
    contracted R r v = rosserEval R.P (fun p => if p ∣ v then r p else 0) R.z true R.D := by
  unfold contracted coeff
  rw [sum_rosserCoefficient R.P R.prime,← rosserTerms_sum,
    ← List.sum_toFinset _ (rosserTerms_nodup R.P R.z true R.D)]
  refine sum_congr rfl fun ps hps => ?_
  have h := List.mem_toFinset.mp hps
  have sorted := mem_rosserTerms_pairwise _ _ _ _ h
  have nodup : ps.Nodup := sorted.imp fun h => ne_of_gt h
  have pr (p : ℕ) (hp : p ∈ ps) := R.prime p (mem_rosserTerms_factors _ _ _ _ h p hp).1
  have factors : ps.prod.primeFactors = ps.toFinset := by
    have eq : (∏ p ∈ ps.toFinset,p) = ps.prod := by simpa using List.prod_toFinset id nodup
    rw [← eq]
    exact Nat.primeFactors_prod fun p hp => pr p (List.mem_toFinset.mp hp)
  rw [rosserTermValue,← List.prod_toFinset _ nodup, Finset.prod_ite_zero,factors]
  have iff : ps.prod ∈ v.divisors ↔ ps.prod ∣ v := ⟨fun h => (Nat.mem_divisors.mp h).1,
    fun h => Nat.mem_divisors.mpr ⟨h,hv⟩⟩
  simp only [iff,List.mem_toFinset,descending_primes_prod_dvd pr sorted,
    mul_ite,mul_zero]

theorem contracted_nonneg (R : RosserCut) {r : ℕ → ℝ}
    (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1) (v : ℕ) : 0 ≤ contracted R r v := by
  by_cases hv : v = 0
  · simp [contracted,hv]
  rw [contracted_eval R r hv]
  have h (p : ℕ) (_ : p ∈ R.P) :
      0 ≤ (if p ∣ v then r p else 0) ∧ (if p ∣ v then r p else 0) ≤ 1 := by
    split <;> first | exact hr p | norm_num
  exact (sieveProduct_nonneg _ _ _ (fun p hp => (h p hp).2)).trans
    (rosserEval_bounds _ _ h _ _).2

theorem contracted_prime (R : RosserCut) (r : ℕ → ℝ) {v : ℕ} (hv : v.Prime) (hz : R.z ≤ v) :
    contracted R r v = 1 := by
  rw [contracted_eval R r hv.ne_zero,rosserEval_upper]
  have no (p : Fin R.z) (hp : p.val ∈ R.P) : ¬p.val ∣ v := fun h =>
    (p.isLt.trans_le hz).ne ((Nat.prime_dvd_prime_iff_eq (R.prime _ hp) hv).mp h)
  rw [sum_eq_zero (fun p _ => by split_ifs <;> first | rfl | contradiction | simp_all),sub_zero]

theorem contracted_majorizes_prime (R : RosserCut) {r : ℕ → ℝ}
    (hr : ∀ p, 0 ≤ r p ∧ r p ≤ 1) {v : ℕ} (hz : R.z ≤ v) :
    (if v.Prime then (1:ℝ) else 0) ≤ contracted R r v := by
  split
  · exact (contracted_prime R r ‹_› hz).ge
  · exact contracted_nonneg R hr v

open Scheme12WellFactorableCollapse (retain retain_bounds multiplier multiplier_squarefree)

theorem coeff_retain (R : RosserCut) (K d : ℕ) :
    coeff R (retain K) d = rosserCoefficient R.P R.z true R.D d * multiplier K d := by
  unfold coeff
  by_cases h : rosserCoefficient R.P R.z true R.D d = 0
  · simp [h]
  rw [multiplier_squarefree K (supported_squarefree R h)]

theorem retained_majorizes_prime (R : RosserCut) (K : ℕ) {v : ℕ} (hz : R.z ≤ v) :
    (if v.Prime then (1:ℝ) else 0) ≤
      ∑ d ∈ v.divisors, rosserCoefficient R.P R.z true R.D d * multiplier K d := by
  simp_rw [← coeff_retain]
  exact contracted_majorizes_prime R (r:=retain K) (fun p =>
    ⟨(retain_bounds K p).1.le,(retain_bounds K p).2⟩) hz

end
end Erdos287.Scheme12ContractedRosser
