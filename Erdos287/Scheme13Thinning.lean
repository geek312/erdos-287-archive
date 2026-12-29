import Erdos287.Scheme12SignedModel
import Erdos287.Scheme13Packets

/-! Conditional averaging of the signed Rosser polynomial, one
monomial at a time. -/
namespace Erdos287.Scheme13Thinning
open Finset Chen.LinearSieve Scheme10Far Erdos287GapTheory.AffineSieve LocalModel
open Scheme11Pair (Marks)
open Scheme12WellFactorableCollapse Scheme12Mixture Scheme12Conditioning Scheme12SignedModel
open Scheme13Packets
open scoped Classical
open private fiber_sum from Erdos287.Scheme12Conditioning
noncomputable section

theorem restrict_eval {S U : Finset ℕ} (hu : U ⊆ S) (w : ℕ → ℝ)
    (z : ℕ) (upper : Bool) (D : ℝ) :
    rosserEval S (fun p => if p ∈ U then w p else 0) z upper D =
      rosserEval U w z upper D := by
  induction z using Nat.strong_induction_on generalizing D upper with
  | h z ih =>
    rw [rosserEval]
    conv_rhs => rw [rosserEval]
    split
    · rfl
    congr 1
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.val ∈ U
    · rw [if_pos (hu hp),if_pos hp,if_pos hp,ih p.val p.isLt]
    · simp [hp]

theorem full_factors {R : RosserCut} {t : ℕ} (h : raw R t ≠ 0) :
    t ∣ ∏ p ∈ R.P, p := by
  obtain ⟨ps,hp,rfl⟩ := occurrence h
  exact rosserTerms_prod_dvd _ _ _ _ hp

theorem monomial_factors {X P t : ℕ} {R : RosserCut}
    (hP : R.P = goodPrimes P X) (ht : raw R t ≠ 0) :
    Squarefree t ∧ t.primeFactors ⊆ goodPrimes P X := by
  refine ⟨Scheme12ContractedRosser.supported_squarefree R ht, ?_⟩
  rw [← hP]
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨q,hq,v⟩ := (pr.prime.dvd_finsetProd_iff id).mp (dv.trans (full_factors ht))
  exact (Nat.prime_dvd_prime_iff_eq pr (R.prime q hq)).mp v ▸ hq

theorem finite_eval (R : RosserCut) (w : ℕ → ℝ) {v : ℕ} (hv : v ≠ 0) :
    Scheme12ContractedRosser.contracted R w v =
      ∑ t ∈ Icc 1 ⌊R.D⌋₊, if t ∣ v then Scheme12ContractedRosser.coeff R w t else 0 := by
  rw [Scheme12ContractedRosser.contracted, ← sum_filter]
  symm
  refine sum_subset (fun t h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hv⟩) ?_
  intro t ht hn
  by_contra nz
  have h : raw R t ≠ 0 := left_ne_zero_of_mul nz
  exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(Scheme13Packets.support h).1,
    Nat.le_floor (Scheme13Packets.support h).2.le⟩,(Nat.mem_divisors.mp ht).1⟩)

theorem polynomial (R : RosserCut) (w : ℕ → ℝ) :
    rosserEval R.P w R.z true R.D =
      ∑ t ∈ Icc 1 ⌊R.D⌋₊, raw R t * ∏ p ∈ t.primeFactors, w p := by
  let v := ∏ p ∈ R.P, p
  have pos : v ≠ 0 := (prod_pos fun p hp => (R.prime p hp).pos).ne'
  have e : rosserEval R.P (fun p => if p ∣ v then w p else 0) R.z true R.D =
      rosserEval R.P w R.z true R.D := by
    have h := restrict_eval (show R.P ⊆ R.P from Subset.rfl) w R.z true R.D
    have hi : (fun p : ℕ => if p ∈ R.P then (if p ∣ v then w p else 0) else 0) =
        (fun p => if p ∈ R.P then w p else 0) := by
      funext p
      split_ifs with hp hv
      · rfl
      · exact (hv (dvd_prod_of_mem id hp)).elim
      · rfl
    rw [← restrict_eval (show R.P ⊆ R.P from Subset.rfl) (fun p => if p ∣ v then w p else 0),hi,h]
  rw [← e,← Scheme12ContractedRosser.contracted_eval R w pos,finite_eval R w pos]
  refine sum_congr rfl fun t _ => ?_
  split
  · rfl
  · rename_i bad
    have ht : raw R t = 0 := by_contra fun h => bad (full_factors h)
    rw [ht,zero_mul]

variable {ι : Type*} [Fintype ι] {X P : ℕ} {r : Roots ι X P}

theorem unblocked_eval {R : RosserCut} (hP : R.P = goodPrimes P X)
    (M : Marks r) (x : Sample X P) :
    rosserEval (unblocked M x) primeDensity R.z true R.D =
      ∑ t ∈ Icc 1 ⌊R.D⌋₊, raw R t * ∏ p : PrimeIndex X P,
        (if p.val ∣ t then g M p (x p) else 1) := by
  have sub : unblocked M x ⊆ R.P := by
    rw [hP]
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  let w := fun p : ℕ => if p ∈ unblocked M x then primeDensity p else 0
  rw [← restrict_eval sub,polynomial R w]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : raw R t = 0
  · simp [ht]
  obtain ⟨hs,hf⟩ := monomial_factors hP ht
  rw [← product_factors t hs hf w]
  congr 1
  refine prod_congr rfl fun p _ => ?_
  have hit : p.val ∈ unblocked M x ↔ x p ∈ free M p := by simp [unblocked]
  have pr := (mem_filter.mp p.property).2.1
  simp [w,g,hit,Nat.totient_prime pr,Nat.cast_sub pr.one_le,one_div]


def atom (M : Marks r) (p : PrimeIndex X P) (z : Residues p) :=
  if z = M.b p then rate M p else 0

theorem matched (M : Marks r) (p : PrimeIndex X P) (y : Residues p) :
    (∑ z ∈ oneSet M p, g M p z * (if label M p z = y then 1 else 0)) =
    ∑ z ∈ oneSet M p, atom M p z * (if label M p z = y then 1 else 0) := by
  have a : (oneSet M p).filter (fun z => z ∈ free M p) = free M p := by
    ext z
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_sdiff.mp h).1,h⟩⟩
  have bm : M.b p ∈ oneSet M p := (mem_sdiff.mp (b_mem M p)).1
  simp only [g,atom,ite_mul,zero_mul,← sum_filter, a]
  have b : (oneSet M p).filter (fun z => z = M.b p) = {M.b p} := by
    ext z; simp only [mem_filter,mem_singleton]
    exact and_iff_right_of_imp (by rintro rfl; exact bm)
  rw [b,sum_singleton,label,if_pos (b_mem M p)]
  have eq : ∀ z ∈ free M p, label M p z = M.b p := fun z hz => if_pos hz
  rw [sum_congr rfl (fun z hz => congrArg (fun a : Residues p =>
    1/((p.val:ℝ)-1)*(if a=y then (1:ℝ) else 0)) (eq z hz)),sum_const,nsmul_eq_mul,rate]
  ring

theorem monomial (M : Marks r) (t : ℕ) (f : Sample X P → ℝ)
    (hf : ∀ x, f (labels M x) = f x) :
    (∑ x∈Fintype.piFinset (oneSet M),
      (∏ p : PrimeIndex X P, if p.val ∣ t then g M p (x p) else 1)*f x) =
    (∑ x∈Fintype.piFinset (oneSet M),
      (∏ p : PrimeIndex X P, if p.val ∣ t then atom M p (x p) else 1)*f x) := by
  rw [fiber_sum M (fun p z => if p.val ∣ t then g M p z else 1) f hf,
      fiber_sum M (fun p z => if p.val ∣ t then atom M p z else 1) f hf]
  refine sum_congr rfl fun y _ => congrArg (f y * ·) ?_
  refine prod_congr rfl fun p _ => ?_
  by_cases h : p.val ∣ t
  · simp only [h,if_true]
    exact matched M p (y p)
  · simp only [h,if_false]

theorem retention_at (M : Marks r) (inj : ∀ p, Function.Injective (r p))
    (p : PrimeIndex X P) (hp : Fintype.card ι + 2 < p.val) :
    rate M p = retain (Fintype.card ι + 2) p.val := by
  rw [rate_formula M inj,retain,if_pos ⟨by omega,hp⟩]
  push_cast
  ring



def struck (M : Marks r) (t : ℕ) (x : Sample X P) :=
  ∀ p : PrimeIndex X P, p.val ∣ t → x p = M.b p

theorem atom_product (M : Marks r) (inj : ∀ p, Function.Injective (r p))
    (hp : ∀ p : PrimeIndex X P, Fintype.card ι + 2 < p.val)
    {t : ℕ} (hs : Squarefree t) (sf : t.primeFactors ⊆ goodPrimes P X) (x : Sample X P) :
    (∏ p : PrimeIndex X P, if p.val ∣ t then atom M p (x p) else 1) =
      if struck M t x then ∏ p ∈ t.primeFactors,retain (Fintype.card ι + 2) p else 0 := by
  split
  · rename_i hit
    rw [← product_factors t hs sf (retain _)]
    refine prod_congr rfl fun p _ => ?_
    by_cases h : p.val ∣ t
    · rw [if_pos h,if_pos h,atom,if_pos (hit p h),retention_at M inj p (hp p)]
    · rw [if_neg h,if_neg h]
  · rename_i miss
    unfold struck at miss
    push Not at miss
    obtain ⟨p,hp,ne⟩ := miss
    exact prod_eq_zero (mem_univ p) (by rw [if_pos hp,atom,if_neg ne])

theorem comparison {R : RosserCut} (hP : R.P = goodPrimes P X)
    (M : Marks r) (inj : ∀ p, Function.Injective (r p))
    (hp : ∀ p : PrimeIndex X P, Fintype.card ι + 2 < p.val)
    (f : Sample X P → ℝ) (hf : ∀ x, f (labels M x) = f x) :
    modelMean (oneSet M) (fun x => f x * rosserEval (unblocked M x) primeDensity R.z true R.D) =
    modelMean (oneSet M) (fun x => f x * ∑ t ∈ Icc 1 ⌊R.D⌋₊,
      if struck M t x then aggregate R (Fintype.card ι + 2) t else 0) := by
  unfold modelMean
  congr 1
  simp_rw [unblocked_eval hP,Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp_rw [recover,Scheme12ContractedRosser.coeff]
  by_cases zero : raw R t = 0
  · unfold raw at zero
    simp [raw,zero]
  obtain ⟨hs,sf⟩ := monomial_factors hP zero
  have e (a c : ℝ) : a * (raw R t * c) = raw R t * (c*a) := by ring
  simp_rw [e]
  rw [← Finset.mul_sum,monomial M t f hf,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [atom_product M inj hp hs sf x]
  unfold raw
  split <;> ring


end
end Erdos287.Scheme13Thinning
