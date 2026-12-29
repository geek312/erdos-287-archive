import Erdos287.Scheme12LocalIdentity
import Erdos287.Scheme12AuxModel
import Erdos287.Scheme11DoubleProjection

/-! From the actual marked coefficients to the centered labels.
The auxiliary mark is retained even when it shares an ordinary prime. -/
namespace Erdos287.Scheme12Centered
open Finset Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned Ordinary
open Scheme12AuxModel Scheme12LocalIdentity Scheme11Projection
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P T : ℕ} {R : ℝ}

set_option maxHeartbeats 1200000 in
theorem marked_centered (A : Sites ι → ℕ) (r : Roots (Sites ι) T P)
    (law : RootLaw A r) (y : (Sites ι → ℕ) → ℝ) (x : Sample T P) :
    markedAmp r (coefficients T P y) none (some none) T x ^ 2 =
      Z (dropRoot (dropRoot r)) (eraseTwo T P y) x ^ 2 := by
  obtain ⟨n,rep⟩ := sample_rep x
  let B : Sites ι → ℕ := fun o => o.elim 0 (fun z => z.elim 0 (fun i => A (some (some i))))
  let b : Roots (Sites ι) T P := fun p o =>
    o.elim (x p+1) (fun z => z.elim (x p+1) (fun i => r p (some (some i))))
  have hm : markedAmp r (coefficients T P y) none (some none) T x ^ 2 =
      weight B (support T P) (coefficients T P y) n := by
    unfold markedAmp Scheme11Grouped.marked weight
    rw [sum_filter]
    congr 1
    refine sum_congr rfl fun d hd => ?_
    rw [represented_divisors A r law x n rep hd]
    have eq : (∀ i,d i ∣ form B i n) ↔
        (d none=1 ∧ d (some none)=1) ∧ ∀ i,d i ∣ form A i n := by
      constructor
      · intro h
        have h₁ : d none = 1 := by simpa [B,form] using h none
        have h₂ : d (some none) = 1 := by simpa [B,form] using h (some none)
        refine ⟨⟨h₁,h₂⟩,?_⟩
        rintro (_|_|i)
        · simp [h₁]
        · simp [h₂]
        · exact h (some (some i))
      · rintro ⟨⟨a,c⟩,h⟩ (_|_|i)
        · simp [a]
        · simp [c]
        · exact h (some (some i))
    split_ifs <;> grind
  have avoid (p : PrimeIndex T P) : x p ≠ x p+1 := by
    let : Fact (Nat.Prime p.val) := ⟨(mem_filter.mp p.property).2.1⟩
    simp
  have hz : Z b y x = Z (dropRoot (dropRoot r)) (eraseTwo T P y) x := by
    rw [drop_value b y x avoid,drop_value (dropRoot b) _ x avoid]
    rfl
  rw [hm,weight_transform,← hz]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨hs,hsub⟩ := supported_factors hu i
  have hv := Nat.gcd_dvd_left (u i) (form B i n)
  rw [← product_factors _ (hs.squarefree_of_dvd hv)
    ((Nat.primeFactors_mono hv hs.ne_zero).trans hsub) (fun p => 1-(p:ℝ))]
  refine prod_congr rfl fun p _ => ?_
  have eq : x p=b p i ↔ p.val∣form B i n := by
    have h : x p=r p i ↔ p.val∣form A i n := by
      rw [law,← rep,← ZMod.natCast_eq_zero_iff]; simp [form]
    rcases i with (_|_|i)
    · simp [b,B,form,avoid,(mem_filter.mp p.property).2.1.not_dvd_one]
    · simp [b,B,form,avoid,(mem_filter.mp p.property).2.1.not_dvd_one]
    · exact h
  simp [Nat.dvd_gcd_iff,eq]

omit [Fintype ι] [DecidableEq ι] in
theorem aux_centered (A : Sites ι → ℕ) (r : Roots (Sites ι) T P)
    (law : RootLaw A r) (hR : ⌊R⌋₊ ≤ T) (x : Sample T P) :
    auxAmp r (some none) R x = ∑ a ∈ sieveAtoms P R,
      (1 / sieveMass P R) * ∏ p, if p.val ∣ a then atom r p none (x p) else 1 := by
  obtain ⟨n,rep⟩ := sample_rep x
  let j : Sites ι := some none
  let v := form A j n
  have eq (p : PrimeIndex T P) : x p=r p j ↔ p.val∣v := by
    unfold v
    rw [law,← rep,← ZMod.natCast_eq_zero_iff]; simp [form]
  have fac (a : ℕ) (ha : a ∈ sieveAtoms P R) :
      Squarefree a ∧ a.primeFactors ⊆ goodPrimes P T := by
    obtain ⟨b,sq,cp⟩ := mem_filter.mp ha
    refine ⟨sq,fun p hp => ?_⟩
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,(Nat.le_of_dvd (mem_Icc.mp b).1 dv).trans
      ((mem_Icc.mp b).2.trans hR)⟩,pr,cp.of_dvd_right dv⟩
  have val : auxAmp r j R x = Scheme11SelbergAux.Q P R v := by
    rw [auxAmp, Scheme11SelbergAux.expansion]
    refine sum_congr rfl fun d _ => ?_
    by_cases ex : ∃ a ∈ sieveAtoms P R, d ∣ a
    · obtain ⟨a,ha,dv⟩ := ex
      obtain ⟨sf,sub⟩ := fac a ha
      have rule : auxAt r j d x ↔ d ∣ v := by
        constructor
        · intro h
          rw [← Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd dv)]
          apply (Nat.prod_primeFactors_dvd_iff (by simp [v,form])).mpr
          intro p hp
          let q : PrimeIndex T P := ⟨p,sub (Nat.primeFactors_mono dv sf.ne_zero hp)⟩
          exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
            (eq q).mp (h q (Nat.mem_primeFactors.mp hp).2.1),by simp [v,form]⟩
        · exact fun h p hp => (eq p).mpr (hp.trans h)
      simp only [rule]
    · have emp : (sieveAtoms P R).filter (d ∣ ·) = ∅ := eq_empty_iff_forall_notMem.mpr
        fun a ha => ex ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
      simp [Scheme11SelbergAux.coeff,emp]
  rw [val,Scheme11SelbergAux.Q,Finset.sum_div]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨sf,sub⟩ := fac a ha
  have dv := Nat.gcd_dvd_left a v
  rw [← product_factors _ (sf.squarefree_of_dvd dv)
    ((Nat.primeFactors_mono dv sf.ne_zero).trans sub) (fun p => 1-(p:ℝ))]
  have den : (∏ p : PrimeIndex T P, if p.val∣a then (p.val:ℝ)-1 else 1) = (a.totient:ℝ) := by
    rw [product_factors _ sf sub (fun p => (p:ℝ)-1),Nat.totient_eq_div_primeFactors_mul,
      Nat.prod_primeFactors_of_squarefree sf,Nat.div_self (Nat.pos_of_ne_zero sf.ne_zero),one_mul,Nat.cast_prod]
    apply prod_congr rfl; intro p hp
    rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le,Nat.cast_one]
  have fact (p : PrimeIndex T P) : (if p.val ∣ a then atom r p none (x p) else 1) =
      (if p.val ∣ a.gcd v then 1-(p.val:ℝ) else 1) /
      (if p.val ∣ a then (p.val:ℝ)-1 else 1) := by
    by_cases da : p.val ∣ a <;> by_cases dd : p.val ∣ v <;>
      simp [atom,chi,show some none = j from rfl,eq,da,dd,Nat.dvd_gcd_iff]
  simp_rw [fact]
  rw [prod_div_distrib,den]
  ring

variable {X : ℕ}

def pad (T P : ℕ) (y : (Sites ι → ℕ) → ℝ) (u : Sites ι → ℕ) :=
  if u ∈ support T P then y u else 0

theorem padded_amp (h : T ≤ X) (r : Roots (Sites ι) X P)
    (y : (Sites ι → ℕ) → ℝ) (x : Sample X P) :
    markedAmp r (coefficients T P y) none (some none) T x =
      markedAmp r (coefficients X P (pad T P y)) none (some none) X x := by
  have sub : support (ι:=Sites ι) T P ⊆ support X P := by
    intro u hu
    obtain ⟨b,q,a,c⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),q.trans h,a,c⟩
    obtain ⟨lo,hi⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp b i)
    exact mem_Icc.mpr ⟨lo,hi.trans h⟩
  have compat (d : Sites ι → ℕ) : coefficients X P (pad T P y) d = coefficients T P y d := by
    unfold coefficients
    congr 1
    symm
    rw [sum_filter,sum_filter]
    refine sum_subset_zero_on_sdiff sub ?_ ?_
    · intro a ha
      simp [pad,(mem_sdiff.mp ha).2]
    · intro a ha
      simp [pad,ha]
  unfold markedAmp Scheme11Grouped.marked
  simp_rw [compat]
  apply sum_subset (filter_subset_filter _ sub)
  intro d hd hn
  have bad : d ∉ support T P := fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp hd).2⟩)
  have hz : coefficients T P y d = 0 := by_contra fun h => bad (coefficients_supported h)
  simp [hz]

def encodePair (u : ι → ℕ) (a : ℕ) : Word ι X P := fun p => (owner u p,decide (p.val ∣ a))

def data (X P : ℕ) (R : ℝ) (z : (ι → ℕ) → ℝ) (w : Word ι X P) :=
  ∑ u ∈ support X P, ∑ a ∈ sieveAtoms P R,
    if encodePair u a = w then z u / sieveMass P R else 0

theorem kernel_value (A : Sites ι → ℕ) (r : Roots (Sites ι) X P) (law : RootLaw A r)
    (hR : ⌊R⌋₊ ≤ X) (z : (ι → ℕ) → ℝ) (x : Sample X P) :
    kernel r (data X P R z) x =
      Z (dropRoot (dropRoot r)) z x * auxAmp r (some none) R x := by
  rw [aux_centered A r law hR]
  unfold kernel data Z
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  have oo := factored_localValue (dropRoot (dropRoot r)) (supported_factors hu) x
  simp_rw [value_owner _ hu] at oo
  have eq (p : PrimeIndex X P) :
      factor r p (encodePair u a p) (x p) =
        sampledFull (dropRoot (dropRoot r)) p (owner u p) (x p) *
          if p.val ∣ a then atom r p none (x p) else 1 := by
    cases h : owner u p <;> simp [encodePair,factor,h,sampledFull,atom,dropRoot]
  simp_rw [eq]
  rw [prod_mul_distrib,← oo,centeredTuple]
  ring

theorem centered_main (A : Sites ι → ℕ) (r : Roots (Sites ι) X P) (law : RootLaw A r)
    (inj : ∀ p,Function.Injective (r p)) (hT : T ≤ X) (hR : ⌊R⌋₊ ≤ X)
    (y : (Sites ι → ℕ) → ℝ) :
    Scheme12AuxRows.mainForm (coefficients T P y) none (some none) P T R =
      modelMean (sifted r none) (fun x =>
        kernel r (data X P R (eraseTwo X P (pad T P y))) x ^ 2) := by
  rw [← local_identity r inj (by simp : (none : Sites ι) ≠ some none) hT hR]
  simp_rw [padded_amp hT r y,marked_centered A r law,kernel_value A r law hR,mul_pow]

end
end Erdos287.Scheme12Centered
