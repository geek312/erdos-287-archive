import Erdos287GapTheory.PrimeConditionedOffDiag
import Erdos287GapTheory.MarkedPrimes

namespace Erdos287GapTheory.AffineSieve.PrimeConditioned
open Finset LocalModel
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}
abbrev Labels (ι : Type*) (T P : ℕ) := PrimeIndex T P → Option ι

def assigned (a : Labels ι T P) (i : ι) : Finset ℕ :=
  (univ.filter fun p : PrimeIndex T P => a p=some i).image Subtype.val
def decode (a : Labels ι T P) (i : ι) := ∏ p∈assigned a i,p

theorem mem_assigned (a : Labels ι T P) (p : PrimeIndex T P) (i : ι) :
    p.val∈assigned a i ↔ a p=some i := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    exact Subtype.ext he ▸ (mem_filter.mp hq).2
  · intro h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem assigned_good (a : Labels ι T P) (i : ι) : assigned a i ⊆ goodPrimes P T := by
  intro p hp; obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  exact q.property

theorem decode_factors (a : Labels ι T P) (i : ι) :
    (decode a i).primeFactors = assigned a i ∧ Squarefree (decode a i) := by
  have prime (p : ℕ) (hp : p∈assigned a i) := (mem_filter.mp (assigned_good a i hp)).2.1
  exact ⟨Nat.primeFactors_prod prime,Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hn => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime _ hp) (prime _ hq)).mpr hn))
    (fun p hp => (prime _ hp).squarefree)⟩

theorem decode_dvd (a : Labels ι T P) (p : PrimeIndex T P) (i : ι) :
    p.val ∣ decode a i ↔ a p=some i := by
  rw [← mem_assigned a p i,← (decode_factors a i).1]
  simp [Nat.mem_primeFactors,(mem_filter.mp p.property).2.1,(decode_factors a i).2.ne_zero]

theorem decode_injective : Function.Injective (decode (ι:=ι) (T:=T) (P:=P)) := by
  intro a b h; funext p
  have eq (i : ι) : a p=some i ↔ b p=some i := by rw [← decode_dvd,← decode_dvd,h]
  cases ha : a p with
  | some i => exact ((eq i).mp ha).symm
  | none =>
    cases hb : b p with
    | none => rfl
    | some i => exact False.elim (by simpa [ha] using (eq i).mpr hb)

def ordinaryLabel (p : PrimeIndex T P) (i : Option ι) : ℝ :=
  if i.isSome then ((p.val:ℝ)-1)⁻¹ else 1

theorem decode_weight (a : Labels ι T P) :
    (∏ p,ordinaryLabel p (a p)) = ∏ i,((decode a i).totient:ℝ)⁻¹ := by
  have local_eq (p : PrimeIndex T P) :
      ordinaryLabel p (a p) = ∏ i : ι, if a p=some i then ((p.val:ℝ)-1)⁻¹ else 1 := by
    cases h : a p with
    | none => simp [ordinaryLabel,h]
    | some i => simp [ordinaryLabel,h]
  simp_rw [local_eq]; rw [prod_comm]
  apply prod_congr rfl; intro i _
  simp_rw [← decode_dvd]
  obtain ⟨h,sqf⟩ := decode_factors a i
  rw [product_factors _ sqf (h ▸ assigned_good a i) (fun p : ℕ => ((p:ℝ)-1)⁻¹),
    prod_inv_distrib,Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sqf,
    Nat.div_self (Nat.pos_of_ne_zero sqf.ne_zero),one_mul,Nat.cast_prod]
  congr 1
  apply prod_congr rfl; intro p hp
  rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le,Nat.cast_one]

/-- Independent one-dimensional totient masses bound the sum of the
ordinary labels retained after deleting exceptional primes. -/
theorem ordinary_core_bound (H : Finset (Labels ι T P))
    (hH : ∀ a∈H,∀ i,decode a i∈sieveAtoms P T) :
    (∑ a∈H,∏ p,ordinaryLabel p (a p)) ≤ (sieveMass P T)^(Fintype.card ι) := by
  let box := Fintype.piFinset fun _ : ι => sieveAtoms P T
  let w := fun u : ι→ℕ => ∏ i,((u i).totient:ℝ)⁻¹
  have sub : H.image decode ⊆ box := image_subset_iff.mpr fun a ha => Fintype.mem_piFinset.mpr (hH a ha)
  simp_rw [decode_weight]
  change (∑ a∈H,w (decode a))≤_
  rw [← sum_image (f:=w) decode_injective.injOn]
  calc
    _ ≤ ∑ a∈box,w a := sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => prod_nonneg fun i _ => by positivity)
    _ = _ := by
      change (∑ a∈Fintype.piFinset (fun _ : ι => sieveAtoms P T),∏ i,((a i).totient:ℝ)⁻¹)=_
      rw [← Finset.prod_univ_sum (fun _ : ι => sieveAtoms P T) (fun (_ : ι) (n : ℕ) => (n.totient:ℝ)⁻¹)]; simp [sieveMass,sieveAtoms]
theorem decode_atom (a : Labels ι T P) (i : ι) (h : decode a i≤T) :
    decode a i∈sieveAtoms P T := by
  obtain ⟨_,hs⟩ := decode_factors a i
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero,by simpa using h⟩,hs,?_⟩
  exact Nat.coprime_prod_right_iff.mpr fun p hp => (mem_filter.mp (assigned_good a i hp)).2.2

abbrev PairLabel (ι : Type*) := Option ι × Option ι
def pairedBase (p : PrimeIndex T P) (z : PairLabel ι) : ℝ :=
  if z.1=z.2 then ordinaryLabel p z.1 else 0
def pairedError (t : ℝ) : PairLabel ι → ℝ
  | (none,none) => 0
  | (some _,none) | (none,some _) => -1/t^2
  | (some i,some j) => if i=j then (t-1)/t^3 else -(t+2)/t^3

theorem error_mass {t : ℝ} (ht : 2≤t) :
    (∑ z : PairLabel ι, |pairedError t z|) ≤
      2*((Fintype.card ι:ℝ)+1)*(Fintype.card ι)/t^2 := by
  have hpos : 0<t := by linarith
  have hsq : 0<t^2 := sq_pos_of_pos hpos
  have single : |-1/t^2|=1/t^2 := by rw [abs_div,abs_neg,abs_one,abs_of_pos hsq]
  have double (i j : ι) : |pairedError t (some i,some j)|≤2/t^2 := by
    dsimp [pairedError]; split_ifs
    · rw [abs_of_nonneg (prime_errors_sharp ht).2.2.2.1]
      exact (prime_errors_sharp ht).2.2.2.2.trans (div_le_div_of_nonneg_right (by norm_num) hsq.le)
    · rw [abs_div,abs_neg,abs_of_pos (by linarith : 0<t+2),abs_of_pos (pow_pos hpos 3)]
      rw [div_le_div_iff₀ (pow_pos hpos _) hsq]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) hsq.le]
  have row (i : ι) : (∑ j : Option ι, |pairedError t (some i,j)|) ≤ 1/t^2+(Fintype.card ι:ℝ)*(2/t^2) := by
    rw [Fintype.sum_option]
    simp only [pairedError,single]
    apply add_le_add_right
    simpa only [sum_const,card_univ,nsmul_eq_mul,pairedError] using sum_le_sum (s:=univ) (fun j _ => double i j)
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  have none_row : (∑ j : Option ι, |pairedError t (none,j)|)=(Fintype.card ι:ℝ)*(1/t^2) := by
    rw [Fintype.sum_option]; simp [pairedError,single]
  rw [none_row]
  have H := sum_le_sum (s:=univ) (fun i _ => row i)
  simp only [sum_const,card_univ,nsmul_eq_mul] at H
  linarith only [H,show (Fintype.card ι:ℝ)*(1/t^2)+(Fintype.card ι)*(1/t^2+(Fintype.card ι)*(2/t^2)) =
    2*((Fintype.card ι:ℝ)+1)*(Fintype.card ι)/t^2 by ring]

def diagonalLabels (a : Labels ι T P) (p : PrimeIndex T P) : PairLabel ι := (a p,a p)

/-- Arithmetic specialization of the marked-prime expansion. A label
records one coordinate or absence on each side. The common unmarked
core divides the left tuple coordinate by coordinate. -/
theorem labeled_euler_bound (S : Finset (PrimeIndex T P→PairLabel ι))
    (w : (PrimeIndex T P→PairLabel ι)→ℝ) {B : ℝ} (hB : 0≤B)
    (hw : ∀ a∈S,|w a|≤B)
    (hT : ∀ a∈S,∀ i,decode (fun p => (a p).1) i≤T)
    (hp : ∀ p : PrimeIndex T P, 3≤p.val)
    (v : PrimeIndex T P→PairLabel ι→ℝ) {C : ℝ}
    (hE : ∀ p : PrimeIndex T P, (∑ z, |v p z|) ≤ C/((p.val:ℝ)-1)^2) :
    let d := fun (p : PrimeIndex T P) z => pairedBase p z
    |(∑ a∈S,w a*∏ p,(d p (a p)+v p (a p))) - (∑ a∈S,w a*∏ p,d p (a p))| ≤
    B*(sieveMass P T)^Fintype.card ι *
      ((∏ p : PrimeIndex T P,(1+C/((p.val:ℝ)-1)^2))-1) := by
  classical
  intro d
  let L := (univ : Finset (Labels ι T P)).filter (fun a => ∀ i,decode a i≤T)
  let H := L.image diagonalLabels
  let u : PairLabel ι := (none,none)
  have pos (p : PrimeIndex T P) : 2≤(p.val:ℝ)-1 := by
    have h : (3:ℝ)≤p.val := by exact_mod_cast hp p
    linarith
  have hd (p : PrimeIndex T P) (z : PairLabel ι) : 0≤d p z := by
    dsimp [d,pairedBase,ordinaryLabel]; split_ifs <;> try positivity
    exact inv_nonneg.mpr (by linarith [pos p])
  have hu (p : PrimeIndex T P) : d p u=1 := by simp [d,u,pairedBase,ordinaryLabel]
  have core (s : Finset (PrimeIndex T P)) (a) (ha : a∈S) (hn : (∏ p∈univ\s,d p (a p))≠0) :
      keep u (univ\s) a∈H := by
    let b := keep (none : Option ι) (univ\s) (fun p => (a p).1)
    have sub (i : ι) : assigned b i ⊆ assigned (fun p => (a p).1) i := by
      intro z hz
      let p : PrimeIndex T P := ⟨z,assigned_good b i hz⟩
      have he := (mem_assigned b p i).mp hz
      apply (mem_assigned _ p i).mpr
      by_cases hp : p∈univ\s <;> simp_all [b,keep]
    refine mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩,?_⟩
    · have hh := prod_dvd_prod_of_subset (assigned b i) (assigned (fun p => (a p).1) i) id (sub i)
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (decode_factors (fun p => (a p).1) i).2.ne_zero) hh).trans (hT a ha i)
    · funext p
      by_cases h : p∈univ\s
      · have hn' := (prod_ne_zero_iff.mp hn) p h
        have he : (a p).1=(a p).2 := by by_contra H; exact hn' (if_neg H)
        simp only [b,keep,diagonalLabels,if_pos h]
        exact Prod.ext rfl he
      · simp only [b,keep,diagonalLabels,u,if_neg h]
  have sumH : (∑ a∈H,∏ p,d p (a p)) ≤ (sieveMass P T)^Fintype.card ι := by
    have inj : Function.Injective (diagonalLabels (ι:=ι) (T:=T) (P:=P)) :=
      fun a b he => funext fun p => congrArg Prod.fst (congrFun he p)
    unfold H; rw [sum_image inj.injOn]
    simpa only [d,pairedBase,diagonalLabels,if_true] using
      ordinary_core_bound L (fun a ha i => decode_atom a i ((mem_filter.mp ha).2 i))
  have prodE := Finset.prod_le_prod (s:=univ)
    (fun (p : PrimeIndex T P) _ => add_nonneg zero_le_one (sum_nonneg (fun _ _ => abs_nonneg _)))
    (fun p _ => add_le_add_right (hE p) 1)
  have Epos : 1≤∏ p : PrimeIndex T P, (1+∑ z : PairLabel ι, |v p z|) :=
    Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _)))
  apply (marked_product_bound u S H d v hd hu w hB hw core).trans
  apply mul_le_mul (mul_le_mul_of_nonneg_left sumH hB) (sub_le_sub_right prodE 1) (sub_nonneg.mpr Epos)
  exact mul_nonneg hB (pow_nonneg (sum_nonneg fun _ _ => by positivity) _)

theorem labeled_euler (S : Finset (PrimeIndex T P→PairLabel ι))
    (w : (PrimeIndex T P→PairLabel ι)→ℝ) {B : ℝ} (hB : 0≤B)
    (hw : ∀ a∈S,|w a|≤B)
    (hT : ∀ a∈S,∀ i,decode (fun p => (a p).1) i≤T)
    (hp : ∀ p : PrimeIndex T P, 3≤p.val) :
    let d := fun (p : PrimeIndex T P) z => pairedBase p z
    let v := fun (p : PrimeIndex T P) z => pairedError ((p.val:ℝ)-1) z
    |(∑ a∈S,w a*∏ p,(d p (a p)+v p (a p))) - (∑ a∈S,w a*∏ p,d p (a p))| ≤
    B*(sieveMass P T)^Fintype.card ι *
      ((∏ p : PrimeIndex T P,(1+2*((Fintype.card ι:ℝ)+1)*(Fintype.card ι)/((p.val:ℝ)-1)^2))-1) := by
  apply labeled_euler_bound S w hB hw hT hp
  intro p
  apply error_mass
  have h : (3:ℝ)≤p.val := by exact_mod_cast hp p
  linarith

end
end Erdos287GapTheory.AffineSieve.PrimeConditioned
