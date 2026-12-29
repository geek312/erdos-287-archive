import Erdos287GapTheory.WeightTransform
import Erdos287GapTheory.GcdGrid

namespace Erdos287GapTheory.AffineSieve.LocalModel
open Finset
open scoped Classical
noncomputable section

abbrev PrimeIndex (T P : ℕ) := ↥(goodPrimes P T)
instance {T P : ℕ} (p : PrimeIndex T P) : NeZero p.val :=
  ⟨(mem_filter.mp p.property).2.1.ne_zero⟩
abbrev Residues {T P : ℕ} (p : PrimeIndex T P) := ZMod p.val
abbrev Sample (T P : ℕ) := (p : PrimeIndex T P) → Residues p

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}
abbrev Roots (ι : Type*) (T P : ℕ) := (p : PrimeIndex T P) → ι → Residues p
def DivAt (roots : Roots ι T P) (h : ι→ℕ) (x : Sample T P) :=
  ∀ p i, p.val ∣ h i → x p = roots p i

def compatible (h : ι→ℕ) := Pairwise fun i j => (h i).Coprime (h j)

def modelMean (s : (p : PrimeIndex T P) → Finset (Residues p)) (f : Sample T P → ℝ) :=
  (∑ x∈Fintype.piFinset s, f x) / ∏ p, ((s p).card:ℝ)

def joint (h : ι→ℕ) (roots : Roots ι T P)
    (s : (p : PrimeIndex T P) → Finset (Residues p)) :=
  modelMean s (fun x => if DivAt roots h x then (1:ℝ) else 0)

theorem supported_factors {r : ι→ℕ} (hr : r∈support T P) (i : ι) :
    Squarefree (r i) ∧ (r i).primeFactors ⊆ goodPrimes P T := by
  obtain ⟨hi,_,hc,hs⟩ := mem_filter.mp hr
  have hd := dvd_prod_of_mem r (mem_univ i)
  have hb := mem_Icc.mp (Fintype.mem_piFinset.mp hi i)
  refine ⟨hs.squarefree_of_dvd hd,fun p h => ?_⟩
  obtain ⟨hp,hpr,_⟩ := Nat.mem_primeFactors.mp h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hb.1 hpr).trans hb.2⟩,
    hp,hc.symm.of_dvd_right (hpr.trans hd)⟩

def lcms (d e : ι→ℕ) (i : ι) := Nat.lcm (d i) (e i)

theorem lcm_factors {d e : ι→ℕ} (hd : d∈support T P) (he : e∈support T P) (i : ι) :
    Squarefree (lcms d e i) ∧ (lcms d e i).primeFactors ⊆ goodPrimes P T := by
  obtain ⟨hs,hs'⟩ := supported_factors hd i
  obtain ⟨ht,ht'⟩ := supported_factors he i
  let Q := goodPrimes P T
  let M := ∏ p∈Q,p
  have hM : Squarefree M := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hn
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hn)
    · exact fun p hp => (mem_filter.mp hp).2.1.squarefree
  have dv (n : ℕ) (hn : Squarefree n) (h : n.primeFactors ⊆ Q) : n ∣ M := by
    simpa only [id_eq,Nat.prod_primeFactors_of_squarefree hn,M] using prod_dvd_prod_of_subset _ _ id h
  refine ⟨hM.squarefree_of_dvd (Nat.lcm_dvd (dv _ hs hs') (dv _ ht ht')),fun p hp => ?_⟩
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  rcases hpr.dvd_lcm.mp hpd with h|h
  · exact hs' (Nat.mem_primeFactors.mpr ⟨hpr,h,hs.ne_zero⟩)
  · exact ht' (Nat.mem_primeFactors.mpr ⟨hpr,h,ht.ne_zero⟩)

theorem joint_product (h : ι→ℕ) (roots : Roots ι T P) (s) :
    joint h roots s = ∏ p : PrimeIndex T P,
      (∑ x∈s p, if ∀ i, p.val ∣ h i → x=roots p i then (1:ℝ) else 0) / ((s p).card:ℝ) := by
  classical
  unfold joint modelMean
  rw [prod_div_distrib,Finset.prod_univ_sum]
  congr 1
  apply sum_congr rfl; intro x _
  simp only [Fintype.prod_ite_zero,prod_const_one,DivAt]
  congr 1

theorem joint_compatible (h : ι→ℕ) (roots : Roots ι T P) (s)
    (hc : compatible h) (hn : ∀ p, (s p).Nonempty)
    (ha : ∀ p i, p.val ∣ h i → roots p i ∈ s p) :
    joint h roots s =
      ∏ i, ∏ p : PrimeIndex T P, if p.val ∣ h i then ((s p).card:ℝ)⁻¹ else 1 := by
  classical
  rw [joint_product,prod_comm]
  apply prod_congr rfl; intro p _
  by_cases hex : ∃ i, p.val ∣ h i
  · obtain ⟨j,hj⟩ := hex
    have uniq (i : ι) (hi : p.val ∣ h i) : i=j := by
      by_contra hne
      exact (Nat.not_coprime_of_dvd_of_dvd (mem_filter.mp p.property).2.1.one_lt hi hj) (hc hne)
    have test (x : Residues p) : (∀ i, p.val ∣ h i → x=roots p i) ↔ x=roots p j :=
      ⟨fun H => H j hj,fun H i hi => uniq i hi ▸ H⟩
    simp_rw [test]
    rw [Finset.prod_eq_single j (fun i _ hij => if_neg (fun hi => hij (uniq i hi))) (by simp)]
    simp [hj,ha p j hj]
  · have H (i : ι) : ¬p.val ∣ h i := fun hi => hex ⟨i,hi⟩
    simp [H,(hn p).card_ne_zero]

theorem joint_impossible (h : ι→ℕ) (roots : Roots ι T P) (s)
    (H : ∀ x∈Fintype.piFinset s, ¬DivAt roots h x) : joint h roots s=0 := by
  unfold joint modelMean
  rw [sum_eq_zero (fun x hx => if_neg (H x hx)),zero_div]

theorem joint_collision (h : ι→ℕ) (roots : Roots ι T P) (s)
    (hi : ∀ p, Function.Injective (roots p))
    (hs : ∀ i, (h i).primeFactors ⊆ goodPrimes P T) (hz : ∀ i, h i≠0)
    (hc : ¬compatible h) : joint h roots s=0 := by
  apply joint_impossible
  intro x _ hx
  change ¬∀ i j, i≠j → (h i).Coprime (h j) at hc
  push Not at hc
  obtain ⟨i,j,hij,hc⟩ := hc
  obtain ⟨p,hp,hu,hv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  let a : PrimeIndex T P := ⟨p,hs i (Nat.mem_primeFactors.mpr ⟨hp,hu,hz i⟩)⟩
  exact hij (hi a ((hx a i hu).symm.trans (hx a j hv)))

theorem product_factors (n : ℕ) (hs : Squarefree n) (sub : n.primeFactors ⊆ goodPrimes P T)
    (f : ℕ → ℝ) :
    (∏ p : PrimeIndex T P, if p.val ∣ n then f p.val else 1) = ∏ p∈n.primeFactors,f p := by
  rw [Finset.prod_coe_sort (goodPrimes P T) (fun p => if p∣n then f p else 1),← Finset.prod_filter]
  apply prod_congr _ (fun _ _ => rfl)
  ext p; simp only [mem_filter]
  exact ⟨fun h => Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h.1).2.1,h.2,hs.ne_zero⟩,
    fun h => ⟨sub h,(Nat.mem_primeFactors.mp h).2.1⟩⟩

def full (p : PrimeIndex T P) : Finset (Residues p) := univ
def sifted (roots : Roots ι T P) (m : ι) (p : PrimeIndex T P) : Finset (Residues p) :=
  univ.erase (roots p m)

theorem full_density {d e : ι→ℕ} (hd : d∈support T P) (he : e∈support T P)
    (roots : Roots ι T P) (hi : ∀ p, Function.Injective (roots p)) :
    joint (lcms d e) roots full = if compatible (lcms d e) then
      (∏ i, (lcms d e i:ℝ))⁻¹ else 0 := by
  classical
  have h := lcm_factors hd he
  by_cases hc : compatible (lcms d e)
  · rw [if_pos hc,joint_compatible _ roots full hc (fun _ => univ_nonempty) (fun _ _ _ => mem_univ _),← prod_inv_distrib]
    apply prod_congr rfl; intro i _
    simp only [full,card_univ,ZMod.card]
    rw [product_factors _ (h i).1 (h i).2 (fun p => (p:ℝ)⁻¹),prod_inv_distrib,← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (h i).1]
  · rw [if_neg hc]; exact joint_collision _ _ _ hi (fun i => (h i).2) (fun i => (h i).1.ne_zero) hc

theorem omit_density {d e : ι→ℕ} (hd : d∈support T P) (he : e∈support T P)
    (roots : Roots ι T P) (hi : ∀ p, Function.Injective (roots p)) (m : ι) :
    joint (lcms d e) roots (sifted roots m) =
      if compatible (lcms d e) ∧ d m=1 ∧ e m=1 then (∏ i, ((lcms d e i).totient:ℝ))⁻¹ else 0 := by
  classical
  let h := lcms d e
  have fac := lcm_factors hd he
  have size (p : PrimeIndex T P) : (sifted roots m p).card=p.val-1 := by simp [sifted,ZMod.card]
  have nonempty (p : PrimeIndex T P) : (sifted roots m p).Nonempty := by
    rw [← card_pos,size]; have := (mem_filter.mp p.property).2.1.two_le; omega
  by_cases hc : compatible h
  · by_cases hm : h m=1
    · have ha : d m=1 ∧ e m=1 := ⟨Nat.dvd_one.mp (show d m ∣ 1 by rw [← hm]; exact Nat.dvd_lcm_left _ _),
          Nat.dvd_one.mp (show e m ∣ 1 by rw [← hm]; exact Nat.dvd_lcm_right _ _)⟩
      rw [if_pos ⟨hc,ha⟩,joint_compatible _ roots (sifted roots m) hc nonempty,← prod_inv_distrib]
      · apply prod_congr rfl; intro i _
        simp_rw [size]
        rw [product_factors _ (fac i).1 (fac i).2 (fun p => ((p-1:ℕ):ℝ)⁻¹),prod_inv_distrib,← Nat.cast_prod]
        congr 2
        rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree (fac i).1,
          Nat.div_self (Nat.pos_of_ne_zero (fac i).1.ne_zero),one_mul]
      · intro p i hpi
        apply mem_erase.mpr; refine ⟨fun heq => ?_,mem_univ _⟩
        have eq := hi p heq
        subst i
        change p.val ∣ h m at hpi
        rw [hm] at hpi
        exact (mem_filter.mp p.property).2.1.not_dvd_one hpi
    · rw [if_neg (fun H => hm (by simp [h,lcms,H.2.1,H.2.2]))]
      apply joint_impossible; intro x hx hh
      obtain ⟨p,hp,hpdiv⟩ := Nat.exists_prime_and_dvd hm
      let a : PrimeIndex T P := ⟨p,(fac m).2 (Nat.mem_primeFactors.mpr ⟨hp,hpdiv,(fac m).1.ne_zero⟩)⟩
      exact (mem_erase.mp (Fintype.mem_piFinset.mp hx a)).1 (hh a m hpdiv)
  · rw [if_neg (fun H => hc H.1)]
    exact joint_collision _ _ _ hi (fun i => (fac i).2) (fun i => (fac i).1.ne_zero) hc

/-- Both the ordinary and the sifted algebraic forms use this expansion.
The sole averaging domain is the finite product of local sample sets. -/
def amplitude (roots : Roots ι T P) (l : (ι→ℕ)→ℝ) (x : Sample T P) :=
  ∑ d∈support T P, if DivAt roots d x then l d else 0

theorem at_lcm (roots : Roots ι T P) (x : Sample T P) (d e : ι→ℕ) :
    DivAt roots (lcms d e) x ↔ DivAt roots d x ∧ DivAt roots e x := by
  constructor
  · intro H
    exact ⟨fun p i hi => H p i (hi.trans (Nat.dvd_lcm_left _ _)),
      fun p i hi => H p i (hi.trans (Nat.dvd_lcm_right _ _))⟩
  · rintro ⟨H,K⟩ p i hi
    rcases (mem_filter.mp p.property).2.1.dvd_lcm.mp hi with hi|hi
    · exact H p i hi
    · exact K p i hi

def algebraic (l : (ι→ℕ)→ℝ) (density : (ι→ℕ)→(ι→ℕ)→ℝ) (T P : ℕ) :=
  ∑ d∈support T P, ∑ e∈support T P, (l d*l e)*density d e

theorem model_square (roots : Roots ι T P) (l : (ι→ℕ)→ℝ) (s) :
    modelMean s (fun x => (amplitude roots l x)^2) =
    algebraic l (fun d e => joint (lcms d e) roots s) T P := by
  classical
  let box := Fintype.piFinset s
  let D := support (ι:=ι) T P
  let v := fun (x : Sample T P) d => if DivAt roots d x then l d else 0
  have point (x : Sample T P) (d e : ι→ℕ) :
      v x d*v x e = (l d*l e)*(if DivAt roots (lcms d e) x then (1:ℝ) else 0) := by
    simp only [v,at_lcm]; split_ifs <;> simp_all
  unfold modelMean amplitude algebraic joint
  simp_rw [pow_two,sum_mul,mul_sum]
  change (∑ x∈box, ∑ d∈D, ∑ e∈D, v x d*v x e) / _ = _
  simp_rw [point]
  rw [sum_comm]
  simp_rw [Finset.sum_div]
  apply sum_congr rfl; intro d _
  rw [sum_comm]
  apply sum_congr rfl; intro e _
  rw [← Finset.sum_div,← Finset.mul_sum]; unfold modelMean; ring

def ordinaryKernel (d e : ι→ℕ) : ℝ :=
  if compatible (lcms d e) then (∏ i, (lcms d e i:ℝ))⁻¹ else 0
def primeKernel (m : ι) (d e : ι→ℕ) : ℝ :=
  if compatible (lcms d e) ∧ d m=1 ∧ e m=1 then (∏ i, ((lcms d e i).totient:ℝ))⁻¹ else 0

theorem full_model (roots : Roots ι T P) (hi : ∀ p, Function.Injective (roots p))
    (y : (ι→ℕ)→ℝ) :
    modelMean full (fun x => (amplitude roots (coefficients T P y) x)^2) =
    algebraic (coefficients T P y) ordinaryKernel T P := by
  rw [model_square]
  exact sum_congr rfl fun d hd => sum_congr rfl fun e he =>
    congrArg (_ * ·) (full_density hd he roots hi)

theorem prime_model (roots : Roots ι T P) (hi : ∀ p, Function.Injective (roots p))
    (m : ι) (y : (ι→ℕ)→ℝ) :
    modelMean (sifted roots m) (fun x => (amplitude roots (coefficients T P y) x)^2) =
    algebraic (coefficients T P y) (primeKernel m) T P := by
  rw [model_square]
  exact sum_congr rfl fun d hd => sum_congr rfl fun e he =>
    congrArg (_ * ·) (omit_density hd he roots hi m)

/-- A product-space sample admits a representative for evaluating the
finite weight identity. No interval counts are made at this modulus. -/
theorem sample_rep (x : Sample T P) : ∃ n : ℕ, ∀ p : PrimeIndex T P, (n : Residues p)=x p := by
  classical
  let q := fun p : PrimeIndex T P => p.val
  have hp (p : PrimeIndex T P) := (mem_filter.mp p.property).2.1
  have hc : Pairwise fun p r => (q p).Coprime (q r) := fun p r hn =>
    (Nat.coprime_primes (hp p) (hp r)).mpr (fun h => hn (Subtype.ext h))
  have hn : 0 < ∏ p,q p := prod_pos fun p _ => (hp p).pos
  letI : NeZero (∏ p,q p) := ⟨hn.ne'⟩
  let E := ZMod.prodEquivPi q hc
  let a := E.symm x
  refine ⟨a.val,fun p => ?_⟩
  calc
    _ = E (a.val : ZMod (∏ p,q p)) p := by rw [map_natCast]; rfl
    _ = x p := by rw [ZMod.natCast_zmod_val]; exact congrFun (E.apply_symm_apply x) p

def RootLaw (A : ι→ℕ) (roots : Roots ι T P) :=
  ∀ p i (u : Residues p), u=roots p i ↔ (A i:Residues p)*u+1=0

theorem represented_divisors (A : ι→ℕ) (roots : Roots ι T P) (law : RootLaw A roots)
    (x : Sample T P) (n : ℕ) (rep : ∀ p, (n : Residues p)=x p)
    {d : ι→ℕ} (hd : d∈support T P) :
    DivAt roots d x ↔ ∀ i, d i∣form A i n := by
  have hp (p : PrimeIndex T P) (i : ι) : x p=roots p i ↔ p.val∣form A i n := by
    rw [law,← rep,← ZMod.natCast_eq_zero_iff]; simp [form]
  constructor
  · intro H i
    obtain ⟨hs,hsub⟩ := supported_factors hd i
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    apply (Nat.prod_primeFactors_dvd_iff (by simp [form])).mpr
    intro p h
    let a : PrimeIndex T P := ⟨p,hsub h⟩
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp h).1,
      (hp a i).mp (H a i (Nat.mem_primeFactors.mp h).2.1),by simp [form]⟩
  · intro H p i h; exact (hp p i).mpr (h.trans (H i))

def centeredData (roots : Roots ι T P) (r : ι→ℕ) (x : Sample T P) (i : ι) : ℝ :=
  ∏ p : PrimeIndex T P, if p.val∣r i ∧ x p=roots p i then 1-(p.val:ℝ) else 1

def Z (roots : Roots ι T P) (y : (ι→ℕ)→ℝ) (x : Sample T P) : ℝ :=
  ∑ r∈support T P, (y r/∏ i, ((r i).totient:ℝ))*∏ i, centeredData roots r x i

theorem pointwise_Z (A : ι→ℕ) (roots : Roots ι T P) (law : RootLaw A roots)
    (y : (ι→ℕ)→ℝ) (x : Sample T P) :
    amplitude roots (coefficients T P y) x ^ 2 = Z roots y x ^ 2 := by
  obtain ⟨n,rep⟩ := sample_rep x
  have ha : amplitude roots (coefficients T P y) x ^ 2 =
      weight A (support T P) (coefficients T P y) n := by
    unfold amplitude weight; congr 1; apply sum_congr rfl; intro d hd
    simp only [represented_divisors A roots law x n rep hd]
  rw [ha,weight_transform]
  congr 1; apply sum_congr rfl; intro r hr; congr 1
  apply prod_congr rfl; intro i _
  obtain ⟨hs,hsub⟩ := supported_factors hr i
  have hv := Nat.gcd_dvd_left (r i) (form A i n)
  have hsq := hs.squarefree_of_dvd hv
  rw [← product_factors _ hsq ((Nat.primeFactors_mono hv hs.ne_zero).trans hsub) (fun p => 1-(p:ℝ))]
  apply prod_congr rfl; intro p _
  have eq : x p=roots p i ↔ p.val∣form A i n := by
    rw [law,← rep,← ZMod.natCast_eq_zero_iff]; simp [form]
  simp [centeredData,Nat.dvd_gcd_iff,eq]

theorem tree_roots {q : ℕ→ℕ} {k W D₀ T : ℕ} (hW : W≠0)
    (hdiv : Constellation.lcmSet (Constellation.D q k)∣W) :
    ∃ roots : Roots (Constellation.D q k) T (preMod W D₀),
      RootLaw (fun i : Constellation.D q k => W/i.val) roots ∧ ∀ p, Function.Injective (roots p) := by
  let A := fun i : Constellation.D q k => W/i.val
  have cop (p : PrimeIndex T (preMod W D₀)) (i : Constellation.D q k) : (A i).Coprime p.val := by
    have hp := (mem_filter.mp p.property).2
    apply Nat.Coprime.symm
    apply hp.1.coprime_iff_not_dvd.mpr
    intro hh
    have hd := Nat.div_dvd_of_dvd ((Constellation.member_dvd i.property).trans hdiv)
    exact (hp.1.dvd_iff_not_coprime.mp (prime_dvd_preMod hp.1 hW (Or.inl (hh.trans hd)))) hp.2.symm
  choose roots hr hu using fun p i => show ∃ z, _ ∧ ∀ u, _ → u=z from affine_root (cop p i)
  have law : RootLaw A roots := fun p i u => ⟨fun he => he ▸ hr p i,hu p i u⟩
  refine ⟨roots,law,fun p i j eq => ?_⟩
  by_contra hn
  let n := (roots p i).val
  have pair := constellation_moduli hdiv (fun t => form A t n) n (fun _ => dvd_rfl)
  have hit (t : Constellation.D q k) (ht : roots p i=roots p t) : p.val∣form A t n := by
    rw [← ZMod.natCast_eq_zero_iff]; simpa [form,n] using (law p t _).mp ht
  exact (Nat.not_coprime_of_dvd_of_dvd (mem_filter.mp p.property).2.1.one_lt (hit i rfl) (hit j eq)) (pair hn)


/-- On the actual constellation both algebraic principal forms are
expectations of the same transformed weight under the two local laws. -/
theorem tree_models {q : ℕ→ℕ} {k W D₀ T : ℕ} (hW : W≠0)
    (hdiv : Constellation.lcmSet (Constellation.D q k)∣W)
    (y : (Constellation.D q k→ℕ)→ℝ) :
    let P := preMod W D₀
    ∃ roots : Roots (Constellation.D q k) T P,
      RootLaw (fun i : Constellation.D q k => W/i.val) roots ∧
      (∀ p, Function.Injective (roots p)) ∧
      modelMean full (fun x => Z roots y x ^ 2) =
        algebraic (coefficients T P y) ordinaryKernel T P ∧
      ∀ m, modelMean (sifted roots m) (fun x => Z roots y x ^ 2) =
        algebraic (coefficients T P y) (primeKernel m) T P := by
  intro P
  obtain ⟨roots,law,inj⟩ := tree_roots (T:=T) (D₀:=D₀) hW hdiv
  have he := funext (pointwise_Z _ roots law y)
  exact ⟨roots,law,inj,he ▸ full_model roots inj y,fun m => he ▸ prime_model roots inj m y⟩

end
end Erdos287GapTheory.AffineSieve.LocalModel
