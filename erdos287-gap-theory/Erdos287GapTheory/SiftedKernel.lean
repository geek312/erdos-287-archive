import Erdos287GapTheory.PrimeLabels

namespace Erdos287GapTheory.AffineSieve.PrimeConditioned
open Finset LocalModel
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}
abbrev Remaining (m : ι) := {i : ι // i≠m}

theorem projected_unit (m : ι) {u : ι→ℕ} (hu : u∈projected m T P) : u m=1 := by
  obtain ⟨r,_,rfl⟩ := mem_image.mp hu; simp [eraseSlot]

theorem prime_unique (m : ι) {u : ι→ℕ} (hu : u∈projected m T P) (p : PrimeIndex T P)
    {i j : Remaining m} (hi : p.val ∣ u i) (hj : p.val ∣ u j) : i=j := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
  simp only [eraseSlot,Function.update_of_ne i.property,Function.update_of_ne j.property] at hi hj
  by_contra hn
  have ne : i.val≠j.val := fun H => hn (Subtype.ext H)
  have hh := dvd_prod_of_mem r (mem_erase.mpr ⟨ne.symm,mem_univ _⟩ : j.val∈univ.erase i.val)
  have dv : r i * r j ∣ ∏ t,r t := by rw [← mul_prod_erase univ r (mem_univ i.val)]; exact mul_dvd_mul_left _ hh
  exact (Nat.not_coprime_of_dvd_of_dvd (mem_filter.mp p.property).2.1.one_lt hi hj)
    (Nat.coprime_of_squarefree_mul ((mem_filter.mp hr).2.2.2.squarefree_of_dvd dv))

def encode (m : ι) (u : ι→ℕ) (p : PrimeIndex T P) : Option (Remaining m) :=
  if h : ∃ i : Remaining m,p.val∣u i then some h.choose else none

theorem encode_some (m : ι) {u : ι→ℕ} (hu : u∈projected m T P) (p : PrimeIndex T P)
    (i : Remaining m) : encode m u p=some i ↔ p.val∣u i := by
  unfold encode; split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,fun hi => prime_unique m hu p h.choose_spec hi⟩
  · exact ⟨by simp,fun hi => False.elim (h ⟨i,hi⟩)⟩

theorem decode_encode (m : ι) {u : ι→ℕ} (hu : u∈projected m T P) (i : Remaining m) :
    decode (encode (T:=T) (P:=P) m u) i=u i := by
  obtain ⟨hs,sub⟩ := projected_factors m hu i
  have eq : assigned (encode (T:=T) (P:=P) m u) i=(u i).primeFactors := by
    ext p
    by_cases hp : p∈goodPrimes P T
    · let q : PrimeIndex T P := ⟨p,hp⟩
      rw [mem_assigned _ q,encode_some m hu q,Nat.mem_primeFactors]
      simp [(mem_filter.mp hp).2.1,hs.ne_zero,q]
    · exact ⟨fun h => False.elim (hp (assigned_good _ _ h)),fun h => False.elim (hp (sub h))⟩
  rw [decode,eq,Nat.prod_primeFactors_of_squarefree hs]

theorem encode_inj (m : ι) : Set.InjOn (encode (T:=T) (P:=P) m) (projected m T P) := by
  intro u hu v hv he; funext i
  by_cases hi : i=m
  · simp [hi,projected_unit m hu,projected_unit m hv]
  · let j : Remaining m := ⟨i,hi⟩
    have H := congrArg (fun a : Labels (Remaining m) T P => decode a j) he
    exact (decode_encode m hu j).symm.trans (H.trans (decode_encode m hv j))

def chi {p : PrimeIndex T P} (r x : Residues p) : ℝ :=
  1-(if x=r then (p.val:ℝ) else 0)

def sampled (roots : Roots ι T P) (m : ι) (p : PrimeIndex T P)
    (z : Option (Remaining m)) (x : Residues p) := match z with
  | none => 1
  | some i => chi (p:=p) (roots p i) x / ((p.val:ℝ)-1)

theorem localValue_encode (roots : Roots ι T P) (m : ι) {u : ι→ℕ} (hu : u∈projected m T P)
    (p : PrimeIndex T P) (x : Residues p) :
    localValue roots u p x = sampled roots m p (encode m u p) x := by
  have nm : ¬p.val∣u m := by rw [projected_unit m hu]; exact (mem_filter.mp p.property).2.1.not_dvd_one
  unfold localValue
  cases h : encode m u p with
  | none =>
    have no (i : ι) : ¬p.val∣u i := by
      by_cases hi : i=m
      · simpa only [hi] using nm
      · intro hh; simpa [h] using (encode_some m hu p ⟨i,hi⟩).mpr hh
    simp [no,sampled]
  | some j =>
    have yes := (encode_some m hu p j).mp h
    have no (i : ι) (hij : i≠j.val) : ¬p.val∣u i := by
      by_cases hi : i=m
      · simpa only [hi] using nm
      · intro H; exact hij (congrArg Subtype.val (prime_unique (i:=⟨i,hi⟩) (j:=j) m hu p H yes))
    rw [prod_eq_single j.val (fun i _ hij => if_neg (no i hij)) (by simp),if_pos yes]
    by_cases hx : x=roots p j <;> simp [sampled,chi,hx]

private theorem sifted_card (roots : Roots ι T P) (m : ι) (p : PrimeIndex T P) :
    ((sifted roots m p).card:ℝ)=(p.val:ℝ)-1 := by
  simp [sifted,ZMod.card,Nat.cast_sub (mem_filter.mp p.property).2.1.one_le]

private theorem chi_one (roots : Roots ι T P) (inj : ∀ p,Function.Injective (roots p))
    (m : ι) (i : Remaining m) (p : PrimeIndex T P) :
    (∑ x∈sifted roots m p,chi (p:=p) (roots p i) x) = -1 := by
  have hi : roots p i∈sifted roots m p := mem_erase.mpr ⟨fun h => i.property (inj p h),mem_univ _⟩
  simp [chi,sum_sub_distrib,hi,sifted_card]

private theorem chi_two (roots : Roots ι T P) (inj : ∀ p,Function.Injective (roots p))
    (m : ι) (i j : Remaining m) (p : PrimeIndex T P) :
    (∑ x∈sifted roots m p,chi (p:=p) (roots p i) x*chi (p:=p) (roots p j) x) =
      if i=j then (p.val:ℝ)*((p.val:ℝ)-1)-1 else -(p.val:ℝ)-1 := by
  let q := (p.val:ℝ)
  let a := roots p i
  let b := roots p j
  have hi (i : Remaining m) : roots p i∈sifted roots m p := mem_erase.mpr ⟨fun h => i.property (inj p h),mem_univ _⟩
  have expand (x : Residues p) : chi (p:=p) a x*chi (p:=p) b x =
      1-(if x=a then q else 0)-(if x=b then q else 0)+(if x=a then (if a=b then q^2 else 0) else 0) := by
    dsimp [chi,q]; split_ifs <;> simp_all <;> ring
  change (∑ x∈sifted roots m p,chi (p:=p) a x*chi (p:=p) b x) = _
  simp only [expand,sum_add_distrib,sum_sub_distrib]
  by_cases eq : i=j
  · subst j; simp [a,b,hi,q,sifted_card]; ring
  · have hn : a≠b := fun he => eq (Subtype.ext (inj p he))
    simp [a,b,hi,q,sifted_card,eq,show roots p i≠roots p j from hn]; ring

theorem sampled_gram (roots : Roots ι T P) (inj : ∀ p,Function.Injective (roots p)) (m : ι)
    (p : PrimeIndex T P) (a b : Option (Remaining m)) :
    (∑ x∈sifted roots m p,sampled roots m p a x*sampled roots m p b x)/((sifted roots m p).card:ℝ) =
      pairedBase p (a,b)+pairedError ((p.val:ℝ)-1) (a,b) := by
  let t := (p.val:ℝ)-1
  have ht : t≠0 := by
    have H : (2:ℝ)≤p.val := by exact_mod_cast (mem_filter.mp p.property).2.1.two_le
    dsimp [t]; linarith
  rw [sifted_card]
  cases a with
  | none =>
    cases b with
    | none => simp [sampled,pairedBase,pairedError,ordinaryLabel,sifted_card,show (p.val:ℝ)-1≠0 from ht]
    | some j =>
      simp only [sampled,one_mul,← Finset.sum_div,chi_one roots inj m j p]
      simp [pairedBase,pairedError]; field_simp [show (p.val:ℝ)-1≠0 from ht]
  | some i =>
    cases b with
    | none =>
      simp only [sampled,mul_one,← Finset.sum_div,chi_one roots inj m i p]
      simp [pairedBase,pairedError]; field_simp [show (p.val:ℝ)-1≠0 from ht]
    | some j =>
      simp only [sampled,div_mul_div_comm,← Finset.sum_div,chi_two roots inj m i j p]
      by_cases eq : i=j
      · subst j; simp [pairedBase,ordinaryLabel,pairedError]
        field_simp [show (p.val:ℝ)-1≠0 from ht]; ring
      · simp [pairedBase,ordinaryLabel,pairedError,eq]
        field_simp [show (p.val:ℝ)-1≠0 from ht]; ring

theorem gram_labels (roots : Roots ι T P) (inj : ∀ p,Function.Injective (roots p)) (m : ι)
    {u v : ι→ℕ} (hu : u∈projected m T P) (hv : v∈projected m T P) (p : PrimeIndex T P) :
    localGram roots m u v p = pairedBase p (encode m u p,encode m v p) +
      pairedError ((p.val:ℝ)-1) (encode m u p,encode m v p) := by
  unfold localGram; simp_rw [localValue_encode roots m hu,localValue_encode roots m hv]
  exact sampled_gram roots inj m p _ _
end
end Erdos287GapTheory.AffineSieve.PrimeConditioned
