import Erdos287.Scheme12AuxRows

/-! Realization of the signed principal form as a nonnegative expectation
under the single-root sieve law. -/
namespace Erdos287.Scheme12LocalIdentity
open Finset Erdos287GapTheory.AffineSieve LocalModel Scheme11Grouped Scheme12AuxRows
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P T X r u : ℕ} {R : ℝ} {i j : ι} {d e : ι → ℕ}

private theorem coeff_supported (hn : Scheme11SelbergAux.coeff P R r ≠ 0)
    (hr : r ∈ Icc 1 ⌊R⌋₊) (hR : ⌊R⌋₊ ≤ X) :
    (fun _ : Unit => r) ∈ support X P := by
  have ex : ∃ a ∈ sieveAtoms P R, r ∣ a := by
    by_contra! h
    have emp : (sieveAtoms P R).filter (r ∣ ·) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun a ha => h a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    exact hn (by simp [Scheme11SelbergAux.coeff,emp])
  obtain ⟨a,ha,h⟩ := ex
  obtain ⟨_,sq,cp⟩ := mem_filter.mp ha
  have b := (mem_Icc.mp hr).2.trans hR
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => mem_Icc.mpr ⟨(mem_Icc.mp hr).1,b⟩,?_⟩
  simpa using And.intro b (And.intro ((cp.of_dvd_right h).symm) (sq.squarefree_of_dvd h))

private def mix (d e : ι → ℕ) (j : ι) (t : ℕ) (a : ι) :=
  lcms d e a * if a = j then t else 1

private theorem mixed_density (roots : Roots ι X P) (inj : ∀ p, Function.Injective (roots p))
    (ne : i ≠ j) (hT : T ≤ X) (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j)
    {t : ℕ} (fac : Squarefree t ∧ t.primeFactors ⊆ goodPrimes P X) :
    joint (mix d e j t) roots (sifted roots i) = density d e P t := by
  obtain ⟨d₀,d₁,d₂⟩ := mem_filter.mp hd
  obtain ⟨e₀,e₁,e₂⟩ := mem_filter.mp he
  let h := mix d e j t
  have hi : h i = 1 := by simp [h,mix,ne,lcms,d₁,e₁]
  have hj : h j = t := by simp [h,mix,lcms,d₂,e₂]
  have hx (x : ι) (n : x ≠ j) : h x = lcms d e x := by simp [h,mix,n]
  have hdv (x : ι) : lcms d e x ∣ h x := dvd_mul_right _ _
  have ff (x : ι) : Squarefree (h x) ∧ (h x).primeFactors ⊆ goodPrimes P X := by
    by_cases n : x = j
    · rw [n,hj]; exact fac
    rw [hx x n]
    obtain ⟨sf,sub⟩ := lcm_factors d₀ e₀ x
    refine ⟨sf,fun p hp => ?_⟩
    obtain ⟨b,c⟩ := mem_filter.mp (sub hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp b).1,(mem_Icc.mp b).2.trans hT⟩,c⟩
  have iff : compatible h ↔ allowed d e P t := by
    constructor
    · intro a
      refine ⟨fun x y n => ((a n).of_dvd_left (hdv x)).of_dvd_right (hdv y),?_,?_⟩
      · exact Nat.coprime_of_dvd fun p hp ht hpP =>
          (hp.dvd_iff_not_coprime.mp hpP) ((mem_filter.mp
            (fac.2 (Nat.mem_primeFactors.mpr ⟨hp,ht,fac.1.ne_zero⟩))).2.2).symm
      · apply Nat.coprime_prod_right_iff.mpr
        intro x _
        change t.Coprime (lcms d e x)
        by_cases n : j = x
        · simp [← n,lcms,d₂,e₂]
        rw [← hj]
        exact (a n).of_dvd_right (hdv x)
    · intro a x y n
      have b (z : ι) : t.Coprime (lcms d e z) :=
        Nat.coprime_prod_right_iff.mp a.2.2 z (mem_univ z)
      by_cases nx : x = j
      · subst x; rw [hj,hx y n.symm]; exact b y
      rw [hx x nx]
      by_cases ny : y = j
      · rw [ny,hj]; exact (b x).symm
      rw [hx y ny]; exact a.1 n
  change joint h _ _ = _
  unfold density
  by_cases ok : allowed d e P t
  · have size (p : PrimeIndex X P) : (sifted roots i p).card=p.val-1 := by simp [sifted,ZMod.card]
    have alive (p : PrimeIndex X P) : (sifted roots i p).Nonempty := by
      rw [← card_pos,size]; exact Nat.sub_pos_of_lt (mem_filter.mp p.property).2.1.one_lt
    have keep (p : PrimeIndex X P) (x : ι) (dv : p.val ∣ h x) : roots p x ∈ sifted roots i p := by
      apply mem_erase.mpr
      refine ⟨fun eq => ?_,mem_univ _⟩
      rw [inj p eq,hi] at dv
      exact (mem_filter.mp p.property).2.1.not_dvd_one dv
    have prod : (∏ x, (h x).totient) = (jointMod (d,e)).totient * t.totient := by
      have eq (x : ι) : (h x).totient = (lcms d e x).totient * if x = j then t.totient else 1 := by
        by_cases n : x = j
        · simp [n,hj,lcms,d₂,e₂]
        simp [hx x n,n]
      simp_rw [eq]
      rw [prod_mul_distrib,(modulus_specs (v:=(d,e)) d₀ e₀ ok.1).2.2.2]
      simp
    rw [if_pos ok,joint_compatible _ roots _ (iff.mpr ok) alive keep,
      one_div,← Nat.cast_mul,← prod,Nat.cast_prod,← prod_inv_distrib]
    apply prod_congr rfl; intro x _
    simp_rw [size]
    rw [product_factors _ (ff x).1 (ff x).2 (fun p => ((p-1:ℕ):ℝ)⁻¹),
      prod_inv_distrib,← Nat.cast_prod]
    congr 1
    rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree (ff x).1,
      Nat.div_self (Nat.pos_of_ne_zero (ff x).1.ne_zero),one_mul]
  · rw [if_neg ok]
    exact joint_collision _ _ _ inj (fun x => (ff x).2) (fun x => (ff x).1.ne_zero) (mt iff.mp ok)

def auxAt (roots : Roots ι X P) (j : ι) (r : ℕ) (x : Sample X P) :=
  ∀ p : PrimeIndex X P, p.val ∣ r → x p = roots p j

def markedAmp (roots : Roots ι X P) (l : (ι → ℕ) → ℝ) (i j : ι) (T : ℕ) (x : Sample X P) :=
  ∑ d ∈ marked T P i j, if DivAt roots d x then l d else 0

def auxAmp (roots : Roots ι X P) (j : ι) (R : ℝ) (x : Sample X P) :=
  ∑ r ∈ Icc 1 ⌊R⌋₊, if auxAt roots j r x then Scheme11SelbergAux.coeff P R r else 0

private theorem at_mix (roots : Roots ι X P) (x : Sample X P) :
    DivAt roots (mix d e j (Nat.lcm r u)) x ↔
      (DivAt roots d x ∧ DivAt roots e x) ∧ (auxAt roots j r x ∧ auxAt roots j u x) := by
  rw [← at_lcm]
  constructor
  · intro h
    have a (p : PrimeIndex X P) (dv : p.val ∣ Nat.lcm r u) : x p = roots p j :=
      h p j (by simp only [mix,if_true]; exact dv.trans (dvd_mul_left _ _))
    exact ⟨fun p i dv => h p i (dv.trans (dvd_mul_right _ _)),
      fun p dv => a p (dv.trans (Nat.dvd_lcm_left _ _)),
      fun p dv => a p (dv.trans (Nat.dvd_lcm_right _ _))⟩
  · rintro ⟨h,a,b⟩ p i dv
    have pr := (mem_filter.mp p.property).2.1
    rcases pr.dvd_mul.mp dv with k|k
    · exact h p i k
    by_cases n : i = j
    · subst i; rw [if_pos rfl] at k
      exact (pr.dvd_lcm.mp k).elim (a p) (b p)
    · rw [if_neg n] at k
      exact (pr.not_dvd_one k).elim

private theorem squ {α : Type*} (S : Finset α) (f : α → ℝ) : (∑ a ∈ S, f a)^2 = ∑ a ∈ S, ∑ b ∈ S, f a * f b := by rw [sq,sum_mul_sum]

set_option maxHeartbeats 1300000 in
theorem local_identity (roots : Roots ι X P) (inj : ∀ p, Function.Injective (roots p))
    (ne : i ≠ j) (hT : T ≤ X) (hR : ⌊R⌋₊ ≤ X) (l : (ι → ℕ) → ℝ) :
    modelMean (sifted roots i) (fun x => (markedAmp roots l i j T x)^2 *
      (auxAmp roots j R x)^2) = mainForm l i j P T R := by
  unfold modelMean markedAmp auxAmp mainForm quad
  simp_rw [squ,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun e he => ?_
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun u hu => ?_
  by_cases rn : Scheme11SelbergAux.coeff P R r = 0
  · simp [rn]
  by_cases un : Scheme11SelbergAux.coeff P R u = 0
  · simp [un]
  have fac := lcm_factors (coeff_supported rn hr hR) (coeff_supported un hu hR) ()
  rw [← mixed_density (t:=Nat.lcm r u) roots inj ne hT hd he fac]
  unfold joint modelMean
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [at_mix]
  by_cases a : DivAt roots d x <;> by_cases b : DivAt roots e x <;>
    by_cases c : auxAt roots j r x <;> by_cases f : auxAt roots j u x <;> simp [a,b,c,f]

theorem main_nonneg (roots : Roots ι X P) (inj : ∀ p, Function.Injective (roots p))
    (ne : i ≠ j) (hT : T ≤ X) (hR : ⌊R⌋₊ ≤ X) (l : (ι → ℕ) → ℝ) :
    0 ≤ mainForm l i j P T R := by
  rw [← local_identity roots inj ne hT hR l]
  unfold modelMean
  positivity

end
end Erdos287.Scheme12LocalIdentity
