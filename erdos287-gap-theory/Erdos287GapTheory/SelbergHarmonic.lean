import Erdos287GapTheory.PeriodicHarmonic

namespace Erdos287GapTheory.AffineSieve
open Finset

noncomputable def localFactor (p n : ℕ) : ℝ :=
  if p*p ∣ n then 0 else if p ∣ n then p/((p:ℝ)-1) else 1

noncomputable def partialWeight (P : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  (if P.Coprime n then (n:ℝ)⁻¹ else 0) * ∏ p ∈ S, localFactor p n

noncomputable def cutMass (w : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊y⌋₊, w n
noncomputable def correction (p : ℕ) : ℝ := 1/((p:ℝ)*(p-1))

private theorem unaffected {P p : ℕ} (hp : p.Prime) (hP : P.Coprime p)
    {S : Finset ℕ} (hS : ∀ l∈S, l.Prime) (hout : p∉S) (n : ℕ) :
    partialWeight P S (p*n) = partialWeight P S n / p := by
  have fact (l : ℕ) (hl : l ∈ S) : localFactor l (p*n) = localFactor l n := by
    have co : l.Coprime p := (Nat.coprime_primes (hS l hl) hp).mpr (fun he => hout (he ▸ hl))
    have co2 : (l*l).Coprime p := co.mul_left co
    have a : (l ∣ p*n) ↔ l ∣ n := ⟨co.dvd_of_dvd_mul_left,fun h => h.trans (dvd_mul_left _ _)⟩
    have b : (l*l ∣ p*n) ↔ l*l ∣ n := ⟨co2.dvd_of_dvd_mul_left,fun h => h.trans (dvd_mul_left _ _)⟩
    simp [localFactor,a,b]
  have eqprod := Finset.prod_congr (s₁ := S) rfl fact
  unfold partialWeight
  rw [eqprod]
  by_cases hn : P.Coprime n
  · rw [if_pos (hP.mul_right hn),if_pos hn]
    push_cast
    simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  · have hc : ¬P.Coprime (p*n) := fun h => hn (h.of_dvd_right (dvd_mul_left n p))
    rw [if_neg hc,if_neg hn]; simp

private theorem insert_weight {P p : ℕ} (hp : p.Prime) (hP : P.Coprime p)
    {S : Finset ℕ} (hS : ∀ l∈S, l.Prime) (hout : p∉S) (n : ℕ) :
    partialWeight P (insert p S) n = partialWeight P S n +
      correction p*((if p ∣ n then partialWeight P S (n/p) else 0) -
      (if p*p ∣ n then partialWeight P S (n/(p*p)) else 0)) := by
  have ins : partialWeight P (insert p S) n = partialWeight P S n * localFactor p n := by
    simp [partialWeight,prod_insert hout]; ring
  rw [ins]
  have p' : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hnz : (p:ℝ) ≠ 0 := by linarith
  have hnz' : (p:ℝ)-1 ≠ 0 := by linarith
  by_cases hp2 : p*p ∣ n
  · have hpn : p ∣ n := (dvd_mul_right p p).trans hp2
    simp only [localFactor,if_pos hp2,if_pos hpn,mul_zero]
    let v := n/(p*p)
    have hv : p*(p*v)=n := by rw [← mul_assoc,Nat.mul_div_cancel' hp2]
    have hv' : n/p=p*v := by rw [← hv,Nat.mul_div_right _ hp.pos]
    change 0 = partialWeight P S n+correction p*(partialWeight P S (n/p)-partialWeight P S v)
    rw [hv',← hv,unaffected hp hP hS hout,unaffected hp hP hS hout]
    unfold correction
    field_simp [hnz,hnz']
    ring
  · by_cases hpn : p ∣ n
    · simp only [localFactor,if_neg hp2,if_pos hpn,sub_zero]
      have hbase : partialWeight P S n = partialWeight P S (n/p)/p := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpn]
        exact unaffected hp hP hS hout _
      rw [hbase]
      unfold correction
      field_simp [hnz,hnz']
      ring
    · simp [localFactor,hp2,hpn]

private theorem mass_dilation (w : ℕ → ℝ) (y : ℝ) {p : ℕ} (hp : 0<p) :
    (∑ n ∈ Icc 1 ⌊y⌋₊, if p ∣ n then w (n/p) else 0) = cutMass w (y/p) := by
  classical
  rw [← sum_filter,cutMass,Nat.floor_div_natCast]
  have he : ((Icc 1 ⌊y⌋₊).filter (p ∣ ·)) = (Icc 1 (⌊y⌋₊/p)).image (p*·) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hn,hy⟩,hd⟩
      refine ⟨n/p,⟨Nat.div_pos (Nat.le_of_dvd hn hd) hp, Nat.div_le_div_right hy⟩, Nat.mul_div_cancel' hd⟩
    · rintro ⟨u,⟨hu,hy⟩,rfl⟩
      refine ⟨⟨Nat.mul_pos hp hu,?_⟩,dvd_mul_right _ _⟩
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp hy
  rw [he,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  exact sum_congr rfl fun n _ => by rw [Nat.mul_div_right _ hp]

theorem mass_insert_prime {P p : ℕ} (hp : p.Prime) (hP : P.Coprime p)
    {S : Finset ℕ} (hS : ∀ l∈S, l.Prime) (hout : p∉S) (y : ℝ) :
    cutMass (partialWeight P (insert p S)) y = cutMass (partialWeight P S) y +
      correction p*(cutMass (partialWeight P S) (y/p) - cutMass (partialWeight P S) (y/((p:ℝ)*p))) := by
  rw [cutMass]
  simp_rw [insert_weight hp hP hS hout]
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,mass_dilation _ _ hp.pos,
    mass_dilation _ _ (Nat.mul_pos hp.pos hp.pos)]
  simp [cutMass,Nat.cast_mul]

def goodPrimes (P t : ℕ) := (Icc 1 t).filter fun p => p.Prime ∧ P.Coprime p

theorem final_weight {P t n : ℕ} (hn : 0<n) (hnt : n≤t) :
    partialWeight P (goodPrimes P t) n =
      if Squarefree n ∧ P.Coprime n then (n.totient:ℝ)⁻¹ else 0 := by
  classical
  unfold partialWeight
  by_cases hP : P.Coprime n
  · rw [if_pos hP]
    have sub : n.primeFactors ⊆ goodPrimes P t := by
      intro p hp
      obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.pos,(Nat.le_of_dvd hn hd).trans hnt⟩,
        hprime,hP.of_dvd_right hd⟩
    by_cases hs : Squarefree n
    · rw [if_pos (And.intro hs hP)]
      have prod : ∏ p ∈ goodPrimes P t, localFactor p n =
          ∏ p ∈ n.primeFactors, (p:ℝ)/((p:ℝ)-1) := by
        rw [← Finset.prod_subset sub (f := fun p => localFactor p n) (by
          intro p hp hpf
          have hpr := (mem_filter.mp hp).2.1
          have hnd : ¬p∣n := fun hd => hpf (hpr.mem_primeFactors hd hn.ne')
          exact if_neg (fun hd => hnd ((dvd_mul_right p p).trans hd)) |>.trans (if_neg hnd))]
        apply prod_congr rfl
        intro p hp
        obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
        simp [localFactor,Nat.squarefree_iff_prime_squarefree.mp hs p hpr,hd]
      have hp := Nat.prod_primeFactors_of_squarefree hs
      have hden : n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
        rw [Nat.totient_eq_div_primeFactors_mul,hp,Nat.div_self hn,one_mul]
      have hden' : (n.totient:ℝ) = ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
        rw [hden,Nat.cast_prod]
        exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp),Nat.cast_one]
      have hx : (∏ p ∈ n.primeFactors, (p:ℝ)) = n := by rw [← Nat.cast_prod,hp]
      rw [prod,Finset.prod_div_distrib,hx,← hden']
      field_simp
    · rw [if_neg (fun h => hs h.1)]
      obtain ⟨p,hpr,hd⟩ : ∃ p, p.Prime ∧ p*p∣n := by
        by_contra! h
        exact hs (Nat.squarefree_iff_prime_squarefree.mpr h)
      have hpf := hpr.mem_primeFactors ((dvd_mul_right p p).trans hd) hn.ne'
      rw [Finset.prod_eq_zero (sub hpf) (by simp [localFactor,hd]),mul_zero]
  · simp [hP]

end Erdos287GapTheory.AffineSieve
