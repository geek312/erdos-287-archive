import Erdos287GapTheory.SieveAbel
import Erdos287GapTheory.SelbergTails
import Erdos287GapTheory.PreSieveCRT

namespace Erdos287GapTheory.AffineSieve
open Finset
open scoped Classical

private theorem mass_pos (P : ℕ) {R : ℝ} (hR : 1≤R) : 0<sieveMass P R := by
  apply sum_pos' (fun _ _ => by positivity)
  exact ⟨1,by simp [Nat.one_le_floor_iff _|>.mpr hR],by simp⟩

theorem prime_divisor_mass (P : ℕ) (R : ℝ) {p : ℕ} (hp : p.Prime) :
    (∑ r ∈ (sieveAtoms P R).filter (fun r => p∣r), (r.totient:ℝ)⁻¹) ≤
       sieveMass P R / (p.totient:ℝ) := by
  classical
  let s := (sieveAtoms P R).filter (fun r => p∣r)
  have divmem (r : ℕ) (hr : r∈s) : r/p ∈ sieveAtoms P R := by
    obtain ⟨ha,hpdiv⟩ := mem_filter.mp hr
    obtain ⟨hI,hs,hc⟩ := mem_filter.mp ha
    obtain ⟨hd,he⟩ := mem_Icc.mp hI
    have hv : r/p∣r := Nat.div_dvd_of_dvd hpdiv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd hpdiv) hp.pos,
      (Nat.div_le_self r p).trans he⟩,hs.squarefree_of_dvd hv,hc.of_dvd_right hv⟩
  have val (r : ℕ) (hr : r∈s) : (r.totient:ℝ)⁻¹ = ((r/p).totient:ℝ)⁻¹/(p.totient:ℝ) := by
    obtain ⟨ha,hpdiv⟩ := mem_filter.mp hr
    have he := Nat.mul_div_cancel' hpdiv
    have hsq := (mem_filter.mp ha).2.1
    have hco := Nat.coprime_of_squarefree_mul (show Squarefree (p*(r/p)) by rw [he]; exact hsq)
    have hφ := Nat.totient_mul hco
    rw [he] at hφ
    rw [hφ,Nat.cast_mul,mul_inv_rev,div_eq_mul_inv]
  have inj : Set.InjOn (fun r : ℕ => r/p) s := by
    intro a ha b hb h
    have ha' := Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp hb).2
    exact ha'.symm.trans ((congrArg (p*·) h).trans hb')
  change (∑ r∈s, _) ≤ _
  rw [sum_congr rfl val,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_image (f:=fun d : ℕ => (d.totient:ℝ)⁻¹) inj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr divmem) (fun _ _ _ => by positivity)

/-- The squarefree arithmetic measure on [0,log R], normalized to total mass one. -/
noncomputable def atomProb (P : ℕ) (R : ℝ) (r : ℕ) : ℝ := (r.totient:ℝ)⁻¹/sieveMass P R

theorem collision_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℕ) {R : ℝ} (hR : 1≤R) {p : ℕ} (hp : p.Prime) (i j : ι) (hij : i≠j) :
    (∑ r∈Fintype.piFinset (fun _ : ι => sieveAtoms P R),
      if p∣r i ∧ p∣r j then ∏ t, atomProb P R (r t) else 0) ≤
       (p.totient:ℝ)⁻¹^2 := by
  classical
  let s := sieveAtoms P R
  let w := atomProb P R
  let hit := ∑ r∈s, if p∣r then w r else 0
  have hmass := mass_pos P hR
  have whole : ∑ r∈s, w r = 1 := by
    dsimp [w,atomProb]; rw [← sum_div]; exact div_self hmass.ne'
  have single : hit ≤ (p.totient:ℝ)⁻¹ := by
    dsimp [hit,s,w,atomProb]
    rw [← sum_filter,← sum_div]
    apply (div_le_iff₀ hmass).mpr
    exact (prime_divisor_mass P R hp).trans_eq (by ring)
  have hit0 : 0≤hit := sum_nonneg fun r _ => by
    by_cases h : p∣r <;> simp [h,w,atomProb] <;> positivity
  let ok := fun (t : ι) (r : ℕ) => (t=i ∨ t=j) → p∣r
  have hf (r : ι→ℕ) : (if p∣r i ∧ p∣r j then ∏ t, w (r t) else 0) =
      ∏ t, if ok t (r t) then w (r t) else 0 := by
    rw [Fintype.prod_ite_zero]
    have he : (∀ t, ok t (r t)) ↔ p∣r i ∧ p∣r j := by
      refine ⟨fun h => ⟨h i (Or.inl rfl),h j (Or.inr rfl)⟩,?_⟩
      intro h t ht; rcases ht with rfl|rfl; exact h.1; exact h.2
    by_cases hh : p∣r i ∧ p∣r j
    · rw [if_pos hh,if_pos (he.mpr hh)]
    · rw [if_neg hh,if_neg (fun h => hh (he.mp h))]
  change (∑ r∈Fintype.piFinset (fun _ : ι => s), if p∣r i ∧ p∣r j then ∏ t, w (r t) else 0) ≤ _
  simp_rw [hf]
  rw [← Finset.prod_univ_sum (fun _ : ι => s) (fun t r => if ok t r then w r else 0)]
  have hg (t : ι) : (∑ r∈s, if ok t r then w r else 0) =
      (if t=i then hit else 1)*(if t=j then hit else 1) := by
    by_cases a : t=i <;> by_cases b : t=j <;> simp_all [ok,hit]
  simp_rw [hg]
  rw [prod_mul_distrib]
  simpa [pow_two] using (show hit*hit ≤ (p.totient:ℝ)⁻¹*(p.totient:ℝ)⁻¹ from
    mul_le_mul single single hit0 (by positivity))

private theorem weighted_union {α β : Type*} (s : Finset α) (t : Finset β)
    (M : α → ℝ) (hM : ∀ x∈s, 0≤M x) (A : α → Prop) (B : β → α → Prop)
    [DecidablePred A] [∀ b, DecidablePred (B b)]
    (cover : ∀ x∈s, A x → ∃ b∈t, B b x) :
    (∑ x∈s, if A x then M x else 0) ≤ ∑ b∈t, ∑ x∈s, if B b x then M x else 0 := by
  rw [sum_comm]
  apply sum_le_sum; intro x hx
  have h0 (b : β) (_hb : b∈t) : 0≤ if B b x then M x else 0 := by
    split_ifs <;> simp [hM x hx]
  by_cases h : A x
  · obtain ⟨b,hb,hy⟩ := cover x hx h
    rw [if_pos h]
    simpa [hy] using (single_le_sum h0 hb)
  · rw [if_neg h]; exact sum_nonneg h0

/-- Total probability that a pairwise coprimality restriction removes a
tuple. U lists the unordered coordinate pairs and each prime <= d+1 divides P. -/
theorem shared_prime_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    (P : ℕ) {R : ℝ} (hR : 1≤R) {d : ℕ} (hd : 0<d)
    (small : ∀ p : ℕ, p.Prime → p≤d+1 → p∣P) :
    (∑ r∈Fintype.piFinset (fun _ : ι => sieveAtoms P R),
      if ¬Pairwise (fun i j => (r i).Coprime (r j)) then ∏ t, atomProb P R (r t) else 0) ≤
      (((univ : Finset (ι×ι)).filter (fun v => v.1<v.2)).card:ℝ)/d := by
  classical
  let s := Fintype.piFinset fun _ : ι => sieveAtoms P R
  let U := (univ : Finset (ι×ι)).filter fun v => v.1<v.2
  let Q := (range (⌊R⌋₊+1)).filter fun j => (d+2+j).Prime
  let M := fun (r : ι→ℕ) => ∏ t, atomProb P R (r t)
  have h0 (r : ι→ℕ) (_hr : r∈s) : 0≤M r :=
    prod_nonneg fun t _ => div_nonneg (by positivity) (mass_pos P hR).le
  let B := fun (a : (ι×ι)×ℕ) (r : ι→ℕ) => d+2+a.2∣r a.1.1 ∧ d+2+a.2∣r a.1.2
  have cover (r : ι→ℕ) (hr : r∈s) (hb : ¬Pairwise (fun i j => (r i).Coprime (r j))) :
      ∃ a∈U×ˢQ, B a r := by
    change ¬ ∀ i j, i≠j → (r i).Coprime (r j) at hb
    push Not at hb
    obtain ⟨i,j,ne,hij⟩ := hb
    obtain ⟨p,hp,hi,hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hij
    have hr' := mem_filter.mp ((Fintype.mem_piFinset.mp hr) i)
    have hpi := Nat.le_of_dvd (mem_Icc.mp hr'.1).1 hi
    have hpc := (hr'.2.2.of_dvd_right hi).symm
    have hl : d+1<p := by
      by_contra! hn
      exact (hp.dvd_iff_not_coprime.mp (small p hp hn)) hpc
    have ht : d+2+(p-(d+2))=p := by omega
    have hQ : p-(d+2)∈Q := mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hr'.1).2; omega),by rw [ht]; exact hp⟩
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨((i,j),p-(d+2)),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hQ⟩,by simpa [B,ht] using And.intro hi hj⟩
    · exact ⟨((j,i),p-(d+2)),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hQ⟩,by simpa [B,ht] using And.intro hj hi⟩
  apply (weighted_union s (U×ˢQ) M h0 _ B cover).trans
  rw [sum_product]
  have tail : (∑ j∈Q, 1/((d:ℝ)+j+1)^2) ≤ 1/(d:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      ((shifted_square_tail d _ hd).trans (sub_le_self _ (by positivity)))
  calc
    _ ≤ ∑ _v∈U, 1/(d:ℝ) := by
      apply sum_le_sum; intro v hv
      apply le_trans _ tail
      apply sum_le_sum; intro j hj
      have hp := (mem_filter.mp hj).2
      have hh := collision_pair P hR hp v.1 v.2 (mem_filter.mp hv).2.ne
      have he : ((d+2+j).totient:ℝ) = (d:ℝ)+j+1 := by
        rw [Nat.totient_prime hp]; norm_cast; omega
      rw [he] at hh
      simpa only [one_div,inv_pow] using hh
    _ = _ := by simp [U,div_eq_mul_inv]

/-- Error from imposing pairwise coprimality on any bounded integrand in
the decoupled tuple sum with the actual pre-sieve. In the first moment
the test function is the square of the zero-extended polynomial. -/
theorem remove_pairwise {ι : Type*} [Fintype ι] [LinearOrder ι]
    {W d : ℕ} (hW : W≠0) (hd : 0<d) {R : ℝ} (hR : 1≤R)
    (F : (ι→ℕ)→ℝ) {B : ℝ} (hB : 0≤B)
    (bounded : ∀ r ∈ Fintype.piFinset (fun _ : ι => sieveAtoms (preMod W (d+1)) R), |F r|≤B) :
    let P := preMod W (d+1)
    let s := Fintype.piFinset (fun _ : ι => sieveAtoms P R)
    let M := fun r : ι→ℕ => ∏ i, atomProb P R (r i)
    |(∑ r∈s, F r*M r) -
        ∑ r∈s.filter (fun r => Pairwise (fun i j => (r i).Coprime (r j))), F r*M r| ≤
      B*((((univ : Finset (ι×ι)).filter (fun v => v.1<v.2)).card:ℝ)/d) := by
  classical
  intro P s M
  let ok := fun r : ι→ℕ => Pairwise (fun i j => (r i).Coprime (r j))
  have hm (r : ι→ℕ) : 0≤M r := prod_nonneg fun i _ => div_nonneg (by positivity) (mass_pos P hR).le
  have he : (∑ r∈s, F r*M r) - ∑ r∈s.filter ok, F r*M r =
      ∑ r∈s, if ¬ok r then F r*M r else 0 := by
    rw [sum_filter,← sum_sub_distrib]
    apply sum_congr rfl; intro r _; by_cases h : Pairwise (fun i j => (r i).Coprime (r j)) <;> simp [ok,h]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  have coll := shared_prime_bound (ι:=ι) P hR hd (fun p hp hs => prime_dvd_preMod hp hW (Or.inr hs))
  apply le_trans _ (mul_le_mul_of_nonneg_left coll hB)
  rw [mul_sum]
  apply sum_le_sum; intro r hr
  by_cases h : ok r
  · change |(if ¬ok r then _ else 0)| ≤ B*(if ¬ok r then _ else 0)
    simp [h]
  · change |(if ¬ok r then _ else 0)| ≤ B*(if ¬ok r then _ else 0)
    simp only [if_pos h,abs_mul,abs_of_nonneg (hm r)]
    exact mul_le_mul_of_nonneg_right (bounded r hr) (hm r)

theorem coordinate_pair_count (k : ℕ) :
    ((univ : Finset (Fin k×Fin k)).filter fun v => v.1<v.2).card = k*(k-1)/2 := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type, sum_comm]
  have cut (j : Fin k) : (∑ i : Fin k, if i<j then 1 else 0 : ℕ) = j := by
    rw [← Finset.card_filter]
    convert Fin.card_Iio j using 2
    ext i; simp
  simp_rw [cut]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => x)]
  exact sum_range_id k

end Erdos287GapTheory.AffineSieve
