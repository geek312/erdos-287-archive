import Erdos287.Scheme13Normalizers

/-! Two coordinates may have different marginal laws, in particular
one marked coordinate may have the first power of the box weight. -/
namespace Erdos287.Scheme13Collisions
open Finset Erdos287GapTheory.AffineSieve Scheme13BoxLaw
open scoped Classical
noncomputable section

variable {P d : ℕ} {R : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Law (P : ℕ) (R : ℝ) (v : ℕ → ℝ) : Prop where
  nn : ∀ r, 0 ≤ v r
  anti : ∀ {a r}, 0 < a → a ≤ r → v r ≤ v a
  pos : 0 < total P R v

def prob (P : ℕ) (R : ℝ) (v : ℕ → ℝ) (r : ℕ) :=
  (v r / (r.totient:ℝ)) / total P R v

theorem Law.prob_unit {v : ℕ → ℝ} (h : Law P R v) :
    ∑ r ∈ sieveAtoms P R, prob P R v r = 1 := by
  unfold prob
  rw [← sum_div]
  exact div_self h.pos.ne'

theorem Law.prob_nn {v : ℕ → ℝ} (h : Law P R v) (r : ℕ) : 0 ≤ prob P R v r :=
  div_nonneg (div_nonneg (h.nn _) (Nat.cast_nonneg _)) h.pos.le

theorem Law.divisor {v : ℕ → ℝ} (h : Law P R v) {p : ℕ} (hp : p.Prime) :
    (∑ r ∈ sieveAtoms P R, if p∣r then prob P R v r else 0) ≤ (p.totient:ℝ)⁻¹ := by
  rw [← sum_filter]
  unfold prob
  rw [← sum_div,div_le_iff₀ h.pos,inv_mul_eq_div]
  let s := (sieveAtoms P R).filter (fun r => p∣r)
  have divmem (r : ℕ) (hr : r∈s) : r/p ∈ sieveAtoms P R := by
    obtain ⟨ha,hpdiv⟩ := mem_filter.mp hr
    obtain ⟨hI,hs,hc⟩ := mem_filter.mp ha
    obtain ⟨hd,he⟩ := mem_Icc.mp hI
    have hv : r/p∣r := Nat.div_dvd_of_dvd hpdiv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd hpdiv) hp.pos,
      (Nat.div_le_self r p).trans he⟩,hs.squarefree_of_dvd hv,hc.of_dvd_right hv⟩

  have val (r : ℕ) (hr : r ∈ s) :
      v r / (r.totient:ℝ) ≤ (v (r/p) / ((r/p).totient:ℝ)) / (p.totient:ℝ) := by
    obtain ⟨ha,hpdiv⟩ := mem_filter.mp hr
    have he := Nat.mul_div_cancel' hpdiv
    have hsq := (mem_filter.mp ha).2.1
    have hco := Nat.coprime_of_squarefree_mul (show Squarefree (p*(r/p)) by rw [he]; exact hsq)
    have hφ := Nat.totient_mul hco
    rw [he] at hφ

    have m := h.anti (mem_Icc.mp (mem_filter.mp (divmem r hr)).1).1 (Nat.div_le_self r p)
    refine le_trans (div_le_div_of_nonneg_right m (Nat.cast_nonneg r.totient)) ?_
    rw [hφ,Nat.cast_mul,mul_comm (p.totient:ℝ),← div_div]
  have inj : Set.InjOn (fun r : ℕ => r/p) s := by
    intro a ha b hb h
    have ha' := Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp hb).2
    exact ha'.symm.trans ((congrArg (p*·) h).trans hb')

  apply le_trans (sum_le_sum val)
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_image (f:=fun d : ℕ => v d / (d.totient:ℝ)) inj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr divmem)
    (fun _ _ _ => div_nonneg (h.nn _) (Nat.cast_nonneg _))

theorem collision_pair {v : ι → ℕ → ℝ} (hv : ∀ i, Law P R (v i))
    {p : ℕ} (hp : p.Prime) (i j : ι) (hij : i≠j) :
    (∑ r∈Fintype.piFinset (fun _ : ι => sieveAtoms P R),
      if p∣r i ∧ p∣r j then ∏ t, prob P R (v t) (r t) else 0) ≤
       (p.totient:ℝ)⁻¹^2 := by
  let s := sieveAtoms P R
  let w := fun i => prob P R (v i)
  let hit := fun i => ∑ r ∈ s, if p∣r then w i r else 0
  have whole (t : ι) : ∑ r ∈ s, w t r = 1 := (hv t).prob_unit
  have hit0 (t : ι) : 0 ≤ hit t := sum_nonneg fun r _ => by
    split
    · exact (hv t).prob_nn _
    · exact le_rfl
  let ok := fun (t : ι) (r : ℕ) => (t=i ∨ t=j) → p∣r
  have hf (r : ι→ℕ) : (if p∣r i ∧ p∣r j then ∏ t, w t (r t) else 0) =
      ∏ t, if ok t (r t) then w t (r t) else 0 := by
    rw [Fintype.prod_ite_zero]
    have he : (∀ t, ok t (r t)) ↔ p∣r i ∧ p∣r j := by
      refine ⟨fun h => ⟨h i (Or.inl rfl),h j (Or.inr rfl)⟩,?_⟩
      intro h t ht; rcases ht with rfl|rfl; exact h.1; exact h.2
    by_cases hh : p∣r i ∧ p∣r j
    · rw [if_pos hh,if_pos (he.mpr hh)]
    · rw [if_neg hh,if_neg (fun h => hh (he.mp h))]
  change (∑ r∈Fintype.piFinset (fun _ : ι => s), if p∣r i ∧ p∣r j then ∏ t, w t (r t) else 0) ≤ _
  simp_rw [hf]
  rw [← Finset.prod_univ_sum (fun _ : ι => s) (fun t r => if ok t r then w t r else 0)]

  have hg (t : ι) : (∑ r∈s, if ok t r then w t r else 0) =
      (if t=i then hit i else 1)*(if t=j then hit j else 1) := by
    by_cases a : t=i
    · subst t; simp [ok,hit,hij]
    by_cases c : t=j
    · subst t; simp [ok,hit,a]
    simp [ok,a,c,whole]
  simp_rw [hg]
  rw [prod_mul_distrib]
  simpa [pow_two] using (show hit i*hit j ≤ (p.totient:ℝ)⁻¹*(p.totient:ℝ)⁻¹ from
    mul_le_mul ((hv i).divisor hp) ((hv j).divisor hp) (hit0 j) (by positivity))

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


theorem shared {v : ι → ℕ → ℝ} (hv : ∀ i, Law P R (v i)) (hd : 0 < d)
    (small : ∀ p : ℕ, p.Prime → p≤d+1 → p∣P) :
    (∑ r∈Fintype.piFinset (fun _ : ι => sieveAtoms P R),
      if ¬Pairwise (fun i j => (r i).Coprime (r j)) then ∏ t, prob P R (v t) (r t) else 0) ≤
      (Fintype.card ι:ℝ)^2/d := by
  let s := Fintype.piFinset fun _ : ι => sieveAtoms P R
  let U := (univ : Finset (ι×ι)).filter fun a => a.1 ≠ a.2
  let Q := (range (⌊R⌋₊+1)).filter fun j => (d+2+j).Prime
  let M := fun (r : ι→ℕ) => ∏ t, prob P R (v t) (r t)
  have h0 (r : ι→ℕ) (_hr : r∈s) : 0≤M r := prod_nonneg fun t _ => (hv t).prob_nn _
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

    exact ⟨((i,j),p-(d+2)),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,hQ⟩,
      by simpa [B,ht] using And.intro hi hj⟩
  apply (weighted_union s (U×ˢQ) M h0 _ B cover).trans
  rw [sum_product]
  have tail : (∑ j∈Q, 1/((d:ℝ)+j+1)^2) ≤ 1/(d:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      ((shifted_square_tail d _ hd).trans (sub_le_self _ (by positivity)))
  calc
    _ ≤ ∑ _v∈U, 1/(d:ℝ) := by
      apply sum_le_sum; intro v hmem
      apply le_trans _ tail
      apply sum_le_sum; intro j hj
      have hp := (mem_filter.mp hj).2
      have hh := collision_pair hv hp v.1 v.2 (mem_filter.mp hmem).2
      have he : ((d+2+j).totient:ℝ) = (d:ℝ)+j+1 := by
        rw [Nat.totient_prime hp]; norm_cast; omega
      rw [he] at hh
      simpa only [one_div,inv_pow] using hh

    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hl : U.card ≤ Fintype.card ι ^ 2 := by
        simpa only [card_univ,Fintype.card_prod,sq] using card_le_card
          (show U ⊆ (univ : Finset (ι × ι)) from filter_subset _ _)
      exact_mod_cast hl

end
end Erdos287.Scheme13Collisions
