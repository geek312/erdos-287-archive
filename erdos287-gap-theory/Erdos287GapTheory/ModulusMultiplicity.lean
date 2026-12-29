import Erdos287GapTheory.PrimeWindow

namespace Erdos287GapTheory.AffineSieve
open Finset LocalModel
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {T P : ℕ}
abbrev DivisorPair (ι : Type*) := (ι→ℕ)×(ι→ℕ)
def jointMod (v : DivisorPair ι) := ∏ i,lcms v.1 v.2 i

private def owner (v : DivisorPair ι) (p : ℕ) : ι :=
  if h : ∃ i,p∣lcms v.1 v.2 i then h.choose else Classical.arbitrary ι
private def tag (v : DivisorPair ι) (p : ℕ) (i : ι) : Fin 3 :=
  if p∣v.1 i then (if p∣v.2 i then 0 else 1) else 2

/-- On a compatible pair, a prime of the joint modulus has a unique
coordinate. The three tags distinguish the left, right and joint occurrences. -/
private theorem label_spec (v : DivisorPair ι) {p : ℕ} (hp : p.Prime) (hd : p∣jointMod v)
    (hc : compatible (lcms v.1 v.2)) (i : ι) :
    (p∣v.1 i ↔ owner v p=i ∧ tag v p (owner v p)≠2) ∧
    (p∣v.2 i ↔ owner v p=i ∧ tag v p (owner v p)≠1) := by
  have ex : ∃ i,p∣lcms v.1 v.2 i := by
    obtain ⟨j,_,hj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    exact ⟨j,hj⟩
  have at_owner : p∣lcms v.1 v.2 (owner v p) := by simpa [owner,dif_pos ex] using ex.choose_spec
  have unique (h : p∣lcms v.1 v.2 i) : owner v p=i := by
    by_contra hn; exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt at_owner h) (hc hn)
  by_cases he : owner v p=i
  · rw [he] at at_owner ⊢
    have H := hp.dvd_lcm.mp at_owner
    by_cases h₁ : p∣v.1 i <;> by_cases h₂ : p∣v.2 i <;> simp_all [tag]
  · have Hl : ¬p∣v.1 i := fun hh => he (unique (hh.trans (Nat.dvd_lcm_left _ _)))
    have Hr : ¬p∣v.2 i := fun hh => he (unique (hh.trans (Nat.dvd_lcm_right _ _)))
    simp [he,Hl,Hr]

theorem modulus_multiplicity (S : Finset (DivisorPair ι)) (q : ℕ)
    (hS : ∀ v∈S,v.1∈support T P ∧ v.2∈support T P ∧ compatible (lcms v.1 v.2))
    (hQ : ∀ v∈S,jointMod v=q) :
    S.card ≤ (3*Fintype.card ι)^q.primeFactors.card := by
  classical
  let f := fun (v : S) (p : q.primeFactors) =>
    (owner v.val p.val,tag v.val p.val (owner v.val p.val))
  have inj : Function.Injective f := by
    intro a b eq
    obtain ⟨a₁,a₂,a₃⟩ := hS a.val a.property
    obtain ⟨b₁,b₂,b₃⟩ := hS b.val b.property
    have hqa := hQ a.val a.property
    have hqb := hQ b.val b.property
    have hq0 : q≠0 := hqa ▸ (prod_ne_zero_iff.mpr fun i _ => (lcm_factors a₁ a₂ i).1.ne_zero)
    have bounds (v : S) (i : ι) : v.val.1 i∣q ∧ v.val.2 i∣q := by
      rw [← hQ v.val v.property]
      have H := dvd_prod_of_mem (lcms v.val.1 v.val.2) (mem_univ i)
      exact ⟨(Nat.dvd_lcm_left _ _).trans H,(Nat.dvd_lcm_right _ _).trans H⟩
    have H (i : ι) (p : ℕ) (hp : p.Prime) :
        (p∣a.val.1 i ↔ p∣b.val.1 i) ∧ (p∣a.val.2 i ↔ p∣b.val.2 i) := by
      by_cases h : p∣q
      · let x : q.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,h,hq0⟩⟩
        have L := label_spec a.val hp (hqa ▸ h) a₃ i
        have R := label_spec b.val hp (hqb ▸ h) b₃ i
        have eq' := congrFun eq x
        have own : owner a.val p = owner b.val p := congrArg Prod.fst eq'
        have tags : tag a.val p (owner a.val p) = tag b.val p (owner b.val p) := congrArg Prod.snd eq'
        rw [L.1,R.1,L.2,R.2,tags,own]; simp
      · exact ⟨iff_of_false (fun H => h (H.trans (bounds a i).1)) (fun H => h (H.trans (bounds b i).1)),
          iff_of_false (fun H => h (H.trans (bounds a i).2)) (fun H => h (H.trans (bounds b i).2))⟩
    have reconstruct {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n)
        (he : ∀ p,p.Prime → (p∣m ↔ p∣n)) : m=n := by
      have hs : m.primeFactors=n.primeFactors := by
        ext p; rw [Nat.mem_primeFactors_of_ne_zero hm.ne_zero,Nat.mem_primeFactors_of_ne_zero hn.ne_zero]
        exact and_congr_right fun hp => he p hp
      rw [← Nat.prod_primeFactors_of_squarefree hm,hs,Nat.prod_primeFactors_of_squarefree hn]
    apply Subtype.ext; apply Prod.ext
    · funext i; exact reconstruct (supported_factors a₁ i).1 (supported_factors b₁ i).1 (fun p hp => (H i p hp).1)
    · funext i; exact reconstruct (supported_factors a₂ i).1 (supported_factors b₂ i).1 (fun p hp => (H i p hp).2)
  have H := Fintype.card_le_of_injective f inj
  simpa [Fintype.card_fun,Fintype.card_prod,Nat.mul_comm] using H
/-- Reorganize every compatible coefficient pair by its joint modulus.
The error on the right can now be used directly in weighted BV. -/
theorem group_moduli (S : Finset (DivisorPair ι))
    (hS : ∀ v∈S,v.1∈support T P ∧ v.2∈support T P ∧ compatible (lcms v.1 v.2))
    (f : DivisorPair ι→ℝ) (E : ℕ→ℝ) {C : ℝ} (hC : 0≤C)
    (hE : ∀ q∈S.image jointMod,0≤E q)
    (hf : ∀ v∈S,|f v|≤C*E (jointMod v)) :
    |∑ v∈S,f v| ≤ C*∑ q∈S.image jointMod,(3*(Fintype.card ι:ℝ))^q.primeFactors.card*E q := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hf).trans
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=S.image jointMod)
    (fun v hv => mem_image_of_mem jointMod hv) (fun v => C*E (jointMod v)),mul_sum]
  apply sum_le_sum; intro q hq
  let F := S.filter (fun v => jointMod v=q)
  have H := modulus_multiplicity F q (fun v hv => hS v (mem_filter.mp hv).1) (fun v hv => (mem_filter.mp hv).2)
  have H' : (F.card:ℝ)≤(3*(Fintype.card ι:ℝ))^q.primeFactors.card := by exact_mod_cast H
  calc
    _ = ∑ _v∈F,C*E q := sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2])
    _ = C*((F.card:ℝ)*E q) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H' (hE _ hq)) hC

end
end Erdos287GapTheory.AffineSieve
