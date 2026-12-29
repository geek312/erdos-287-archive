import Erdos287.Scheme11SelbergAux
import Erdos287.Scheme11WeightedRows
import Erdos287.Scheme11ClosedGRHFar

/-! Reinsert the auxiliary divisors in the erased coordinate.
Keeping their prime labels inside the original alphabet gives 3K,
including collisions between the two auxiliary copies. -/
namespace Erdos287.Scheme12Fibers
open Finset Erdos287GapTheory.AffineSieve LocalModel Scheme11Grouped
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}
abbrev Quad (ι : Type*) := (ι → ℕ) × (ι → ℕ) × ℕ × ℕ

def put (j : ι) (d : ι → ℕ) (r : ℕ) := fun x => if x = j then r else d x
def embed (j : ι) (v : Quad ι) : DivisorPair ι :=
  (put j v.1 v.2.2.1,put j v.2.1 v.2.2.2)

theorem put_prod (j : ι) (d : ι → ℕ) (r : ℕ) (hd : d j = 1) :
    (∏ x, put j d r x) = (∏ x, d x) * r := by
  rw [← prod_erase_mul _ _ (mem_univ j),← prod_erase_mul univ d (mem_univ j)]
  have e : ∏ x ∈ univ.erase j, put j d r x = ∏ x ∈ univ.erase j, d x :=
    prod_congr rfl fun x hx => if_neg (mem_erase.mp hx).1
  rw [e]; simp [put,hd]

omit [Fintype ι] in
theorem lcm_put (j : ι) (d e : ι → ℕ) (r u : ℕ) :
    lcms (put j d r) (put j e u) = put j (lcms d e) (Nat.lcm r u) := by
  ext x
  by_cases h : x = j <;> simp [lcms,put,h]

theorem put_ok {j : ι} {d e : ι → ℕ} {r u : ℕ}
    (ok : allowed d e P (Nat.lcm r u)) :
    compatible (lcms (put j d r) (put j e u)) := by
  rw [lcm_put]
  intro x y ne
  have cp (a : ι) := ok.2.2.of_dvd_right (dvd_prod_of_mem (lcms d e) (mem_univ a))
  by_cases a : x = j
  · simpa [put,a,show y ≠ j from fun z => ne (a.trans z.symm)] using cp y
  by_cases b : y = j
  · simpa [put,b,a] using (cp x).symm
  simpa [put,a,b] using ok.1 ne

omit [Fintype ι] in
theorem inj {j : ι} {v w : Quad ι} (a : v.1 j = 1) (b : v.2.1 j = 1)
    (c : w.1 j = 1) (d : w.2.1 j = 1) (eq : embed j v = embed j w) : v = w := by
  have h := congrArg Prod.fst eq
  have k := congrArg Prod.snd eq
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_))
  · by_cases t : x = j
    · simp [t,a,c]
    simpa [embed,put,t] using congrFun h x
  · by_cases t : x = j
    · simp [t,b,d]
    simpa [embed,put,t] using congrFun k x
  · simpa [embed,put] using congrFun h j
  · simpa [embed,put] using congrFun k j

private theorem support_of_dvd {d : ι → ℕ} {q : ℕ} (h : Squarefree q)
    (hd : (∏ x, d x) ∣ q) : d ∈ support q 1 := by
  have pos := Nat.pos_of_ne_zero h.ne_zero
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,Nat.le_of_dvd pos hd,
    Nat.coprime_one_right _,h.squarefree_of_dvd hd⟩
  intro x
  have dv := (dvd_prod_of_mem d (mem_univ x)).trans hd
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv pos,Nat.le_of_dvd pos dv⟩

def qpart (v : Quad ι) := jointMod (v.1,v.2.1) * Nat.lcm v.2.2.1 v.2.2.2

def Active (i j : ι) (T P : ℕ) (v : Quad ι) :=
  v.1 ∈ marked T P i j ∧ v.2.1 ∈ marked T P i j ∧
  allowed v.1 v.2.1 P (Nat.lcm v.2.2.1 v.2.2.2) ∧ Squarefree (qpart v)

variable {i j : ι}
theorem qpart_eq {v : Quad ι} (h : Active i j T P v) :
    jointMod (embed j v) = qpart v := by
  unfold jointMod embed qpart
  dsimp only
  rw [lcm_put,put_prod]
  · rfl
  · exact Nat.lcm_eq_one_iff.mpr ⟨(mem_filter.mp h.1).2.2,(mem_filter.mp h.2.1).2.2⟩

theorem multiplicity (S : Finset (Quad ι)) {q : ℕ}
    (hs : ∀ v ∈ S, Active i j T P v) (hq : ∀ v ∈ S, qpart v = q) :
    S.card ≤ (3*Fintype.card ι)^q.primeFactors.card := by
  have : Nonempty ι := ⟨j⟩
  have hi : Set.InjOn (embed j) ↑S := by
    intro v hv w hw e
    exact inj (mem_filter.mp (hs v hv).1).2.2 (mem_filter.mp (hs v hv).2.1).2.2
      (mem_filter.mp (hs w hw).1).2.2 (mem_filter.mp (hs w hw).2.1).2.2 e
  rw [← card_image_of_injOn hi]
  apply modulus_multiplicity (T:=q) (P:=1)
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have h := hs v hv
    have eq := (qpart_eq h).trans (hq v hv)
    have sf : Squarefree q := hq v hv ▸ h.2.2.2
    refine ⟨support_of_dvd sf ?_,support_of_dvd sf ?_,put_ok h.2.2.1⟩
    · rw [← eq]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => Nat.dvd_lcm_left _ _
    · rw [← eq]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => Nat.dvd_lcm_right _ _
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact (qpart_eq (hs v hv)).trans (hq v hv)

open Erdos287GapTheory Real ElliottHalberstamConjecture

theorem auxiliary_bv {θ : ℝ} (hθ : θ < 1/2) (a : ℕ) :
    ∃ c > (0:ℝ), ∀ {T P : ℕ} {i j : ι} (x D : ℕ), 2 < x → 2 ≤ log x → 0 < D →
    ∀ (S : Finset (Quad ι)) (f : Quad ι → ℝ) (B : ℝ), 0 ≤ B →
      (∀ v ∈ S, Active i j T P v) →
      (∀ v ∈ S, D*qpart v ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊ ∧ D*qpart v ≤ x) →
      (∀ v ∈ S, |f v| ≤ B*E x (D*qpart v)) →
      |∑ v ∈ S, f v| ≤ B*(c*(x/(log x)^a)) := by
  let k := 3*Fintype.card ι
  obtain ⟨c,hc,bv⟩ := Scheme11Weights.log_saving hθ k a
  refine ⟨c,hc,?_⟩
  intro T P i j x D hx hl hd S f B hb hs hu hf
  have facts (q) (hq : q ∈ S.image qpart) :
      Squarefree q ∧ D*q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊ ∧ D*q ≤ x := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact ⟨(hs v hv).2.2.2,hu v hv⟩
  have sub : S.image qpart ⊆ Icc 1 x := by
    intro q hq
    have h := facts q hq
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero h.1.ne_zero,(Nat.le_mul_of_pos_left q hd).trans h.2.2⟩
  have b := bv x hx hl D hd _ sub (fun q h => (facts q h).1)
    (fun q h => (facts q h).2.1) (fun q h => (facts q h).2.2)
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum hf).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left b hb)
  rw [← sum_fiberwise_of_maps_to (t:=S.image qpart) (fun v hv => mem_image_of_mem qpart hv),mul_sum]
  refine sum_le_sum fun q hq => ?_
  let F := S.filter (fun v => qpart v = q)
  have n : (F.card:ℝ) ≤ (k:ℝ)^q.primeFactors.card := by
    exact_mod_cast multiplicity F (fun v hv => hs v (mem_filter.mp hv).1)
      (fun v hv => (mem_filter.mp hv).2)
  have hn := count_error_minorant (x:=x) (mem_Icc.mp (facts q hq).2.1).1
  calc
    _ = ∑ _v ∈ F,B*E x (D*q) := sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
    _ = B*(E x (D*q)*F.card) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n hn) hb

end
end Erdos287.Scheme12Fibers

