import Mathlib

namespace Erdos287GapTheory.AffineSieve.PrimeConditioned
open Finset
open scoped Classical
noncomputable section
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]

/-- Keep the indicated primes and replace all other labels by the unit label. -/
def keep (unit : α) (s : Finset Q) (a : Q→α) (p : Q) := if p∈s then a p else unit

private theorem split_inj (unit : α) (s : Finset Q) :
    Function.Injective (fun a : Q→α => (keep unit (univ\s) a,keep unit s a)) := by
  intro a b h
  funext p
  by_cases hp : p∈s
  · simpa [keep,hp] using congrFun (congrArg Prod.snd h) p
  · simpa [keep,hp] using congrFun (congrArg Prod.fst h) p

/-- For a fixed set of marked primes, stripping gives an injective pair
consisting of the ordinary core and all marked labels. Positivity permits
enlarging their joint support to a product only after this injection. -/
theorem marked_set_bound (unit : α) (S H : Finset (Q→α)) (s : Finset Q)
    (d v : Q→α→ℝ) (hd : ∀ p a,0≤d p a) (hu : ∀ p,d p unit=1)
    (w : (Q→α)→ℝ) {B : ℝ} (hB : 0≤B) (hw : ∀ a∈S, |w a|≤B)
    (hcore : ∀ a∈S, (∏ p∈univ\s,d p (a p))≠0 → keep unit (univ\s) a∈H) :
    |∑ a∈S,w a * ((∏ p∈s,v p (a p))*(∏ p∈univ\s,d p (a p)))| ≤
      B*(∑ a∈H,∏ p,d p (a p))*(∏ p∈s,∑ b,|v p b|) := by
  classical
  let S' := S.filter (fun a => (∏ p∈univ\s,d p (a p))≠0)
  let box := fun p => if p∈s then (univ : Finset α) else {unit}
  let blob := fun (p : Q) (b : α) => if p∈s then |v p b| else 1
  let fd := fun a : Q→α => ∏ p,d p (a p)
  let fv := fun a : Q→α => ∏ p,blob p (a p)
  let f := fun a : Q→α => (keep unit (univ\s) a,keep unit s a)
  have hd0 (a : Q→α) : 0≤fd a := prod_nonneg fun p _ => hd _ _
  have hv0 (a : Q→α) : 0≤fv a := prod_nonneg fun p _ => by
    dsimp [blob]; split_ifs <;> positivity
  have hfd (a : Q→α) : fd (f a).1 = ∏ p∈univ\s,d p (a p) := by
    dsimp [fd,f,keep]
    simp_rw [apply_ite (d _),hu]
    rw [← prod_filter]; apply prod_congr _ (fun _ _ => rfl)
    ext p; simp
  have hfv (a : Q→α) : fv (f a).2 = ∏ p∈s,|v p (a p)| := by
    have h (p : Q) : blob p ((f a).2 p) = if p∈s then |v p (a p)| else 1 := by
      by_cases hp : p∈s <;> simp [blob,f,keep,hp]
    change (∏ p,blob p ((f a).2 p)) = _
    simp_rw [h]; rw [← prod_filter]; simp
  have sub : S'.image f ⊆ H×ˢ Fintype.piFinset box := by
    apply image_subset_iff.mpr; intro a ha
    exact mem_product.mpr ⟨hcore a (mem_filter.mp ha).1 (mem_filter.mp ha).2,
      Fintype.mem_piFinset.mpr fun p => by by_cases h : p∈s <;> simp [box,f,keep,h]⟩
  have hb : (∑ a∈Fintype.piFinset box,fv a) = ∏ p∈s,∑ b,|v p b| := by
    change (∑ a∈Fintype.piFinset box,∏ p,blob p (a p))=_
    rw [← Finset.prod_univ_sum]
    have ht (p : Q) : (∑ b∈box p,blob p b) = if p∈s then ∑ b,|v p b| else 1 := by
      by_cases hp : p∈s <;> simp [hp,box,blob]
    simp_rw [ht]; rw [← prod_filter]; simp
  have restr : (∑ a∈S,w a*((∏ p∈s,v p (a p))*(∏ p∈univ\s,d p (a p)))) =
    ∑ a∈S',w a*((∏ p∈s,v p (a p))*(∏ p∈univ\s,d p (a p))) := by
    symm; apply sum_subset (filter_subset _ _); intro a ha hn
    have hz : (∏ p∈univ\s,d p (a p))=0 := by simpa [S',ha] using hn
    rw [hz,mul_zero,mul_zero]
  rw [restr]
  apply (abs_sum_le_sum_abs _ _).trans
  let weight := fun pair : (Q→α)×(Q→α) => fd pair.1 * fv pair.2
  calc
    _ ≤ ∑ a∈S', B*weight (f a) := by
      apply sum_le_sum; intro a ha
      change _ ≤ B*(fd (f a).1*fv (f a).2)
      rw [hfd,hfv,abs_mul,abs_mul,Finset.abs_prod,abs_of_nonneg (prod_nonneg (fun p _ => hd p _)),mul_comm (∏ p∈s,_)]
      exact mul_le_mul_of_nonneg_right (hw _ (mem_filter.mp ha).1)
        (mul_nonneg (prod_nonneg fun p _ => hd _ _) (prod_nonneg fun _ _ => abs_nonneg _))
    _ = B*∑ a∈S'.image f,weight a := by rw [← mul_sum,sum_image (split_inj unit s).injOn]
    _ ≤ B*∑ a∈H×ˢ Fintype.piFinset box,weight a := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact sum_le_sum_of_subset_of_nonneg sub fun a _ _ => mul_nonneg (hd0 _) (hv0 _)
    _ = _ := by rw [sum_product]; simp only [weight,← mul_sum,hb,← sum_mul]; ring

/-- A product expansion with a uniform bound on the mass of the ordinary
core. Each nonempty set of exceptional primes is charged exactly once. -/
theorem marked_product_bound (unit : α) (S H : Finset (Q→α))
    (d v : Q→α→ℝ) (hd : ∀ p a,0≤d p a) (hu : ∀ p,d p unit=1)
    (w : (Q→α)→ℝ) {B : ℝ} (hB : 0≤B) (hw : ∀ a∈S, |w a|≤B)
    (hcore : ∀ s : Finset Q, ∀ a∈S, (∏ p∈univ\s,d p (a p))≠0 → keep unit (univ\s) a∈H) :
    |(∑ a∈S,w a*∏ p,(d p (a p)+v p (a p))) - (∑ a∈S,w a*∏ p,d p (a p))| ≤
      B*(∑ a∈H,∏ p,d p (a p))*((∏ p,(1+∑ b,|v p b|))-1) := by
  classical
  let U := (univ : Finset Q).powerset
  let K := fun (s : Finset Q) (a : Q→α) => w a*((∏ p∈s,v p (a p))*(∏ p∈univ\s,d p (a p)))
  have expand (a : Q→α) : w a*∏ p,(d p (a p)+v p (a p)) = ∑ s∈U,K s a := by
    dsimp [K,U]; simp_rw [add_comm (d _ _),prod_add,mul_sum]
  have hem : (∅ : Finset Q)∈U := mem_powerset.mpr (empty_subset _)
  have extract := sum_erase_add U (fun s => ∑ a∈S,K s a) hem
  have val : (∑ a∈S,K ∅ a) = ∑ a∈S,w a*∏ p,d p (a p) := by simp [K]
  simp_rw [expand]; rw [sum_comm,← extract,val,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  let C := B*(∑ a∈H,∏ p,d p (a p))
  let E := fun p => ∑ b,|v p b|
  calc
    _ ≤ ∑ s∈U.erase ∅,C*(∏ p∈s,E p) := sum_le_sum fun s _ =>
      marked_set_bound unit S H s d v hd hu w hB hw (hcore s)
    _ = _ := by
      rw [← mul_sum,prod_one_add]
      have h := sum_erase_add U (fun s => ∏ p∈s,E p) hem
      simp only [prod_empty] at h
      change C*_ = C*((∑ s∈U,∏ p∈s,E p)-1)
      rw [← h]; ring

end
end Erdos287GapTheory.AffineSieve.PrimeConditioned
