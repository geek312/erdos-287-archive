import Erdos287GapTheory.LocalModelBridge

namespace Erdos287GapTheory.AffineSieve.PrimeConditioned
open Finset LocalModel
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}
def eraseSlot (m : ι) (r : ι→ℕ) := Function.update r m 1
def projected (m : ι) (T P : ℕ) := (support T P).image (eraseSlot m)
def fiber (m : ι) (u : ι→ℕ) (T P : ℕ) :=
  (support T P).filter (fun r => eraseSlot m r=u)
def folded (m : ι) (y : (ι→ℕ)→ℝ) (T P : ℕ) (u : ι→ℕ) :=
  ∑ r∈fiber m u T P, y r / ((r m).totient:ℝ)

theorem folded_bound (m : ι) {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B)
    (hy : ∀ r∈support T P, |y r|≤B) (u : ι→ℕ) :
    |folded m y T P u| ≤ B * sieveMass P T := by
  classical
  let S := fiber m u T P
  have inj : Set.InjOn (fun r : ι→ℕ => r m) S := by
    intro a ha b hb h
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    funext i
    by_cases hi : i=m
    · simpa only [hi] using h
    · simpa [eraseSlot,Function.update_of_ne hi] using congrFun he i
  have hm (r : ι→ℕ) (hr : r∈S) : r m∈sieveAtoms P T := by
    have hx := (mem_filter.mp hr).1
    have H := mem_filter.mp hx
    exact mem_filter.mpr ⟨by simpa only [Nat.floor_natCast] using Fintype.mem_piFinset.mp H.1 m,
      (supported_factors hx m).1,H.2.2.1.symm.of_dvd_right (dvd_prod_of_mem r (mem_univ m))⟩
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r∈S,B*((r m).totient:ℝ)⁻¹ := by
      apply sum_le_sum; intro r hr
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (r m).totient),div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hy r (mem_filter.mp hr).1) (by positivity)
    _ = B*∑ r∈S,((r m).totient:ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hB
      rw [← sum_image (f:=fun n : ℕ => (n.totient:ℝ)⁻¹) inj]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) (fun _ _ _ => by positivity)

def centeredTuple (roots : Roots ι T P) (x : Sample T P) (u : ι→ℕ) :=
  (∏ i, centeredData roots u x i)/(∏ i, ((u i).totient:ℝ))

theorem project_Z (roots : Roots ι T P) (m : ι) (y : (ι→ℕ)→ℝ) {x : Sample T P}
    (hx : x∈Fintype.piFinset (sifted roots m)) :
    Z roots y x = ∑ u∈projected m T P, folded m y T P u * centeredTuple roots x u := by
  classical
  have avoid (p : PrimeIndex T P) : x p≠roots p m := (mem_erase.mp (Fintype.mem_piFinset.mp hx p)).1
  have center (r : ι→ℕ) : centeredData roots r x m=1 := by simp [centeredData,avoid]
  have cp (r : ι→ℕ) :
      (∏ i,centeredData roots r x i) = ∏ i,centeredData roots (eraseSlot m r) x i := by
    apply prod_congr rfl; intro i _
    by_cases h : i=m
    · simp [h,center]
    · simp [centeredData,eraseSlot,Function.update_of_ne h]
  have tot (r : ι→ℕ) : (∏ i,((r i).totient:ℝ)) =
      ((r m).totient:ℝ)*(∏ i,(((eraseSlot m r) i).totient:ℝ)) := by
    rw [← mul_prod_erase univ (fun i => ((r i).totient:ℝ)) (mem_univ m),
      ← mul_prod_erase univ (fun i => (((eraseSlot m r) i).totient:ℝ)) (mem_univ m)]
    simp only [eraseSlot,Function.update_self,Nat.totient_one,Nat.cast_one,one_mul]
    congr 1; exact prod_congr rfl (fun i hi => by simp [Function.update_of_ne (mem_erase.mp hi).1])
  unfold folded; simp_rw [sum_mul]
  conv_rhs =>
    enter [2,u]
    change (∑ r∈(support T P).filter (fun r => eraseSlot m r=u), _)
  have H (u : ι→ℕ) :
      (∑ r∈fiber m u T P, y r/((r m).totient:ℝ)*centeredTuple roots x u) =
      ∑ r∈fiber m u T P, y r/((r m).totient:ℝ)*centeredTuple roots x (eraseSlot m r) :=
    sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
  simp_rw [← show ∀ u, fiber m u T P = (support T P).filter (fun r => eraseSlot m r=u) from fun _ => rfl,H]
  unfold fiber projected
  rw [sum_fiberwise_of_maps_to (s:=support T P) (fun r hr => mem_image_of_mem (eraseSlot m) hr) (fun r => y r/((r m).totient:ℝ)*centeredTuple roots x (eraseSlot m r))]
  apply sum_congr rfl; intro r hr
  rw [cp,tot]; unfold centeredTuple; ring

/-- For l remaining coordinates the two singleton placements and the
marked diagonal have coefficient 1; each genuine crossing costs at most 2. -/
theorem tag_budget (l : ℕ) :
    2*l + l*(l-1) + l = (l+2)*l ∧
      2*l + 2*(l*(l-1)) + l ≤ 3*(l+1)*l := by
  cases l with
  | zero => simp
  | succ n => simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]; constructor <;> nlinarith

theorem prime_errors_sharp {t : ℝ} (ht : 2≤t) :
    |(-1/t)/t| = 1/t^2 ∧ |(-(t+2)/t)/t^2| ≤ 2/t^2 ∧
    ((t+1)-1/t)/t^2 = 1/t + (t-1)/t^3 ∧
    0 ≤ (t-1)/t^3 ∧ (t-1)/t^3 ≤ 1/t^2 := by
  have h0 : 0<t := by linarith
  have hpos : 0<t+2 := by linarith
  simp only [abs_div,abs_neg,abs_one,abs_of_pos h0,abs_of_pos hpos,abs_of_pos (sq_pos_of_pos h0)]
  refine ⟨by field_simp,div_le_div_of_nonneg_right ((div_le_iff₀ h0).mpr (by linarith)) (sq_nonneg _),
    by field_simp; ring,div_nonneg (by linarith) (by positivity),?_⟩
  field_simp; nlinarith


/-- Normalized value at one prime of a projected tuple. -/
def localValue (roots : Roots ι T P) (u : ι→ℕ) (p : PrimeIndex T P) (x : Residues p) : ℝ :=
  ∏ i, if p.val∣u i then (if x=roots p i then 1-(p.val:ℝ) else 1)/((p.val:ℝ)-1) else 1

theorem projected_factors (m : ι) {u : ι→ℕ} (hu : u∈projected m T P) (i : ι) :
    Squarefree (u i) ∧ (u i).primeFactors ⊆ goodPrimes P T := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
  by_cases h : i=m
  · simp [eraseSlot,h]
  · simpa [eraseSlot,Function.update_of_ne h] using supported_factors hr i

theorem factored_localValue (roots : Roots ι T P) {u : ι→ℕ}
    (fac : ∀ i,Squarefree (u i) ∧ (u i).primeFactors ⊆ goodPrimes P T) (x : Sample T P) :
    centeredTuple roots x u = ∏ p, localValue roots u p (x p) := by
  unfold centeredTuple localValue; rw [← prod_div_distrib,prod_comm]
  apply prod_congr rfl; intro i _
  obtain ⟨hs,sub⟩ := fac i
  have den : (∏ p : PrimeIndex T P, if p.val∣u i then (p.val:ℝ)-1 else 1) = ((u i).totient:ℝ) := by
    rw [product_factors _ hs sub (fun p => (p:ℝ)-1),Nat.totient_eq_div_primeFactors_mul,
      Nat.prod_primeFactors_of_squarefree hs,Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),one_mul,Nat.cast_prod]
    apply prod_congr rfl; intro p hp
    rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le,Nat.cast_one]
  rw [← den,centeredData,← prod_div_distrib]
  apply prod_congr rfl; intro p _
  by_cases h : p.val∣u i <;> simp [h]

theorem localValue_product (roots : Roots ι T P) (m : ι) {u : ι→ℕ}
    (hu : u∈projected m T P) (x : Sample T P) :
    centeredTuple roots x u = ∏ p, localValue roots u p (x p) := factored_localValue roots (projected_factors m hu) x

def localGram (roots : Roots ι T P) (m : ι) (u v : ι→ℕ) (p : PrimeIndex T P) :=
  (∑ x∈sifted roots m p, localValue roots u p x * localValue roots v p x) /
    ((sifted roots m p).card:ℝ)

/-- Exact conditioned second moment, with one independent Gram factor per
prime and the coefficient in the conditioned coordinate already summed. -/
theorem projected_gram (roots : Roots ι T P) (m : ι) (y : (ι→ℕ)→ℝ) :
    modelMean (sifted roots m) (fun x => Z roots y x ^ 2) =
      ∑ u∈projected m T P, ∑ v∈projected m T P,
        (folded m y T P u*folded m y T P v)*∏ p,localGram roots m u v p := by
  classical
  let S := projected m T P
  let Y := folded m y T P
  let s := sifted roots m
  let K := fun (u v : ι→ℕ) (x : Sample T P) =>
    ∏ p,localValue roots u p (x p)*localValue roots v p (x p)
  have pt (x : Sample T P) (hx : x∈Fintype.piFinset s) :
      Z roots y x ^ 2 = ∑ u∈S, ∑ v∈S, (Y u*Y v)*K u v x := by
    rw [project_Z roots m y hx,pow_two,sum_mul]
    apply sum_congr rfl; intro u hu; rw [mul_sum]
    apply sum_congr rfl; intro v hv
    rw [localValue_product roots m hu,localValue_product roots m hv]
    unfold K; rw [prod_mul_distrib]; dsimp [Y]; ring
  unfold modelMean
  rw [sum_congr rfl pt,sum_comm]
  simp_rw [Finset.sum_div]
  apply sum_congr rfl; intro u hu
  rw [sum_comm]
  apply sum_congr rfl; intro v hv
  rw [← Finset.sum_div,← mul_sum]
  simp only [localGram,prod_div_distrib,Finset.prod_univ_sum]
  dsimp only [K,s,Y]; ring

end
end Erdos287GapTheory.AffineSieve.PrimeConditioned
