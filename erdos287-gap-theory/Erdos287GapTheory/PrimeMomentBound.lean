import Erdos287GapTheory.SiftedKernel

namespace Erdos287GapTheory.AffineSieve.PrimeConditioned
open Finset LocalModel
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}

def recover (m : ι) (a : Labels (Remaining m) T P) (i : ι) : ℕ :=
  if h : i=m then 1 else decode a ⟨i,h⟩

theorem recover_encode (m : ι) {u : ι→ℕ} (hu : u∈projected m T P) :
    recover m (encode (T:=T) (P:=P) m u)=u := by
  funext i
  by_cases h : i=m
  · simp [recover,h,projected_unit m hu]
  · simpa only [recover,dif_neg h] using decode_encode m hu ⟨i,h⟩

theorem base_product (m : ι) {u v : ι→ℕ} (hu : u∈projected m T P) (hv : v∈projected m T P) :
    (∏ p : PrimeIndex T P,pairedBase p (encode m u p,encode m v p)) =
      if u=v then ∏ i : Remaining m,((u i).totient:ℝ)⁻¹ else 0 := by
  by_cases he : u=v
  · subst v; simp only [if_true,pairedBase]
    rw [decode_weight]; apply prod_congr rfl
    intro i _; rw [decode_encode m hu i]
  · rw [if_neg he]
    have hn : ∃ p : PrimeIndex T P,encode m u p≠encode m v p := by
      by_contra! h; exact he (encode_inj m hu hv (funext h))
    obtain ⟨p,hp⟩ := hn
    exact prod_eq_zero (mem_univ p) (if_neg hp)

def projectedDiagonal (m : ι) (y : (ι→ℕ)→ℝ) (T P : ℕ) :=
  ∑ u∈projected m T P, (folded m y T P u)^2 * ∏ i : Remaining m,((u i).totient:ℝ)⁻¹

/-- Prime-conditioned off-diagonal estimate on the original truncated
Maynard support. The integer in the Euler factors is twice k(k−1). -/
theorem conditioned_off_diagonal (m : ι) (roots : Roots ι T P) (inj : ∀ p,Function.Injective (roots p))
    (hp : ∀ p : PrimeIndex T P, 3≤p.val)
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B) (hy : ∀ r∈support T P,|y r|≤B) :
    let l := Fintype.card (Remaining m)
    let c := 2*((l:ℝ)+1)*l
    let G := sieveMass P T
    |modelMean (sifted roots m) (fun x => Z roots y x ^ 2)-projectedDiagonal m y T P| ≤
      B^2 * G^(l+2) * ((∏ p : PrimeIndex T P,(1+c/((p.val:ℝ)-1)^2))-1) := by
  classical
  intro l c G
  let U := projected m T P
  let Y := folded m y T P
  let F := fun rs : (ι→ℕ)×(ι→ℕ) => fun p : PrimeIndex T P => (encode m rs.1 p,encode m rs.2 p)
  let S := (U×ˢU).image F
  let w := fun a : PrimeIndex T P→PairLabel (Remaining m) =>
    Y (recover m (fun p => (a p).1))*Y (recover m (fun p => (a p).2))
  have injF : Set.InjOn F (↑(U×ˢU) : Set ((ι→ℕ)×(ι→ℕ))) := by
    intro a ha b hb he
    have hx := mem_product.mp ha
    have hy := mem_product.mp hb
    exact Prod.ext (encode_inj m hx.1 hy.1 (funext fun p => congrArg Prod.fst (congrFun he p)))
      (encode_inj m hx.2 hy.2 (funext fun p => congrArg Prod.snd (congrFun he p)))
  have weightF (u v : ι→ℕ) (hu : u∈U) (hv : v∈U) : w (F (u,v)) = Y u*Y v := by
    dsimp only [w,F]; rw [recover_encode m hu,recover_encode m hv]
  have posG : 0≤G := sum_nonneg fun _ _ => by positivity
  have hYG (a) := folded_bound m hB hy a
  have hw (a) (ha : a∈S) : |w a|≤(B*G)^2 := by
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,hv⟩ := mem_product.mp h
    rw [weightF u v hu hv,abs_mul,pow_two]
    exact mul_le_mul (hYG u) (hYG v) (abs_nonneg _) (mul_nonneg hB posG)
  have bound (a) (ha : a∈S) (i : Remaining m) : decode (fun p => (a p).1) i≤T := by
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,_⟩ := mem_product.mp h
    change decode (encode (T:=T) (P:=P) m u) i≤T
    rw [decode_encode m hu]
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    simpa only [eraseSlot,Function.update_of_ne i.property] using (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hr).1 i.val)).2
  have L := labeled_euler S w (sq_nonneg (B*G)) hw bound hp
  rw [projected_gram roots m y]
  have sum_rule (f : (PrimeIndex T P→PairLabel (Remaining m))→ℝ) :
      (∑ a∈S,w a*f a) = ∑ u∈U,∑ v∈U,Y u*Y v*f (F (u,v)) := by
    rw [sum_image injF,sum_product]
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [weightF u v hu hv]
  dsimp only at L
  rw [sum_rule (fun a => ∏ p, (pairedBase p (a p)+pairedError ((p.val:ℝ)-1) (a p))),
    sum_rule (fun a => ∏ p,pairedBase p (a p))] at L
  have gram (u v : ι→ℕ) (hu : u∈U) (hv : v∈U) :
      (∏ p,(pairedBase p (F (u,v) p)+pairedError ((p.val:ℝ)-1) (F (u,v) p))) =
      ∏ p,localGram roots m u v p := prod_congr rfl fun p _ => (gram_labels roots inj m hu hv p).symm
  have replace : (∑ u∈U,∑ v∈U,Y u*Y v*(∏ p,(pairedBase p (F (u,v) p)+pairedError ((p.val:ℝ)-1) (F (u,v) p)))) =
      ∑ u∈U,∑ v∈U,Y u*Y v*∏ p,localGram roots m u v p :=
    sum_congr rfl fun u hu => sum_congr rfl fun v hv => congrArg (_ * ·) (gram u v hu hv)
  have diag : (∑ u∈U,∑ v∈U,Y u*Y v*∏ p,pairedBase p (F (u,v) p))=projectedDiagonal m y T P := by
    apply sum_congr rfl; intro u hu
    rw [sum_eq_single u]
    · dsimp only [F]; rw [base_product m hu hu,if_pos rfl,pow_two]
    · intro v hv hn; dsimp only [F]; rw [base_product m hu hv,if_neg hn.symm,mul_zero]
    · exact fun hn => False.elim (hn hu)
  rw [replace,diag] at L
  convert L using 2
  simp only [pow_add,pow_two,l,G]; ring

theorem sieve_euler_tail {W d T : ℕ} (hW : W≠0) (hd : 0<d) {c : ℝ} (hc : 0≤c) :
    (∏ p : PrimeIndex T (preMod W (d+1)),(1+c/((p.val:ℝ)-1)^2))-1 ≤ c*Real.exp c/d := by
  classical
  let Q := goodPrimes (preMod W (d+1)) T
  let shift := fun p : ℕ => p-(d+2)
  have large (p : ℕ) (hp : p∈Q) : d+2≤p := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp hp
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  have inj : Set.InjOn shift Q := by intro a ha b hb he; have := large a ha; have := large b hb; dsimp [shift] at he; omega
  have sub : Q.image shift ⊆ range (T+1) := by
    apply image_subset_iff.mpr; intro p hp
    have hx := (mem_Icc.mp (mem_filter.mp hp).1).2
    apply mem_range.mpr; dsimp [shift]; omega
  have bound := bad_prime_product hd sub hc
  rw [prod_image inj] at bound
  rw [prod_coe_sort (goodPrimes (preMod W (d+1)) T) (fun p : ℕ => 1+c/((p:ℝ)-1)^2)]
  apply le_trans _ bound
  apply sub_le_sub_right _ 1
  apply le_of_eq; apply prod_congr rfl; intro p hp
  have hh := large p hp
  dsimp [shift]; rw [Nat.cast_sub hh]; push_cast; ring
/-- With all primes up to d+1 presieved, the error has a uniform 1/d
saving, independent of the cutoff and the size of the constellation slopes. -/
theorem conditioned_tail {W d : ℕ} (hW : W≠0) (hd : 0<d)
    (m : ι) (roots : Roots ι T (preMod W (d+1))) (inj : ∀ p,Function.Injective (roots p))
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B) (hy : ∀ r∈support T (preMod W (d+1)),|y r|≤B) :
    let P := preMod W (d+1)
    let l := Fintype.card (Remaining m)
    let c := 2*((l:ℝ)+1)*l
    |modelMean (sifted roots m) (fun x => Z roots y x ^ 2)-projectedDiagonal m y T P| ≤
      B^2*(sieveMass P T)^(l+2)*(c*Real.exp c/d) := by
  intro P l c
  have hp (p : PrimeIndex T P) : 3≤p.val := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  have cc : 0≤c := by dsimp [c]; positivity
  exact (conditioned_off_diagonal m roots inj hp hB hy).trans
    (mul_le_mul_of_nonneg_left (sieve_euler_tail (T:=T) hW hd cc)
      (mul_nonneg (sq_nonneg _) (pow_nonneg (sum_nonneg fun _ _ => by positivity) _)))
end
end Erdos287GapTheory.AffineSieve.PrimeConditioned
