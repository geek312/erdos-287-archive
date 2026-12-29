import Erdos287.Scheme11EulerTail

/-! A doubly conditioned Gram estimate on the coordinates that survive
the two erasures. The two excluded residues may vary with the prime.
The model is finite and does not require a distribution hypothesis. -/
namespace Erdos287.Scheme11Pair
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned Ordinary
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}

structure Marks (roots : Roots ι T P) where
  a : Sample T P
  b : Sample T P
  sep : ∀ p, a p ≠ b p
  outside : ∀ p i, roots p i ≠ a p ∧ roots p i ≠ b p

variable {roots : Roots ι T P}

def doubleSifted (M : Marks roots) (p : PrimeIndex T P) : Finset (Residues p) :=
  (univ.erase (M.a p)).erase (M.b p)

def corr (t : ℝ) : PairLabel ι → ℝ
  | (none,none) => 0
  | (some _,none) | (none,some _) => -2/((t-1)*t)
  | (some i,some j) => if i=j then 2/t^2 else -(t+3)/((t-1)*t^2)

theorem corr_mass {t : ℝ} (ht : 2 ≤ t) :
    (∑ z : PairLabel ι, |corr t z|) ≤ 5*((Fintype.card ι:ℝ)+1)^2/t^2 := by
  have tp : 0 < t := by linarith
  have tm : 0 < t-1 := by linarith
  have h (z : PairLabel ι) : |corr t z| ≤ 5/t^2 := by
    rcases z with ⟨_|i,_|j⟩
    · simp only [corr,abs_zero]; positivity
    · rw [corr,abs_div,abs_of_pos (mul_pos tm tp),abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [corr,abs_div,abs_of_pos (mul_pos tm tp),abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [corr]; split
      · rw [abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      · rw [abs_div,abs_neg,abs_of_pos (by positivity : 0<t+3),
          abs_of_pos (by positivity : 0<(t-1)*t^2)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
  refine (sum_le_sum fun z _ => h z).trans ?_
  simp only [sum_const,card_univ,PairLabel,Fintype.card_prod,Fintype.card_option,nsmul_eq_mul]
  push_cast; exact le_of_eq (by ring)

def localPair (M : Marks roots) (u v : ι → ℕ) (p : PrimeIndex T P) :=
  (∑ x∈doubleSifted M p, localValue roots u p x*localValue roots v p x)/
    ((doubleSifted M p).card:ℝ)

omit [Fintype ι] [DecidableEq ι] in
private theorem strip (M : Marks roots) (p : PrimeIndex T P) (f : Residues p → ℝ) :
    ∑ x ∈ doubleSifted M p, f x = (∑ x, f x) - f (M.a p) - f (M.b p) := by
  rw [doubleSifted,sum_erase_eq_sub (mem_erase.mpr ⟨(M.sep p).symm,mem_univ _⟩),
    sum_erase_eq_sub (mem_univ _)]

set_option maxHeartbeats 1200000 in
theorem local_gram (M : Marks roots) (inj : ∀ p,Function.Injective (roots p)) {u v : ι→ℕ}
    (hu : u∈support T P) (hv : v∈support T P) (p : PrimeIndex T P) (hp : 3≤p.val) :
    localPair M u v p = pairedBase p (owner u p,owner v p)+corr ((p.val:ℝ)-1) (owner u p,owner v p) := by
  have hq : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  have t : (p.val:ℝ)-1 ≠ 0 := by linarith
  have t' : (p.val:ℝ)-1-1 ≠ 0 := by linarith
  have cp : ((doubleSifted M p).card:ℝ) = p.val-1-1 := by
    simpa [ZMod.card] using strip M p (fun _ => 1)
  have single (i : ι) : (∑ x ∈ doubleSifted M p,chi (p:=p) (roots p i) x)= -2 := by
    rw [strip]
    simp [chi,sum_sub_distrib,ZMod.card,(M.outside p i).1.symm,(M.outside p i).2.symm]
    norm_num
  have double (i j : ι) : (∑ x ∈ doubleSifted M p,chi (p:=p) (roots p i) x *
      chi (p:=p) (roots p j) x) =
      (if i=j then (p.val:ℝ)*((p.val:ℝ)-1) else -(p.val:ℝ)) - 1 - 1 := by
    rw [strip,summed_chi]
    simp [chi,(inj p).eq_iff,(M.outside p i).1.symm,(M.outside p i).2.symm,
      (M.outside p j).1.symm,(M.outside p j).2.symm]
  unfold localPair
  simp_rw [value_owner roots hu,value_owner roots hv]
  cases a : owner u p with
  | none =>
    cases b : owner v p <;>
      simp [sampledFull,pairedBase,corr,ordinaryLabel,← Finset.sum_div,single,cp,t']
    field_simp
  | some i =>
    cases b : owner v p with
    | none =>
      simp [sampledFull,pairedBase,corr,← Finset.sum_div,single,cp]
      field_simp
    | some j =>
      simp only [sampledFull,div_mul_div_comm,← Finset.sum_div,double,cp]
      by_cases eq : i=j <;> simp [pairedBase,corr,ordinaryLabel,eq] <;>
        field_simp <;> ring

theorem pair_gram (M : Marks roots) (y : (ι→ℕ)→ℝ) :
    modelMean (doubleSifted M) (fun x => Z roots y x ^ 2) =
      ∑ u∈support T P, ∑ v∈support T P,
        (y u*y v)*∏ p,localPair M u v p := by
  classical
  let S := support (ι:=ι) T P
  let Y := y
  let s := doubleSifted M
  let K := fun (u v : ι→ℕ) (x : Sample T P) =>
    ∏ p,localValue roots u p (x p)*localValue roots v p (x p)
  have pt (x : Sample T P) (_hx : x∈Fintype.piFinset s) :
      Z roots y x ^ 2 = ∑ u∈S, ∑ v∈S, (Y u*Y v)*K u v x := by
    have expand : Z roots y x = ∑ u∈S,Y u*centeredTuple roots x u := by
      unfold Z; apply sum_congr rfl; intro r _; unfold centeredTuple; dsimp only [Y]; ring
    rw [expand,pow_two,sum_mul]
    apply sum_congr rfl; intro u hu; rw [mul_sum]
    apply sum_congr rfl; intro v hv
    rw [factored_localValue roots (supported_factors hu),factored_localValue roots (supported_factors hv)]
    unfold K; rw [prod_mul_distrib]; dsimp [Y]; ring
  unfold modelMean
  rw [sum_congr rfl pt,sum_comm]
  simp_rw [Finset.sum_div]
  apply sum_congr rfl; intro u hu
  rw [sum_comm]
  apply sum_congr rfl; intro v hv
  rw [← Finset.sum_div,← mul_sum]
  simp only [localPair,prod_div_distrib,Finset.prod_univ_sum]
  dsimp only [K,s,Y]; ring

theorem pair_off_diagonal (M : Marks roots) (inj : ∀ p,Function.Injective (roots p))
    (hp : ∀ p : PrimeIndex T P, 3≤p.val)
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B) (hy : ∀ r∈support T P,|y r|≤B) :
    let l := Fintype.card ι
    let c := 5*((l:ℝ)+1)^2
    let G := sieveMass P T
    |modelMean (doubleSifted M) (fun x => Z roots y x ^ 2)-diagonal y T P| ≤
      B^2 * G^l * ((∏ p : PrimeIndex T P,(1+c/((p.val:ℝ)-1)^2))-1) := by
  classical
  intro l c G
  let U := support (ι:=ι) T P
  let Y := y
  let F := fun rs : (ι→ℕ)×(ι→ℕ) => fun p : PrimeIndex T P => (owner rs.1 p,owner rs.2 p)
  let S := (U×ˢU).image F
  let w := fun a : PrimeIndex T P→PairLabel ι =>
    Y (decode (fun p => (a p).1))*Y (decode (fun p => (a p).2))
  have injF : Set.InjOn F (↑(U×ˢU) : Set ((ι→ℕ)×(ι→ℕ))) := by
    intro a ha b hb he
    have hx := mem_product.mp ha
    have hy := mem_product.mp hb
    exact Prod.ext (owner_inj hx.1 hy.1 (funext fun p => congrArg Prod.fst (congrFun he p)))
      (owner_inj hx.2 hy.2 (funext fun p => congrArg Prod.snd (congrFun he p)))
  have weightF (u v : ι→ℕ) (hu : u∈U) (hv : v∈U) : w (F (u,v)) = Y u*Y v := by
    dsimp only [w,F]; rw [restore_tuple hu,restore_tuple hv]
  have hw (a) (ha : a∈S) : |w a|≤B^2 := by
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,hv⟩ := mem_product.mp h
    rw [weightF u v hu hv,abs_mul,pow_two]
    exact mul_le_mul (hy u hu) (hy v hv) (abs_nonneg _) hB
  have bound (a) (ha : a∈S) (i : ι) : decode (fun p => (a p).1) i≤T := by
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,_⟩ := mem_product.mp h
    change decode (owner (T:=T) (P:=P) u) i≤T
    rw [restore hu]
    exact (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hu).1 i)).2
  have L := labeled_euler_bound S w (sq_nonneg B) hw bound hp
    (fun p z => corr ((p.val:ℝ)-1) z) (fun p => corr_mass (by
      have h : (3:ℝ) ≤ p.val := by exact_mod_cast hp p
      linarith))
  rw [pair_gram M y]
  have sum_rule (f : (PrimeIndex T P→PairLabel ι)→ℝ) :
      (∑ a∈S,w a*f a) = ∑ u∈U,∑ v∈U,Y u*Y v*f (F (u,v)) := by
    rw [sum_image injF,sum_product]
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [weightF u v hu hv]
  dsimp only at L
  rw [sum_rule (fun a => ∏ p, (pairedBase p (a p)+corr ((p.val:ℝ)-1) (a p))),
    sum_rule (fun a => ∏ p,pairedBase p (a p))] at L
  have gram (u v : ι→ℕ) (hu : u∈U) (hv : v∈U) :
      (∏ p,(pairedBase p (F (u,v) p)+corr ((p.val:ℝ)-1) (F (u,v) p))) =
      ∏ p,localPair M u v p := prod_congr rfl fun p _ => (local_gram M inj hu hv p (hp p)).symm
  have replace : (∑ u∈U,∑ v∈U,Y u*Y v*(∏ p,(pairedBase p (F (u,v) p)+corr ((p.val:ℝ)-1) (F (u,v) p)))) =
      ∑ u∈U,∑ v∈U,Y u*Y v*∏ p,localPair M u v p :=
    sum_congr rfl fun u hu => sum_congr rfl fun v hv => congrArg (_ * ·) (gram u v hu hv)
  have diag : (∑ u∈U,∑ v∈U,Y u*Y v*∏ p,pairedBase p (F (u,v) p))=diagonal y T P := by
    apply sum_congr rfl; intro u hu
    rw [sum_eq_single u]
    · dsimp only [F]; rw [base_product_full hu hu,if_pos rfl,pow_two]
    · intro v hv hn; dsimp only [F]; rw [base_product_full hu hv,if_neg hn.symm,mul_zero]
    · exact fun hn => False.elim (hn hu)
  rw [replace,diag] at L
  exact L


theorem double_conditioned_tail {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    {r : Roots ι T (preMod W (d+1))} (M : Marks r) (inj : ∀ p,Function.Injective (r p))
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0 ≤ B) (hy : ∀ u∈support T (preMod W (d+1)),|y u|≤B)
    (cap : 5*((Fintype.card ι:ℝ)+1)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 5*((Fintype.card ι:ℝ)+1)^2
    |modelMean (doubleSifted M) (fun x => Z r y x ^ 2)-diagonal y T P| ≤
      B^2*(sieveMass P T)^(Fintype.card ι)*(2*c/d) := by
  intro P c
  have hp (p : PrimeIndex T P) : 3≤p.val := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  exact (pair_off_diagonal M inj hp hB hy).trans
    (mul_le_mul_of_nonneg_left (Scheme11Euler.sieve_euler_tail (T:=T) hW hd (by positivity) cap)
      (mul_nonneg (sq_nonneg _) (pow_nonneg (sum_nonneg fun _ _ => by positivity) _)))

end
end Erdos287.Scheme11Pair
