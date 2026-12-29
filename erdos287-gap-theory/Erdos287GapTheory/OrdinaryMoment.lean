import Erdos287GapTheory.PrimeMomentBound

namespace Erdos287GapTheory.AffineSieve.Ordinary
open Finset LocalModel PrimeConditioned
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}

def owner (r : ι→ℕ) (p : PrimeIndex T P) : Option ι :=
  if h : ∃ i,p.val∣r i then some h.choose else none

theorem owner_some {r : ι→ℕ} (hr : r∈support T P) (p : PrimeIndex T P) (i : ι) :
    owner r p=some i ↔ p.val∣r i := by
  unfold owner; split_ifs with h
  · rw [Option.some.injEq]
    refine ⟨fun he => he ▸ h.choose_spec,fun hi => ?_⟩
    by_contra hn
    exact (Nat.not_coprime_of_dvd_of_dvd (mem_filter.mp p.property).2.1.one_lt h.choose_spec hi) (supported_pairwise hr hn)
  · exact ⟨by simp,fun hi => False.elim (h ⟨i,hi⟩)⟩

theorem restore {u : ι→ℕ} (hu : u∈support T P) (i : ι) : decode (owner (T:=T) (P:=P) u) i=u i := by
  obtain ⟨hs,sub⟩ := supported_factors hu i
  have eq : assigned (owner (T:=T) (P:=P) u) i=(u i).primeFactors := by
    ext p
    by_cases hp : p∈goodPrimes P T
    · let q : PrimeIndex T P := ⟨p,hp⟩
      rw [mem_assigned _ q,owner_some hu q,Nat.mem_primeFactors]
      simp [(mem_filter.mp hp).2.1,hs.ne_zero,q]
    · exact ⟨fun h => False.elim (hp (assigned_good _ _ h)),fun h => False.elim (hp (sub h))⟩
  rw [decode,eq,Nat.prod_primeFactors_of_squarefree hs]

theorem restore_tuple {r : ι→ℕ} (hr : r∈support T P) : decode (owner (T:=T) (P:=P) r)=r := funext (restore hr)
theorem owner_inj : Set.InjOn (owner (ι:=ι) (T:=T) (P:=P)) (↑(support (ι:=ι) T P) : Set (ι→ℕ)) :=
  fun _ ha _ hb he => (restore_tuple ha).symm.trans ((congrArg decode he).trans (restore_tuple hb))

def sampledFull (roots : Roots ι T P) (p : PrimeIndex T P) (a : Option ι) (x : Residues p) :=
  match a with
  | none => 1
  | some i => chi (p:=p) (roots p i) x/((p.val:ℝ)-1)

theorem value_owner (roots : Roots ι T P) {r : ι→ℕ} (hr : r∈support T P) (p : PrimeIndex T P) (x : Residues p) :
    localValue roots r p x=sampledFull roots p (owner r p) x := by
  unfold localValue; cases h : owner r p with
  | none =>
    have no (i : ι) : ¬p.val∣r i := fun hi => by simpa [h] using (owner_some hr p i).mpr hi
    simp [no,sampledFull]
  | some j =>
    have yes := (owner_some hr p j).mp h
    have no (i : ι) (hi : i≠j) : ¬p.val∣r i := fun hh => hi (Option.some.inj (((owner_some hr p i).mpr hh).symm.trans h))
    rw [prod_eq_single j (fun i _ hij => if_neg (no i hij)) (by simp),if_pos yes]
    by_cases hx : x=roots p j <;> simp [sampledFull,chi,hx]

def crossingError (t : ℝ) : PairLabel ι → ℝ
  | (some i,some j) => if i=j then 0 else -1/t^2
  | _ => 0

theorem error_bound (p : PrimeIndex T P) :
    (∑ z : PairLabel ι, |crossingError ((p.val:ℝ)-1) z|) ≤ (Fintype.card ι:ℝ)^2/((p.val:ℝ)-1)^2 := by
  let t := (p.val:ℝ)-1
  have h (i j : ι) : |crossingError t (some i,some j)| ≤ 1/t^2 := by
    simp only [crossingError]; split_ifs
    · simp; positivity
    · rw [abs_div,abs_neg,abs_one,abs_of_nonneg (sq_nonneg _)]
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [Fintype.sum_option,crossingError,abs_zero,Finset.sum_const_zero,zero_add]
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, 1/t^2 := sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; dsimp [t]; ring

def localGramFull (roots : Roots ι T P) (u v : ι→ℕ) (p : PrimeIndex T P) :=
  (∑ x∈full p, localValue roots u p x*localValue roots v p x)/((full p).card:ℝ)

theorem summed_chi {p : PrimeIndex T P} (a b : Residues p) :
    (∑ x : Residues p,chi (p:=p) a x*chi (p:=p) b x) =
      if a=b then (p.val:ℝ)*((p.val:ℝ)-1) else -(p.val:ℝ) := by
  let q := (p.val:ℝ)
  have expand (x : Residues p) : chi (p:=p) a x*chi (p:=p) b x =
      1-(if x=a then q else 0)-(if x=b then q else 0)+(if x=a then (if a=b then q^2 else 0) else 0) := by
    dsimp [chi,q]; split_ifs <;> simp_all <;> ring
  simp only [expand,sum_add_distrib,sum_sub_distrib]
  by_cases h : a=b <;> simp [h,ZMod.card,q] <;> ring

theorem local_labels (roots : Roots ι T P) (inj : ∀ p,Function.Injective (roots p)) {u v : ι→ℕ}
    (hu : u∈support T P) (hv : v∈support T P) (p : PrimeIndex T P) :
    localGramFull roots u v p = pairedBase p (owner u p,owner v p)+crossingError ((p.val:ℝ)-1) (owner u p,owner v p) := by
  unfold localGramFull; simp_rw [value_owner roots hu,value_owner roots hv]
  have hp : (2:ℝ)≤p.val := by exact_mod_cast (mem_filter.mp p.property).2.1.two_le
  have t : (p.val:ℝ)-1 ≠ 0 := by linarith
  have q : (p.val:ℝ)≠0 := by linarith
  have single (i : ι) : (∑ x : Residues p,chi (p:=p) (roots p i) x)=0 := by simp [chi,sum_sub_distrib,ZMod.card]
  cases a : owner u p with
  | none =>
    cases b : owner v p <;>
      simp [sampledFull,full,pairedBase,crossingError,ordinaryLabel,ZMod.card,← Finset.sum_div,single,q]
  | some i =>
    cases b : owner v p with
    | none => simp [sampledFull,full,pairedBase,crossingError,ordinaryLabel,ZMod.card,← Finset.sum_div,single]
    | some j =>
      simp only [sampledFull,full,div_mul_div_comm,← Finset.sum_div,summed_chi,card_univ,ZMod.card]
      by_cases eq : i=j
      · subst j; simp [pairedBase,crossingError,ordinaryLabel]; field_simp [t,q]
      · have ne := (inj p).ne eq
        simp [pairedBase,crossingError,ordinaryLabel,ne,eq]; field_simp [t,q]

def diagonal (y : (ι→ℕ)→ℝ) (T P : ℕ) :=
  ∑ r∈support T P,(y r)^2*∏ i,((r i).totient:ℝ)⁻¹

theorem base_product_full {u v : ι→ℕ} (hu : u∈support T P) (hv : v∈support T P) :
    (∏ p : PrimeIndex T P,pairedBase p (owner u p,owner v p)) =
      if u=v then ∏ i,((u i).totient:ℝ)⁻¹ else 0 := by
  by_cases he : u=v
  · subst v; simp only [if_true,pairedBase]; rw [decode_weight,restore_tuple hu]
  · rw [if_neg he]
    obtain ⟨p,hp⟩ : ∃ p : PrimeIndex T P,owner u p≠owner v p := by
      by_contra! h; exact he (owner_inj hu hv (funext h))
    exact prod_eq_zero (mem_univ p) (if_neg hp)

theorem gram (roots : Roots ι T P) (y : (ι→ℕ)→ℝ) :
    modelMean (full) (fun x => Z roots y x ^ 2) =
      ∑ u∈support T P, ∑ v∈support T P,
        (y u*y v)*∏ p,localGramFull roots u v p := by
  classical
  let S := support (ι:=ι) T P
  let Y := y
  let s := full (T:=T) (P:=P)
  let K := fun (u v : ι→ℕ) (x : Sample T P) =>
    ∏ p,localValue roots u p (x p)*localValue roots v p (x p)
  have pt (x : Sample T P) (hx : x∈Fintype.piFinset s) :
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
  simp only [localGramFull,prod_div_distrib,Finset.prod_univ_sum]
  dsimp only [K,s,Y]; ring

theorem ordinary_off_diagonal (roots : Roots ι T P) (inj : ∀ p,Function.Injective (roots p))
    (hp : ∀ p : PrimeIndex T P, 3≤p.val)
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B) (hy : ∀ r∈support T P,|y r|≤B) :
    let l := Fintype.card ι
    let c := (l:ℝ)^2
    let G := sieveMass P T
    |modelMean (full) (fun x => Z roots y x ^ 2)-diagonal y T P| ≤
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
    (fun p z => crossingError ((p.val:ℝ)-1) z) (fun p => error_bound (p:=p))
  rw [gram roots y]
  have sum_rule (f : (PrimeIndex T P→PairLabel ι)→ℝ) :
      (∑ a∈S,w a*f a) = ∑ u∈U,∑ v∈U,Y u*Y v*f (F (u,v)) := by
    rw [sum_image injF,sum_product]
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [weightF u v hu hv]
  dsimp only at L
  rw [sum_rule (fun a => ∏ p, (pairedBase p (a p)+crossingError ((p.val:ℝ)-1) (a p))),
    sum_rule (fun a => ∏ p,pairedBase p (a p))] at L
  have gram (u v : ι→ℕ) (hu : u∈U) (hv : v∈U) :
      (∏ p,(pairedBase p (F (u,v) p)+crossingError ((p.val:ℝ)-1) (F (u,v) p))) =
      ∏ p,localGramFull roots u v p := prod_congr rfl fun p _ => (local_labels roots inj hu hv p).symm
  have replace : (∑ u∈U,∑ v∈U,Y u*Y v*(∏ p,(pairedBase p (F (u,v) p)+crossingError ((p.val:ℝ)-1) (F (u,v) p)))) =
      ∑ u∈U,∑ v∈U,Y u*Y v*∏ p,localGramFull roots u v p :=
    sum_congr rfl fun u hu => sum_congr rfl fun v hv => congrArg (_ * ·) (gram u v hu hv)
  have diag : (∑ u∈U,∑ v∈U,Y u*Y v*∏ p,pairedBase p (F (u,v) p))=diagonal y T P := by
    apply sum_congr rfl; intro u hu
    rw [sum_eq_single u]
    · dsimp only [F]; rw [base_product_full hu hu,if_pos rfl,pow_two]
    · intro v hv hn; dsimp only [F]; rw [base_product_full hu hv,if_neg hn.symm,mul_zero]
    · exact fun hn => False.elim (hn hu)
  rw [replace,diag] at L
  exact L

theorem ordinary_tail {W d : ℕ} (hW : W≠0) (hd : 0<d)
    (roots : Roots ι T (preMod W (d+1))) (inj : ∀ p,Function.Injective (roots p))
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B) (hy : ∀ r∈support T (preMod W (d+1)),|y r|≤B) :
    let P := preMod W (d+1)
    let c := (Fintype.card ι:ℝ)^2
    |modelMean full (fun x => Z roots y x ^ 2)-diagonal y T P| ≤
      B^2*(sieveMass P T)^(Fintype.card ι)*(c*Real.exp c/d) := by
  intro P c
  have hp (p : PrimeIndex T P) : 3≤p.val := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  exact (ordinary_off_diagonal roots inj hp hB hy).trans
    (mul_le_mul_of_nonneg_left (sieve_euler_tail (T:=T) hW hd (sq_nonneg (Fintype.card ι:ℝ)))
      (mul_nonneg (sq_nonneg _) (pow_nonneg (sum_nonneg fun _ _ => by positivity) _)))

end
end Erdos287GapTheory.AffineSieve.Ordinary
