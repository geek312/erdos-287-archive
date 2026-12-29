import Erdos287.Scheme11DoubleSifted

/-! Product laws mixing a one-root and a two-root exclusion at each
prime. The erasures are fixed, while the mixing parameter may vary. -/
namespace Erdos287.Scheme12Mixture
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned Ordinary
open Scheme11Pair (Marks doubleSifted corr localPair)
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}
variable {roots : Roots ι T P}

def oneSet (M : Marks roots) (p : PrimeIndex T P) : Finset (Residues p) :=
  univ.erase (M.a p)

def oneGram (M : Marks roots) (u v : ι → ℕ) (p : PrimeIndex T P) :=
  (∑ x∈oneSet M p, localValue roots u p x*localValue roots v p x)/
    ((oneSet M p).card:ℝ)

def correction (t a : ℝ) (z : PairLabel ι) := (1-a)*pairedError t z + a*corr t z

def prob (M : Marks roots) (a : ℝ) (p : PrimeIndex T P) (x : Residues p) :=
  (1-a)/((oneSet M p).card:ℝ) +
    (if x ≠ M.b p then a/((doubleSifted M p).card:ℝ) else 0)

def mixGram (M : Marks roots) (a : ℝ) (u v : ι → ℕ) (p : PrimeIndex T P) :=
  ∑ x∈oneSet M p, prob M a p x * (localValue roots u p x*localValue roots v p x)

def mixMean (M : Marks roots) (a : PrimeIndex T P → ℝ) (f : Sample T P → ℝ) :=
  ∑ x∈Fintype.piFinset (oneSet M), (∏ p,prob M (a p) p (x p)) * f x

omit [Fintype ι] [DecidableEq ι] in
theorem mixture_law (M : Marks roots) (p : PrimeIndex T P) (a : ℝ) (f : Residues p → ℝ) :
    (∑ x∈oneSet M p,prob M a p x * f x) =
      (1-a)*((∑ x∈oneSet M p,f x)/((oneSet M p).card:ℝ)) +
        a*((∑ x∈doubleSifted M p,f x)/((doubleSifted M p).card:ℝ)) := by
  have eq : ((oneSet M p).filter (fun x => x ≠ M.b p)) = doubleSifted M p := by
    ext x; simp [oneSet,doubleSifted,and_comm]
  simp only [prob,add_mul,sum_add_distrib,ite_mul,zero_mul,← sum_filter,eq,← mul_sum]
  ring

def mixRate (t r : ℝ) := r*(t-1)/(t-r)

theorem contracted_law {t r : ℝ} (ht : 3 ≤ t) (hr : 0 ≤ r) (hu : r ≤ 1) :
    0 ≤ mixRate t r ∧ mixRate t r ≤ 1 ∧
    (1-mixRate t r)/t = (1-r)/(t-r) ∧
    (1-mixRate t r)/t + mixRate t r/(t-1) = 1/(t-r) := by
  have h : 0 < t-r := by linarith
  have h' : 0 < t-1 := by linarith
  have h'' : 0 < t := by linarith
  unfold mixRate
  refine ⟨by positivity, (div_le_one h).mpr ?_,?_,?_⟩
  · nlinarith
  · field_simp; ring
  · field_simp; ring

omit [Fintype ι] [DecidableEq ι] in
private theorem strip (M : Marks roots) (p : PrimeIndex T P) (f : Residues p → ℝ) :
    ∑ x ∈ oneSet M p, f x = (∑ x, f x) - f (M.a p) := by
  rw [oneSet,
    sum_erase_eq_sub (mem_univ _)]

set_option maxHeartbeats 1200000 in
theorem one_gram (M : Marks roots) (inj : ∀ p,Function.Injective (roots p)) {u v : ι→ℕ}
    (hu : u∈support T P) (hv : v∈support T P) (p : PrimeIndex T P) (hp : 3≤p.val) :
    oneGram M u v p = pairedBase p (owner u p,owner v p)+pairedError ((p.val:ℝ)-1) (owner u p,owner v p) := by
  have hq : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  have t : (p.val:ℝ)-1 ≠ 0 := by linarith
  have cp : ((oneSet M p).card:ℝ) = p.val-1 := by
    simpa [ZMod.card] using strip M p (fun _ => 1)
  have single (i : ι) : (∑ x ∈ oneSet M p,chi (p:=p) (roots p i) x)= -1 := by
    rw [strip]
    simp [chi,sum_sub_distrib,ZMod.card,(M.outside p i).1.symm]
  have double (i j : ι) : (∑ x ∈ oneSet M p,chi (p:=p) (roots p i) x *
      chi (p:=p) (roots p j) x) =
      (if i=j then (p.val:ℝ)*((p.val:ℝ)-1) else -(p.val:ℝ)) - 1 := by
    rw [strip,summed_chi]
    simp [chi,(inj p).eq_iff,(M.outside p i).1.symm,
      (M.outside p j).1.symm]
  unfold oneGram
  simp_rw [value_owner roots hu,value_owner roots hv]
  cases a : owner u p with
  | none =>
    cases b : owner v p <;>
      simp [sampledFull,pairedBase,pairedError,ordinaryLabel,← Finset.sum_div,single,cp,t]
    field_simp
  | some i =>
    cases b : owner v p with
    | none =>
      simp [sampledFull,pairedBase,pairedError,← Finset.sum_div,single,cp]
      field_simp
    | some j =>
      simp only [sampledFull,div_mul_div_comm,← Finset.sum_div,double,cp]
      by_cases eq : i=j <;> simp [pairedBase,pairedError,ordinaryLabel,eq] <;>
        field_simp <;> ring

omit [Fintype ι] in
theorem double_entry {t : ℝ} (ht : 3 ≤ t) (z : PairLabel ι) : |corr t z| ≤ 3/t^2 := by
  have tp : 0 < t := by linarith
  have tm : 0 < t-1 := by linarith
  exact (by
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
        nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)])

omit [Fintype ι] in
private theorem error_entry {t : ℝ} (ht : 2 ≤ t) (a b : Option ι) :
    |pairedError t (a,b)| ≤ 3/t^2 := by
  have h : 0<t := by linarith
  have u : |-1/t^2| ≤ 3/t^2 := by
    rw [abs_div,abs_neg,abs_one,abs_of_pos (by positivity : 0<t^2)]
    gcongr; norm_num
  rcases a with _|i <;> rcases b with _|j
  · simp only [pairedError,abs_zero]; positivity
  · exact u
  · exact u
  · rw [pairedError]; split
    · rw [abs_div,abs_of_pos (by linarith : 0<t-1),abs_of_pos (by positivity : 0<t^3)]
      field_simp; linarith
    · rw [abs_div,abs_neg,abs_of_pos (by linarith : 0<t+2),abs_of_pos (by positivity : 0<t^3)]
      field_simp; linarith


omit [Fintype ι] in
theorem entry {t a : ℝ} (ht : 3 ≤ t) (ha : 0 ≤ a ∧ a ≤ 1) (z : PairLabel ι) :
    |correction t a z| ≤ 3/t^2 := by
  rcases z with ⟨i,j⟩
  unfold correction
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha.2),abs_of_nonneg ha.1]
  apply (add_le_add (mul_le_mul_of_nonneg_left (error_entry (by linarith : 2 ≤ t) i j)
    (sub_nonneg.mpr ha.2)) (mul_le_mul_of_nonneg_left (double_entry ht (i,j)) ha.1)).trans
  exact le_of_eq (by ring)

theorem corr_mass {t a : ℝ} (ht : 3 ≤ t) (ha : 0 ≤ a ∧ a ≤ 1) :
    (∑ z : PairLabel ι, |correction t a z|) ≤ 3*((Fintype.card ι:ℝ)+1)^2/t^2 := by
  refine (sum_le_sum fun z _ => entry ht ha z).trans ?_
  simp only [sum_const,card_univ,PairLabel,Fintype.card_prod,Fintype.card_option,nsmul_eq_mul]
  push_cast; exact le_of_eq (by ring)

theorem local_gram (M : Marks roots) (inj : ∀ p,Function.Injective (roots p)) (a : ℝ)
    {u v : ι→ℕ} (hu : u∈support T P) (hv : v∈support T P)
    (p : PrimeIndex T P) (hp : 3≤p.val) :
    mixGram M a u v p = pairedBase p (owner u p,owner v p)+
      correction ((p.val:ℝ)-1) a (owner u p,owner v p) := by
  unfold mixGram
  rw [mixture_law]
  change (1-a)*oneGram M u v p + a*localPair M u v p = _
  rw [one_gram M inj hu hv p hp,Scheme11Pair.local_gram M inj hu hv p hp,correction]
  ring

theorem pair_gram (M : Marks roots) (a : PrimeIndex T P → ℝ) (y : (ι→ℕ)→ℝ) :
    mixMean M a (fun x => Z roots y x ^ 2) =
      ∑ u∈support T P, ∑ v∈support T P,
        (y u*y v)*∏ p,mixGram M (a p) u v p := by
  classical
  let S := support (ι:=ι) T P
  let Y := y
  let s := oneSet M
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
  unfold mixMean
  have ex (x : Sample T P) (hx : x∈Fintype.piFinset s) :
      (∏ p,prob M (a p) p (x p))*Z roots y x ^ 2 =
      ∑ u∈S,∑ v∈S,(Y u*Y v)*((∏ p,prob M (a p) p (x p))*K u v x) := by
    rw [pt x hx]
    simp only [mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [sum_congr rfl ex,sum_comm]
  apply sum_congr rfl; intro u _
  rw [sum_comm]
  apply sum_congr rfl; intro v _
  simp only [mixGram,Finset.prod_univ_sum,Finset.mul_sum]
  apply sum_congr rfl; intro x _
  dsimp only [K,Y]
  simp only [prod_mul_distrib]

theorem pair_off_diagonal (M : Marks roots) (inj : ∀ p,Function.Injective (roots p))
    (a : PrimeIndex T P → ℝ) (ha : ∀ p, 0 ≤ a p ∧ a p ≤ 1)
    (hp : ∀ p : PrimeIndex T P, 4≤p.val)
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B) (hy : ∀ r∈support T P,|y r|≤B) :
    let l := Fintype.card ι
    let c := 3*((l:ℝ)+1)^2
    let G := sieveMass P T
    |mixMean M a (fun x => Z roots y x ^ 2)-diagonal y T P| ≤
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
  have L := labeled_euler_bound S w (sq_nonneg B) hw bound (fun p => by have := hp p; omega)
    (fun p z => correction ((p.val:ℝ)-1) (a p) z) (fun p => corr_mass (by
      have h : (4:ℝ) ≤ p.val := by exact_mod_cast hp p
      linarith) (ha p))
  rw [pair_gram M a y]
  have sum_rule (f : (PrimeIndex T P→PairLabel ι)→ℝ) :
      (∑ a∈S,w a*f a) = ∑ u∈U,∑ v∈U,Y u*Y v*f (F (u,v)) := by
    rw [sum_image injF,sum_product]
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [weightF u v hu hv]
  dsimp only at L
  rw [sum_rule (fun x => ∏ p, (pairedBase p (x p)+correction ((p.val:ℝ)-1) (a p) (x p))),
    sum_rule (fun a => ∏ p,pairedBase p (a p))] at L
  have gram (u v : ι→ℕ) (hu : u∈U) (hv : v∈U) :
      (∏ p,(pairedBase p (F (u,v) p)+correction ((p.val:ℝ)-1) (a p) (F (u,v) p))) =
      ∏ p,mixGram M (a p) u v p := prod_congr rfl fun p _ => (local_gram M inj (a p) hu hv p (by have := hp p; omega)).symm
  have replace : (∑ u∈U,∑ v∈U,Y u*Y v*(∏ p,(pairedBase p (F (u,v) p)+correction ((p.val:ℝ)-1) (a p) (F (u,v) p)))) =
      ∑ u∈U,∑ v∈U,Y u*Y v*∏ p,mixGram M (a p) u v p :=
    sum_congr rfl fun u hu => sum_congr rfl fun v hv => congrArg (_ * ·) (gram u v hu hv)
  have diag : (∑ u∈U,∑ v∈U,Y u*Y v*∏ p,pairedBase p (F (u,v) p))=diagonal y T P := by
    apply sum_congr rfl; intro u hu
    rw [sum_eq_single u]
    · dsimp only [F]; rw [base_product_full hu hu,if_pos rfl,pow_two]
    · intro v hv hn; dsimp only [F]; rw [base_product_full hu hv,if_neg hn.symm,mul_zero]
    · exact fun hn => False.elim (hn hu)
  rw [replace,diag] at L
  exact L


theorem mixture_tail {W d : ℕ} (hW : W ≠ 0) (hd : 2 ≤ d)
    {r : Roots ι T (preMod W (d+1))} (M : Marks r) (inj : ∀ p,Function.Injective (r p))
    (a : PrimeIndex T (preMod W (d+1)) → ℝ) (ha : ∀ p, 0 ≤ a p ∧ a p ≤ 1)
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0 ≤ B) (hy : ∀ u∈support T (preMod W (d+1)),|y u|≤B)
    (cap : 3*((Fintype.card ι:ℝ)+1)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 3*((Fintype.card ι:ℝ)+1)^2
    |mixMean M a (fun x => Z r y x ^ 2)-diagonal y T P| ≤
      B^2*(sieveMass P T)^(Fintype.card ι)*(2*c/d) := by
  intro P c
  have hp (p : PrimeIndex T P) : 4≤p.val := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  exact (pair_off_diagonal M inj a ha hp hB hy).trans
    (mul_le_mul_of_nonneg_left (Scheme11Euler.sieve_euler_tail (T:=T) hW (by omega : 0 < d) (by positivity) cap)
      (mul_nonneg (sq_nonneg _) (pow_nonneg (sum_nonneg fun _ _ => by positivity) _)))


omit [Fintype ι] [DecidableEq ι] in
theorem contracted_prob (M : Marks roots) (p : PrimeIndex T P) (hp : 4≤p.val)
    {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (x : Residues p) :
    let t := (p.val:ℝ)-1
    prob M (mixRate t r) p x = (if x=M.b p then 1-r else 1)/(t-r) := by
  intro t
  have h : (4:ℝ) ≤ p.val := by exact_mod_cast hp
  have cp : ((oneSet M p).card:ℝ) = t := by
    simp [oneSet,t,ZMod.card,Nat.cast_sub (by omega : 1 ≤ p.val)]
  have cp' : ((doubleSifted M p).card:ℝ) = t-1 := by
    have m : M.b p ∈ oneSet M p := mem_erase.mpr ⟨(M.sep p).symm,mem_univ _⟩
    change (((oneSet M p).erase (M.b p)).card:ℝ) = _
    rw [card_erase_of_mem m,Nat.cast_sub (card_pos.mpr ⟨_,m⟩),cp,Nat.cast_one]
  obtain ⟨_,_,a,b⟩ := contracted_law (show 3 ≤ t by unfold t; linarith) hr hu
  by_cases e : x=M.b p
  · rw [prob,cp,if_neg (not_not.mpr e),if_pos e,add_zero,a]
  · simp only [prob,cp,cp',if_neg e,if_pos e,b]

end
end Erdos287.Scheme12Mixture
