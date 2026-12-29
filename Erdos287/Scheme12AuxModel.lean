import Erdos287.Scheme11EulerTail

/-! The auxiliary coordinate may use a prime already carried by an ordinary site.
We keep both factors at that prime and set only the reference diagonal to zero. -/
namespace Erdos287.Scheme12AuxModel
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned
open scoped Classical
noncomputable section

abbrev Label (ι : Type*) := Option ι × Bool
abbrev Sites (ι : Type*) := Option (Option ι)
abbrev Active (ι : Type*) := Remaining (none : Sites ι)
variable {ι : Type*} {T P : ℕ}

def site (i : Option ι) : Active ι := ⟨some i,by simp⟩

def single : Label ι → Option (Active ι)
  | (none,false) => none
  | (some i,false) => some (site (some i))
  | (_,true) => some (site none)

def collision : Label ι → Bool
  | (some _,true) => true
  | _ => false

def atom (r : Roots (Sites ι) T P) (p : PrimeIndex T P) (i : Option ι) (x : Residues p) :=
  chi (p:=p) (r p (some i)) x / ((p.val:ℝ)-1)

def factor (r : Roots (Sites ι) T P) (p : PrimeIndex T P) (a : Label ι) (x : Residues p) :=
  (match a.1 with
    | none => 1
    | some i => atom r p (some i) x) * (if a.2 then atom r p none x else 1)

def gram (r : Roots (Sites ι) T P) (p : PrimeIndex T P) (a b : Label ι) :=
  (∑ x∈sifted r none p, factor r p a x * factor r p b x) / ((sifted r none p).card:ℝ)

def base (p : PrimeIndex T P) (a b : Label ι) : ℝ :=
  if collision a || collision b then 0 else pairedBase p (single a,single b)

private theorem error_entry {t : ℝ} (ht : 2 ≤ t) (a b : Option (Active ι)) :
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

private theorem atom_bound (r : Roots (Sites ι) T P) (p : PrimeIndex T P)
    (ht : 2 ≤ (p.val:ℝ)-1) (i : Option ι) (x : Residues p) : |atom r p i x| ≤ 1 := by
  have t : 0 < (p.val:ℝ)-1 := by linarith
  rw [atom,chi,abs_div,abs_of_pos t,div_le_one t,abs_le]
  split <;> constructor <;> linarith

private theorem factor_bound (r : Roots (Sites ι) T P) (p : PrimeIndex T P)
    (ht : 2 ≤ (p.val:ℝ)-1) (a : Label ι) (x : Residues p) : |factor r p a x| ≤ 1 := by
  rw [factor,abs_mul]
  apply mul_le_one₀ _ (abs_nonneg _)
  · split <;> first | exact atom_bound r p ht _ x | simp
  · split <;> first | exact atom_bound r p ht _ x | simp

theorem collision_bound (r : Roots (Sites ι) T P) (inj : ∀ p,Function.Injective (r p))
    (p : PrimeIndex T P) (ht : 2 ≤ (p.val:ℝ)-1) (i : ι) (b : Label ι) :
    |gram r p (some i,true) b| ≤ 3/((p.val:ℝ)-1)^2 := by
  let t := (p.val:ℝ)-1
  have tp : 0<t := by dsimp [t]; linarith
  have card : ((sifted r none p).card:ℝ) = t := by
    simp [sifted,t,ZMod.card,Nat.cast_sub (mem_filter.mp p.property).2.1.one_le]
  have mem (j : Option ι) : r p (some j) ∈ sifted r none p :=
    mem_erase.mpr ⟨fun h => by simpa using inj p h,mem_univ _⟩
  have point (x : Residues p) :
      |factor r p (some i,true) x * factor r p b x| ≤
        1/t^2 + (if x=r p (some (some i)) then 1/t else 0) +
          (if x=r p (some none) then 1/t else 0) := by
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (factor_bound r p ht b x)).trans
    change |atom r p (some i) x * atom r p none x| ≤ _
    rw [abs_mul]
    have miss (j : Option ι) (h : x≠r p (some j)) : |atom r p j x| = 1/t := by
      simp only [atom,chi,if_neg h,sub_zero]; exact abs_of_pos (by change 0<1/t; positivity)
    by_cases hi : x=r p (some (some i))
    · have hj : x≠r p (some none) := fun h => by simpa using inj p (hi.symm.trans h)
      rw [if_pos hi,if_neg hj,miss _ hj]
      exact (mul_le_of_le_one_left (by positivity) (atom_bound r p ht _ x)).trans
        (by linarith [show 0<1/t^2 by positivity])
    rw [if_neg hi,miss _ hi]
    split
    · exact (mul_le_of_le_one_right (by positivity) (atom_bound r p ht _ x)).trans
        (by linarith [show 0<1/t^2 by positivity])
    · rename_i hj; rw [miss _ hj,add_zero,add_zero,div_mul_div_comm,one_mul,pow_two]
  rw [gram,abs_div,card,abs_of_pos tp,div_le_iff₀ tp]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => point x)).trans
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card,sum_ite_eq',mem,if_true]
  change _ ≤ 3/t^2*t
  exact le_of_eq (by field_simp; ring)

variable [Fintype ι]

set_option maxHeartbeats 1200000 in
theorem local_gram_bound (r : Roots (Sites ι) T P) (inj : ∀ p,Function.Injective (r p))
    (p : PrimeIndex T P) (ht : 2 ≤ (p.val:ℝ)-1) (a b : Label ι) :
    |gram r p a b - base p a b| ≤ 3/((p.val:ℝ)-1)^2 := by
  by_cases ha : collision a = true
  · simp only [base,ha,Bool.true_or,if_true,sub_zero]
    rcases a with ⟨_|i,_|_⟩ <;> simp [collision] at ha
    exact collision_bound r inj p ht i b
  by_cases hb : collision b = true
  · simp only [base,hb,Bool.or_true,if_true,sub_zero]
    rw [show gram r p a b = gram r p b a by simp [gram,mul_comm]]
    rcases b with ⟨_|i,_|_⟩ <;> simp [collision] at hb
    exact collision_bound r inj p ht i a
  have eq (z : Label ι) (hz : ¬collision z=true) (x : Residues p) :
      factor r p z x = sampled r none p (single z) x := by
    rcases z with ⟨_|i,_|_⟩ <;> simp [factor,single,sampled,site,atom,collision] at hz ⊢
  have h := sampled_gram r inj none p (single a) (single b)
  unfold gram
  simp_rw [eq a ha, eq b hb]
  rw [h,base,if_neg (by simp [ha,hb]),add_sub_cancel_left]
  exact error_entry ht _ _


theorem local_mass (r : Roots (Sites ι) T P) (inj : ∀ p,Function.Injective (r p))
    (p : PrimeIndex T P) (ht : 2 ≤ (p.val:ℝ)-1) :
    (∑ z : Label ι × Label ι, |gram r p z.1 z.2 - base p z.1 z.2|) ≤
      12*((Fintype.card ι:ℝ)+2)^2/((p.val:ℝ)-1)^2 := by
  apply (sum_le_sum (fun z _ => local_gram_bound r inj p ht z.1 z.2)).trans
  simp only [sum_const,card_univ,Label,Fintype.card_prod,Fintype.card_option,
    Fintype.card_bool,nsmul_eq_mul]
  push_cast
  have t : 0 < (p.val:ℝ)-1 := by linarith
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]

section Tensor
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

omit [Fintype I] in
private theorem prod_diff (g b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (S : Finset I) :
    |(∏ i ∈ S,g i) - ∏ i ∈ S,b i| ≤ (∏ i ∈ S,(b i + |g i - b i|)) - ∏ i ∈ S,b i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    let G := ∏ j∈S,g j
    let B := ∏ j∈S,b j
    let D := ∏ j∈S,(b j+|g j-b j|)
    have hB : 0≤B := prod_nonneg (fun j _ => hb j)
    have hG : |G| ≤ D := by
      change |G-B| ≤ D-B at ih
      linarith only [ih,abs_sub_abs_le_abs_sub G B,abs_of_nonneg hB]
    change |g i*G-b i*B| ≤ (b i+|g i-b i|)*D-b i*B
    rw [show g i*G-b i*B=(g i-b i)*G+b i*(G-B) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hb i)]
    apply (add_le_add (mul_le_mul_of_nonneg_left hG (abs_nonneg (g i-b i)))
      (mul_le_mul_of_nonneg_left ih (hb i))).trans
    change _ + b i*(D-B) ≤ _
    exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
private theorem tensor_major (a : A) (w : (I → A) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (del : ∀ x i, w x ≤ w (Function.update x i a))
    (b e : I → A → ℝ) (hb : ∀ i z, 0 ≤ b i z) (he : ∀ i z, 0 ≤ e i z)
    (unit : ∀ i, b i a = 1) (c : I → ℝ) (hc : ∀ i, (∑ z,e i z) ≤ c i)
    (s : Finset I) :
    (∑ x : I → A, w x * ∏ i, (b i (x i) + if i∈s then e i (x i) else 0)) ≤
      (∏ i∈s,(1+c i)) * ∑ x : I → A, w x * ∏ i,b i (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have pc : 0 ≤ c i := (sum_nonneg (fun z _ => he i z)).trans (hc i)
    rw [prod_insert hi,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+c i))
    let f := Equiv.piSplitAt i (fun _ => A)
    rw [← f.symm.sum_comp,← f.symm.sum_comp (fun x =>
      w x * ∏ j,(b j (x j)+if j∈s then e j (x j) else 0)),
      Fintype.sum_prod_type_right,Fintype.sum_prod_type_right,mul_sum]
    apply sum_le_sum; intro y _
    let v := fun z : A => f.symm (z,y)
    let R := ∏ j∈univ.erase i,(b j (v a j)+if j∈s then e j (v a j) else 0)
    have pr : 0 ≤ R := prod_nonneg (fun j _ => add_nonneg (hb j _) (by split; exact he j _; exact le_rfl))
    have same (z : A) (j : I) (hj : j ≠ i) : v z j = v a j := by
      simp [v,f,Equiv.piSplitAt_symm_apply,hj]
    have self (z : A) : v z i = z := by simp [v,f,Equiv.piSplitAt_symm_apply]
    have del' (z : A) : w (v z) ≤ w (v a) := by
      have hh : Function.update (v z) i a = v a := by
        ext j
        by_cases hj : j=i
        · subst j; rw [Function.update_self,self]
        · rw [Function.update_of_ne hj,same z j hj]
      exact (del (v z) i).trans_eq (congrArg w hh)
    have factor (z : A) (t : Finset I) (ht : ∀ j, j ≠ i → (j ∈ t ↔ j∈s)) :
        (∏ j,(b j (v z j)+if j∈t then e j (v z j) else 0)) =
          (b i z+if i∈t then e i z else 0)*R := by
      rw [← mul_prod_erase _ _ (mem_univ i),self]
      congr 1
      apply prod_congr rfl
      intro j hj
      have hn := (mem_erase.mp hj).1
      simp only [same z j hn,ht j hn]
    have left (z : A) := factor z (insert i s) (fun j hj => by simp [hj])
    have right (z : A) := factor z s (fun _ _ => Iff.rfl)
    change (∑ z, w (v z) * ∏ j,(b j (v z j)+if j∈insert i s then e j (v z j) else 0)) ≤
      (1+c i)*∑ z, w (v z) * ∏ j,(b j (v z j)+if j∈s then e j (v z j) else 0)
    simp only [left,right,mem_insert_self,hi,if_true,if_false,add_zero,add_mul,mul_add,sum_add_distrib,
      one_mul]
    apply add_le_add le_rfl
    have lower : w (v a) * R ≤ ∑ z,w (v z)*(b i z*R) := by
      simpa only [unit,one_mul] using single_le_sum
        (f:=fun z => w (v z)*(b i z*R)) (fun z _ => mul_nonneg (hw _) (mul_nonneg (hb _ _) pr)) (mem_univ a)
    apply le_trans _ (mul_le_mul_of_nonneg_left lower pc)
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc i) (mul_nonneg (hw (v a)) pr))
    rw [sum_mul]; apply sum_le_sum; intro z _
    rw [show e i z*(w (v a)*R)=w (v a)*(e i z*R) by ring]
    exact mul_le_mul_of_nonneg_right (del' z) (mul_nonneg (he i z) pr)

/-- A deletion-stable majorant allows arbitrary product cutoffs on the two sites. -/
theorem tensor_error (a : A) (f w : (I → A) → ℝ) (hw : ∀ x, |f x| ≤ w x)
    (del : ∀ x i, w x ≤ w (Function.update x i a))
    (b g : I → A → ℝ) (hb : ∀ i z, 0 ≤ b i z) (unit : ∀ i, b i a = 1)
    (c : I → ℝ) (hc : ∀ i, (∑ z, |g i z-b i z|) ≤ c i) :
    |(∑ x, f x * ∏ i,g i (x i)) - ∑ x, f x * ∏ i,b i (x i)| ≤
      ((∏ i, (1+c i))-1) * ∑ x,w x * ∏ i,b i (x i) := by
  have wp (x) := (abs_nonneg _).trans (hw x)
  have maj := tensor_major a w wp del b (fun i z => |g i z-b i z|) hb
    (fun _ _ => abs_nonneg _) unit c hc univ
  simp only [mem_univ,if_true] at maj
  rw [← sum_sub_distrib,sub_mul,one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sub_le_sub_right maj (∑ x,w x * ∏ i,b i (x i)))
  rw [← sum_sub_distrib]
  apply sum_le_sum; intro x _
  rw [← mul_sub,abs_mul,← mul_sub]
  exact mul_le_mul (hw x) (prod_diff (fun i => g i (x i)) (fun i => b i (x i))
    (fun i => hb i _) univ) (abs_nonneg _) (wp x)
end Tensor

abbrev Assign (ι : Type*) (T P : ℕ) := PrimeIndex T P → Label ι × Label ι

def zeroPair (ι : Type*) : Label ι × Label ι := ((none,false),(none,false))

theorem tensor_tail {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    (r : Roots (Sites ι) T (preMod W (d+1))) (inj : ∀ p,Function.Injective (r p))
    (f w : Assign ι T (preMod W (d+1)) → ℝ) (hw : ∀ x, |f x| ≤ w x)
    (del : ∀ x p, w x ≤ w (Function.update x p (zeroPair ι)))
    (cap : 12*((Fintype.card ι:ℝ)+2)^2 ≤ d) :
    let c := 12*((Fintype.card ι:ℝ)+2)^2
    |(∑ x, f x * ∏ p,gram r p (x p).1 (x p).2) -
      ∑ x, f x * ∏ p,base p (x p).1 (x p).2| ≤
      2*c/d * ∑ x,w x * ∏ p,base p (x p).1 (x p).2 := by
  intro c
  let Q := PrimeIndex T (preMod W (d+1))
  have large (p : Q) : 2 ≤ (p.val:ℝ)-1 := by
    have hp : 3 ≤ p.val := by
      obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
      by_contra! hn
      exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
    have h : (3:ℝ) ≤ p.val := by exact_mod_cast hp
    linarith
  let b := fun (p : Q) (z : Label ι × Label ι) => base p z.1 z.2
  have hb (p : Q) (z) : 0 ≤ b p z := by
    have h : 0 < (p.val:ℝ)-1 := by linarith [large p]
    dsimp only [b,base,pairedBase,ordinaryLabel]
    split_ifs <;> positivity
  have unit (p : Q) : b p (zeroPair ι) = 1 := by
    simp [b,zeroPair,base,collision,pairedBase,single,ordinaryLabel]
  apply (tensor_error (zeroPair ι) f w hw del b
    (fun p z => gram r p z.1 z.2) hb unit (fun p => c/((p.val:ℝ)-1)^2)
    (fun p => local_mass r inj p (large p))).trans
  exact mul_le_mul_of_nonneg_right
    (Scheme11Euler.sieve_euler_tail (T:=T) hW hd (by positivity) cap)
    (sum_nonneg (fun x _ => mul_nonneg ((abs_nonneg _).trans (hw x))
      (prod_nonneg (fun p _ => hb p _))))

abbrev Word (ι : Type*) (T P : ℕ) := PrimeIndex T P → Label ι

def kernel (r : Roots (Sites ι) T P) (y : Word ι T P → ℝ) (x : Sample T P) : ℝ :=
  ∑ u, y u * ∏ p, factor r p (u p) (x p)

def quadratic (y : Word ι T P → ℝ) (x : Assign ι T P) : ℝ :=
  y (fun p => (x p).1) * y (fun p => (x p).2)

theorem square_gram (r : Roots (Sites ι) T P) (y : Word ι T P → ℝ) :
    modelMean (sifted r none) (fun x => kernel r y x ^ 2) =
      ∑ z, quadratic y z * ∏ p, gram r p (z p).1 (z p).2 := by
  let e : (Word ι T P × Word ι T P) ≃ Assign ι T P :=
    ⟨fun uv p => (uv.1 p,uv.2 p),fun z => (fun p => (z p).1,fun p => (z p).2),
      fun _ => rfl,fun _ => rfl⟩
  let K := fun (z : Assign ι T P) (x : Sample T P) =>
    ∏ p, factor r p (z p).1 (x p) * factor r p (z p).2 (x p)
  have pt (x : Sample T P) :
      kernel r y x ^ 2 = ∑ z, quadratic y z * K z x := by
    rw [← e.sum_comp,Fintype.sum_prod_type,kernel,pow_two,sum_mul]
    apply sum_congr rfl; intro u _
    rw [mul_sum]
    apply sum_congr rfl; intro v _
    dsimp only [e,Equiv.coe_fn_mk,quadratic,K]
    rw [prod_mul_distrib]; ring
  unfold modelMean
  simp_rw [pt]
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl; intro z _
  rw [← mul_sum]
  simp only [gram,prod_div_distrib,Finset.prod_univ_sum]
  dsimp only [K]; ring

/-- In the actual one-root-conditioned sample space the square has an error
measured against the reference diagonal of the majorant. -/
theorem square_tail {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    (r : Roots (Sites ι) T (preMod W (d+1))) (inj : ∀ p,Function.Injective (r p))
    (y : Word ι T (preMod W (d+1)) → ℝ) (w : Assign ι T (preMod W (d+1)) → ℝ)
    (hw : ∀ x, |quadratic y x| ≤ w x)
    (del : ∀ x p, w x ≤ w (Function.update x p (zeroPair ι)))
    (cap : 12*((Fintype.card ι:ℝ)+2)^2 ≤ d) :
    let c := 12*((Fintype.card ι:ℝ)+2)^2
    |modelMean (sifted r none) (fun x => kernel r y x ^ 2) -
      ∑ x, quadratic y x * ∏ p,base p (x p).1 (x p).2| ≤
      2*c/d * ∑ x,w x * ∏ p,base p (x p).1 (x p).2 := by
  rw [square_gram]
  exact tensor_tail hW hd r inj (quadratic y) w hw del cap


def refWeight (p : PrimeIndex T P) : Label ι → ℝ
  | (none,false) => 1
  | (some _,true) => 0
  | _ => ((p.val:ℝ)-1)⁻¹

omit [Fintype ι] in
theorem base_diagonal (p : PrimeIndex T P) (a b : Label ι) :
    base p a b = if a=b then refWeight p a else 0 := by
  rcases a with ⟨_|i,_|_⟩ <;> rcases b with ⟨_|j,_|_⟩ <;>
    simp [base,refWeight,collision,pairedBase,ordinaryLabel,single,site,Subtype.ext_iff]

theorem reference_sum (w : Assign ι T P → ℝ) :
    (∑ x,w x * ∏ p,base p (x p).1 (x p).2) =
      ∑ u : Word ι T P,w (fun p => (u p,u p)) * ∏ p,refWeight p (u p) := by
  let e : (Word ι T P × Word ι T P) ≃ Assign ι T P :=
    ⟨fun uv p => (uv.1 p,uv.2 p),fun z => (fun p => (z p).1,fun p => (z p).2),
      fun _ => rfl,fun _ => rfl⟩
  rw [← e.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl; intro u _
  rw [sum_eq_single u]
  · dsimp only [e,Equiv.coe_fn_mk]
    simp only [base_diagonal,if_true]
  · intro v _ hn
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hn.symm
    rw [prod_eq_zero (mem_univ p) (by dsimp only [e,Equiv.coe_fn_mk]; rw [base_diagonal,if_neg hp]),mul_zero]
  · simp

end
end Erdos287.Scheme12AuxModel
