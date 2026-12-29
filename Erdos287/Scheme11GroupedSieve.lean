import Erdos287.Scheme10FarRosser
import Erdos287GapTheory.PrimeRemainder

/-! Finite double-marked Selberg--Rosser transform, with the actual
progression modulus and all bad-prime and collision tests. -/
namespace Erdos287.Scheme11Grouped
open Finset Erdos287GapTheory.AffineSieve LocalModel Chen.LinearSieve
open Scheme10Far (RosserCut rosser_dominates)
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → ℕ} {P T W D t n L U : ℕ} {i j : ι} {d e : ι → ℕ}

/-- Only radicals of the slopes and positive differences are needed. -/
structure System (A : ι → ℕ) (P : ℕ) : Prop where
  pos : 0 < P
  slope : ∀ x, 0 < A x
  distinct : Function.Injective A
  fixed : ∀ x p, Nat.Prime p → p ∣ A x → p ∣ P
  diff : ∀ x y, A y < A x → ∀ p, Nat.Prime p → p ∣ A x - A y → p ∣ P

omit [Fintype ι] [DecidableEq ι] in
theorem from_preMod (hw : 0 < W) (a : ∀ x, 0 < A x)
    (b : Function.Injective A) (c : ∀ x, A x ∣ W)
    (f : ∀ x y, A y < A x → A x - A y ∣ W) :
    System A (preMod W D) :=
  ⟨Nat.mul_pos (prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp) (primorial_pos _),a,b,
    fun x _ hp h => prime_dvd_preMod hp hw.ne' (Or.inl (h.trans (c x))),
    fun x y xy _ hp h => prime_dvd_preMod hp hw.ne' (Or.inl (h.trans (f x y xy)))⟩

private theorem unit_of_dvd {a z : ℕ} (hz : z ∣ a) : (a+1).Coprime z :=
  Nat.coprime_of_dvd fun _ hp u v => hp.not_dvd_one (by simpa using Nat.dvd_sub u (v.trans hz))

omit [Fintype ι] [DecidableEq ι] in
theorem separated (s : System A P) (hn : P ∣ n) :
    Pairwise fun x y => (form A x n).Coprime (form A y n) := by
  have aux (x y : ι) (h : A y < A x) : (form A x n).Coprime (form A y n) := by
    apply Nat.coprime_of_dvd
    intro p hp hx hy
    have e : p ∣ (A x - A y)*n := by
      simpa only [form,Nat.add_sub_add_right,Nat.sub_mul] using Nat.dvd_sub hx hy
    have pn : p ∣ n := (hp.dvd_mul.mp e).elim (fun u => (s.diff x y h p hp u).trans hn) id
    exact hp.not_dvd_one (by simpa [form] using Nat.dvd_sub hx (pn.trans (dvd_mul_left n (A x))))
  intro x y ne
  rcases lt_or_gt_of_ne (s.distinct.ne ne) with h|h
  · exact (aux y x h).symm
  · exact aux x y h

def cell (A d e : ι → ℕ) (j : ι) (P t n : ℕ) : Prop :=
  P ∣ n ∧ (∀ x, lcms d e x ∣ form A x n) ∧ t ∣ form A j n

def allowed (d e : ι → ℕ) (P t : ℕ) : Prop :=
  compatible (lcms d e) ∧ t.Coprime P ∧ t.Coprime (jointMod (d,e))

/-- In particular the Rosser divisor cannot share any prime with the
joint Selberg modulus, even before summing over n. -/
theorem cell_allowed (s : System A P) (hj : lcms d e j = 1)
    (h : cell A d e j P t n) : allowed d e P t := by
  obtain ⟨hp,hm,ht⟩ := h
  have sep := separated s hp
  refine ⟨fun x y ne => ((sep ne).of_dvd_left (hm x)).of_dvd_right (hm y),
    (unit_of_dvd (hp.trans (dvd_mul_left n (A j)))).of_dvd_left ht,?_⟩
  apply Nat.coprime_prod_right_iff.mpr
  intro x _
  change t.Coprime (lcms d e x)
  by_cases hx : j = x
  · rw [← hx,hj]; simp
  · exact ((sep hx).of_dvd_left ht).of_dvd_right (hm x)

private theorem joint_coprime (hd : d ∈ support T P) (he : e ∈ support T P) :
    (jointMod (d,e)).Coprime P := by
  apply Nat.coprime_prod_left_iff.mpr
  intro x _
  exact Nat.coprime_of_dvd fun p hp hi hpP => (hp.dvd_iff_not_coprime.mp hpP)
    ((mem_filter.mp ((lcm_factors hd he x).2 (Nat.mem_primeFactors.mpr
      ⟨hp,hi,(lcm_factors hd he x).1.ne_zero⟩))).2.2).symm

def modulus (d e : ι → ℕ) (P t : ℕ) := P * (jointMod (d,e) * t)

/-- One residue in the original variable; the residue after dilation
is primitive modulo the full modulus, including the slope. -/
theorem cell_crt (s : System A P) (hd : d ∈ support T P) (he : e ∈ support T P)
    (ne : i ≠ j) (hi : lcms d e i = 1) (hj : lcms d e j = 1)
    (ht : 0 < t) (ok : allowed d e P t) :
    0 < modulus d e P t ∧ ∃ v < modulus d e P t,
      (form A i v).Coprime (A i * modulus d e P t) ∧
      ∀ n, cell A d e j P t n ↔ n ≡ v [MOD modulus d e P t] := by
  let h := lcms d e
  let m := fun x => h x * if x = j then t else 1
  have mp : (∏ x, m x) = jointMod (d,e)*t := by
    unfold m
    rw [prod_mul_distrib]
    simp [jointMod,h]
  have mj : m j = t := by simp [m,h,hj]
  have mx (x : ι) (hx : x ≠ j) : m x = h x := by simp [m,hx]
  have mc : Pairwise fun x y => (m x).Coprime (m y) := by
    have a (x : ι) : t.Coprime (h x) := Nat.coprime_prod_right_iff.mp ok.2.2 x (mem_univ x)
    intro x y xy
    by_cases hx : x = j
    · subst x; rw [mj,mx y (Ne.symm xy)]; exact a y
    rw [mx x hx]
    by_cases hy : y = j
    · subst y; rw [mj]; exact (a x).symm
    rw [mx y hy]; exact ok.1 xy
  have cp : (∏ x,m x).Coprime P := by
    rw [mp]; exact (joint_coprime hd he).mul_left ok.2.1
  have ai (x : ι) : (A x).Coprime (m x) := by
    apply Nat.coprime_of_dvd
    intro p hp ha hm
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt
      (hm.trans (dvd_prod_of_mem m (mem_univ x))) (s.fixed x p hp ha)) cp
  have qp : 0 < P*∏ x, m x := by
    rw [mp]
    exact Nat.mul_pos s.pos (Nat.mul_pos
      (prod_pos fun x _ => Nat.pos_of_ne_zero (lcm_factors hd he x).1.ne_zero) ht)
  have law (u : ℕ) : cell A d e j P t u ↔ (P ∣ u ∧ ∀ x,m x ∣ form A x u) := by
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨a,fun x => ?_⟩
      by_cases hx : x = j
      · subst x; rwa [mj]
      rw [mx x hx]; exact b x
    · rintro ⟨a,b⟩
      refine ⟨a,fun x => (dvd_mul_right (h x) _).trans (b x),?_⟩
      simpa only [mj] using b j
  obtain ⟨z,hz⟩ := presieved_crt A m cp.symm ai mc
  let : NeZero (P * ∏ x,m x) := ⟨qp.ne'⟩
  have cl (u : ℕ) : cell A d e j P t u ↔ u ≡ z.val [MOD P * ∏ x,m x] := by
    rw [law,hz,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  have hit := (hz z.val).mpr (ZMod.natCast_zmod_val z)
  unfold modulus
  rw [← mp]
  refine ⟨qp,z.val,ZMod.val_lt z,?_,cl⟩
  apply Nat.Coprime.mul_right (unit_of_dvd (dvd_mul_right (A i) z.val))
  apply Nat.Coprime.mul_right (unit_of_dvd (hit.1.trans (dvd_mul_left z.val (A i))))
  apply Nat.coprime_prod_right_iff.mpr
  intro x _
  by_cases hx : i = x
  · rw [← hx,mx i ne]; simp [h,hi]
  exact (separated s hit.1 hx).of_dvd_right (hit.2 x)

/-- Slope cancellation with both the joint modulus and Rosser divisor. -/
theorem totient_split (s : System A P) (hd : d ∈ support T P) (he : e ∈ support T P)
    (ok : allowed d e P t) (i : ι) :
    (A i * modulus d e P t).totient =
      A i * (P.totient * ((jointMod (d,e)).totient * t.totient)) := by
  have a : (A i).primeFactors ⊆ P.primeFactors := by
    intro p hp
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,s.fixed i p pr div,s.pos.ne'⟩
  have b : P.Coprime (jointMod (d,e) * t) :=
    (joint_coprime hd he).symm.mul_right ok.2.1.symm
  have c : (A i).Coprime (jointMod (d,e) * t) := by
    apply Nat.coprime_of_dvd
    intro p hp ha ht
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (s.fixed i p hp ha) ht) b
  unfold modulus
  rw [← mul_assoc,phi_prime_modulus (s.slope i).ne' s.pos.ne' a (c.mul_left b),
    Nat.totient_mul ok.2.2.symm]

def row (A d e : ι → ℕ) (i j : ι) (P t L U : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ (Icc L U).filter (cell A d e j P t), f (form A i n)

omit [Fintype ι] [DecidableEq ι] in
private theorem dilate {v q a : ℕ} (ha : 0 < a) (L U : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ (Icc L U).filter (fun n => n ≡ v [MOD q]), f (a*n+1)) =
      ∑ p ∈ (Ioc (a*L) (a*U+1)).filter (fun p => p ≡ a*v+1 [MOD a*q]), f p := by
  refine sum_bij (fun n _ => a*n+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨h,hc⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left a lo),
      Nat.add_le_add_right (Nat.mul_le_mul_left a hi) 1⟩,(hc.mul_left' a).add_right 1⟩
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel h)
  · intro p hp
    obtain ⟨h,hc⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp h
    have hq : p-1 ≡ a*v [MOD a*q] := by
      apply Nat.ModEq.add_right_cancel' 1
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have dv : a ∣ p-1 := Nat.modEq_zero_iff_dvd.mp
      ((hq.of_dvd (dvd_mul_right a q)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a v)))
    let n := (p-1)/a
    have hn : a*n=p-1 := Nat.mul_div_cancel' dv
    refine ⟨n,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,Nat.ModEq.mul_left_cancel' ha.ne' (hn ▸ hq)⟩,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ ha; rw [hn]; omega
    · apply Nat.le_of_mul_le_mul_left _ ha; rw [hn]; omega
    · rw [hn]; omega

/-- The same reduced residue works for all interval endpoints and every
test function. Incompatible triples have identically zero sum. -/
theorem row_transform (s : System A P) (hd : d ∈ support T P) (he : e ∈ support T P)
    (ne : i ≠ j) (hi : lcms d e i = 1) (hj : lcms d e j = 1) (ht : 0 < t) :
    let M := A i * modulus d e P t
    (allowed d e P t → ∃ r < M, r.Coprime M ∧ ∀ L U f,
      row A d e i j P t L U f =
        ∑ p ∈ (Ioc (A i*L) (A i*U+1)).filter (fun p => p ≡ r [MOD M]), f p) ∧
    (¬allowed d e P t → ∀ L U f, row A d e i j P t L U f = 0) := by
  intro M
  constructor
  · intro ok
    obtain ⟨hq,v,_,hr,law⟩ := cell_crt s hd he ne hi hj ht ok
    refine ⟨form A i v % M,Nat.mod_lt _ (Nat.mul_pos (s.slope i) hq),?_,?_⟩
    · rw [Nat.Coprime,← Nat.gcd_rec,Nat.gcd_comm]; exact hr
    intro L U f
    unfold row
    simp_rw [law]
    unfold form
    rw [dilate (s.slope i)]
    apply sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro p _
    simp only [Nat.ModEq,Nat.mod_mod,M]
  · intro h L U f
    have no (n : ℕ) : ¬ cell A d e j P t n := fun hn => h (cell_allowed s hj hn)
    simp [row,no]

def marked (T P : ℕ) (i j : ι) :=
  (support T P).filter (fun d : ι → ℕ => d i = 1 ∧ d j = 1)

theorem erase_pair (s : System A P) (l : (ι → ℕ) → ℝ) (hn : T ≤ n)
    (hi : (form A i n).Prime) (hj : (form A j n).Prime) :
    weight A (support T P) l n = weight A (marked T P i j) l n := by
  unfold weight
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hout
  apply if_neg
  intro div
  have one (x : ι) (hp : (form A x n).Prime) : d x = 1 := by
    have hdx := (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hd).1 x)).2
    have lt : d x < form A x n :=
      Nat.lt_succ_of_le (hdx.trans (hn.trans (Nat.le_mul_of_pos_left n (s.slope x))))
    exact (hp.eq_one_or_self_of_dvd _ (div x)).resolve_right lt.ne
  exact hout (mem_filter.mpr ⟨hd,one _ hi,one _ hj⟩)

def coeff (R : RosserCut) (t : ℕ) : ℝ := rosserCoefficient R.P R.z true R.D t

theorem finite_cut (R : RosserCut) {v : ℕ} (hv : v ≠ 0) :
    R.sift v = ∑ t ∈ Icc 1 ⌊R.D⌋₊, if t ∣ v then coeff R t else 0 := by
  rw [← sum_filter]
  symm
  apply sum_subset
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hx).2,hv⟩
  · intro x hx hn
    have hl : R.D ≤ (x:ℝ) := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp hx).1 (Nat.pos_of_ne_zero hv),Nat.le_floor h.le⟩,(Nat.mem_divisors.mp hx).1⟩)
    exact rosserCoefficient_eq_zero_of_level R.P R.prime R.z true R.D R.level x hl

/-- The Rosser level costs exactly one extra modulus factor. -/
theorem modulus_budget (hd : d ∈ support T P) (he : e ∈ support T P)
    (ok : allowed d e P t) (R : RosserCut) (ht : t ∈ Icc 1 ⌊R.D⌋₊) (a : ℕ) :
    a * modulus d e P t ≤ a * (P * (T^2 * ⌊R.D⌋₊)) :=
  Nat.mul_le_mul_left a (Nat.mul_le_mul_left P
    (Nat.mul_le_mul (modulus_specs (v := (d,e)) hd he ok.1).2.1 (mem_Icc.mp ht).2))

def prime (v : ℕ) : ℝ := if v.Prime then 1 else 0
def presieve (P n : ℕ) : ℝ := if P ∣ n then 1 else 0

def transform (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T L U : ℕ) (R : RosserCut) (f : ℕ → ℝ) :=
  ∑ d ∈ marked T P i j, ∑ e ∈ marked T P i j, ∑ t ∈ Icc 1 ⌊R.D⌋₊,
    l d * l e * coeff R t * row A d e i j P t L U f

set_option maxHeartbeats 900000 in
theorem transform_identity (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T L U : ℕ) (R : RosserCut) (f : ℕ → ℝ) :
    (∑ n ∈ Icc L U, presieve P n * weight A (marked T P i j) l n *
      R.sift (form A j n) * f (form A i n)) = transform A l i j P T L U R f := by
  have cut (n : ℕ) := finite_cut R (show form A j n ≠ 0 from Nat.succ_ne_zero _)
  simp_rw [quadratic_expansion,Finset.mul_sum,Finset.sum_mul,cut,Finset.mul_sum,Finset.sum_mul]
  unfold transform
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold row
  rw [sum_filter,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [lcm_conditions,cell,lcms,presieve]
  split_ifs <;> simp_all

theorem double_marked_majorant (s : System A P) (l : (ι → ℕ) → ℝ) (i j : ι)
    (R : RosserCut) (hT : T ≤ L) (hR : R.D ≤ L) (U : ℕ) :
    (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n *
      prime (form A i n) * prime (form A j n)) ≤ transform A l i j P T L U R prime := by
  rw [← transform_identity]
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_Icc.mp hn).1
  have hr : prime (form A j n) ≤ R.sift (form A j n) :=
    rosser_dominates _ _ (hR.trans (Nat.cast_le.mpr
      (hn'.trans ((Nat.le_mul_of_pos_left n (s.slope j)).trans (Nat.le_succ _)))))
  have eq : weight A (support T P) l n * prime (form A i n) * prime (form A j n) =
      weight A (marked T P i j) l n * prime (form A i n) * prime (form A j n) := by
    by_cases a : (form A i n).Prime
    · by_cases b : (form A j n).Prime
      · rw [erase_pair s l (hT.trans hn') a b]
      · simp [prime,b]
    · simp [prime,a]
  have nn : 0 ≤ presieve P n * weight A (marked T P i j) l n := by
    unfold presieve weight
    split <;> positivity
  have pr : 0 ≤ prime (form A i n) := by unfold prime; split <;> norm_num
  rw [mul_assoc,mul_assoc,← mul_assoc (weight _ _ _ _),eq, mul_assoc (weight _ _ _ _),
    ← mul_assoc,← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr nn) pr

open Erdos287GapTheory ElliottHalberstamConjecture

private theorem interval_count {a b M r : ℕ} (hab : a ≤ b) :
    (∑ p ∈ (Ioc a b).filter (fun p => p ≡ r [MOD M]), prime p) +
      (a.primeCountingMod M r : ℝ) = b.primeCountingMod M r := by
  let pred := fun p : ℕ => p.Prime ∧ (p:ZMod M) = (r:ZMod M)
  let V := (Ioc a b).filter pred
  let small := (range (a+1)).filter pred
  have eq : (∑ p ∈ (Ioc a b).filter (fun p => p ≡ r [MOD M]), prime p) = (V.card:ℝ) := by
    unfold prime
    rw [← sum_filter]
    have sets : ((Ioc a b).filter (fun p => p ≡ r [MOD M])).filter Nat.Prime = V := by
      ext p
      simp [V,pred,ZMod.natCast_eq_natCast_iff,and_assoc,and_comm]
    rw [sets]; simp
  rw [eq]
  have comb : V ∪ small = (range (b+1)).filter pred := by
    ext p
    simp only [V,small,mem_union,mem_filter,mem_Ioc,mem_range]
    constructor
    · rintro (⟨h,hf⟩|⟨h,hf⟩) <;> exact ⟨by omega,hf⟩
    · rintro ⟨h,hf⟩; by_cases hl : a < p
      · exact Or.inl ⟨⟨hl,by omega⟩,hf⟩
      · exact Or.inr ⟨by omega,hf⟩
  have dis : Disjoint V small := disjoint_left.mpr fun _ hv hs =>
    (not_lt_of_ge (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hs).1)))
      (mem_Ioc.mp (mem_filter.mp hv).1).1
  have hc : V.card+a.primeCountingMod M r=b.primeCountingMod M r := by
    change V.card+small.card=((range (b+1)).filter pred).card
    rw [← card_union_of_disjoint dis,comb]
  exact_mod_cast hc

private theorem interval_error {a b M r : ℕ} (hab : a ≤ b) (hM : 0 < M)
    (hr : r.Coprime M) :
    |(∑ p ∈ (Ioc a b).filter (fun p => p ≡ r [MOD M]), prime p) -
       ((b.primeCounting:ℝ)-a.primeCounting)/M.totient| ≤ E b M + E a M := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let u := ZMod.unitOfCoprime r hr
  let err := fun x : ℕ => (x.primeCountingMod M u:ℝ)-(x.primeCounting:ℝ)/M.totient
  have he (x : ℕ) : |err x| ≤ E x M :=
    le_ciSup (Finite.bddAbove_range (fun z : (ZMod M)ˣ =>
      |(x.primeCountingMod M z:ℝ)-(x.primeCounting:ℝ)/M.totient|)) u
  have e : (∑ p ∈ (Ioc a b).filter (fun p => p ≡ r [MOD M]), prime p) -
       ((b.primeCounting:ℝ)-a.primeCounting)/M.totient = err b - err a := by
    unfold err u
    rw [ZMod.coe_unitOfCoprime,sub_div]
    linarith only [interval_count (M:=M) (r:=r) hab]
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (he b) (he a))

def principal (a P L U : ℕ) (d e : ι → ℕ) (t : ℕ) : ℝ :=
  if allowed d e P t then
    (((a*U+1).primeCounting:ℝ) - (a*L).primeCounting) /
      (a * (P.totient * ((jointMod (d,e)).totient * t.totient)) : ℕ)
  else 0

def cost (a P L U : ℕ) (d e : ι → ℕ) (t : ℕ) : ℝ :=
  if allowed d e P t then
    E (a*U+1) (a * modulus d e P t) + E (a*L) (a * modulus d e P t)
  else 0

theorem marked_remainder (s : System A P) (ne : i ≠ j)
    (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j) (ht : 0 < t) (hLU : L ≤ U) :
    |row A d e i j P t L U prime - principal (A i) P L U d e t| ≤
      cost (A i) P L U d e t := by
  obtain ⟨d₀,d₁,d₂⟩ := mem_filter.mp hd
  obtain ⟨e₀,e₁,e₂⟩ := mem_filter.mp he
  have hi : lcms d e i = 1 := by simp [lcms,d₁,e₁]
  have hj : lcms d e j = 1 := by simp [lcms,d₂,e₂]
  have h := row_transform s d₀ e₀ ne hi hj ht
  unfold principal cost
  by_cases ok : allowed d e P t
  · obtain ⟨r,hr,hc,law⟩ := h.1 ok
    rw [law,if_pos ok,if_pos ok,← totient_split s d₀ e₀ ok i]
    exact interval_error ((Nat.mul_le_mul_left _ hLU).trans (Nat.le_succ _))
      (Nat.zero_lt_of_lt hr) hc
  · rw [h.2 ok,if_neg ok,if_neg ok]; norm_num

def triSum (l : (ι → ℕ) → ℝ) (i j : ι) (P T : ℕ) (R : RosserCut)
    (f : (ι → ℕ) → (ι → ℕ) → ℕ → ℝ) :=
  ∑ d ∈ marked T P i j, ∑ e ∈ marked T P i j, ∑ t ∈ Icc 1 ⌊R.D⌋₊,
    l d * l e * coeff R t * f d e t

/-- The signed principal form must be evaluated as a whole. The error
sum is at the true moduli with both endpoints and absolute coefficients. -/
theorem pair_bound (s : System A P) (l : (ι → ℕ) → ℝ) (ne : i ≠ j)
    (R : RosserCut) (hT : T ≤ L) (hR : R.D ≤ L) (hLU : L ≤ U) :
    (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n *
      prime (form A i n) * prime (form A j n)) ≤
    triSum l i j P T R (principal (A i) P L U) +
    ∑ d ∈ marked T P i j, ∑ e ∈ marked T P i j, ∑ t ∈ Icc 1 ⌊R.D⌋₊,
      |l d * l e * coeff R t| * cost (A i) P L U d e t := by
  apply (double_marked_majorant s l i j R hT hR U).trans
  unfold triSum transform
  simp_rw [← sum_add_distrib]
  refine sum_le_sum fun d hd => sum_le_sum fun e he => sum_le_sum fun t ht => ?_
  rw [← sub_le_iff_le_add',← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (marked_remainder s ne hd he (mem_Icc.mp ht).1 hLU) (abs_nonneg _)

/-- The two deleted roots leave p−2 residues at every retained prime. -/
def doubleSifted (roots : Roots ι T P) (i j : ι) (p : PrimeIndex T P) :
    Finset (Residues p) :=
  (univ.erase (roots p i)).erase (roots p j)

def doubleKernel (i j : ι) (d e : ι → ℕ) : ℝ :=
  if compatible (lcms d e) ∧ lcms d e i = 1 ∧ lcms d e j = 1 then
    ∏ x, ∏ p ∈ (lcms d e x).primeFactors, ((p-2:ℕ):ℝ)⁻¹
  else 0

theorem double_density (hd : d ∈ support T P) (he : e ∈ support T P)
    (roots : Roots ι T P) (inj : ∀ p, Function.Injective (roots p)) (ne : i ≠ j)
    (large : ∀ p : PrimeIndex T P, 2 < p.val) :
    joint (lcms d e) roots (doubleSifted roots i j) = doubleKernel i j d e := by
  have fac := lcm_factors hd he
  have size (p : PrimeIndex T P) : (doubleSifted roots i j p).card = p.val-2 := by
    have mem : roots p j ∈ (univ.erase (roots p i)) :=
      mem_erase.mpr ⟨(inj p).ne ne.symm,mem_univ _⟩
    rw [doubleSifted,card_erase_of_mem mem,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    omega
  have alive (p : PrimeIndex T P) : (doubleSifted roots i j p).Nonempty := by
    rw [← card_pos,size]
    exact Nat.sub_pos_of_lt (large p)
  have vanish (x : ι) (hx : x = i ∨ x = j) (hh : lcms d e x ≠ 1) :
      joint (lcms d e) roots (doubleSifted roots i j) = 0 := by
    apply joint_impossible
    intro z hz h
    obtain ⟨p,hp,hpdiv⟩ := Nat.exists_prime_and_dvd hh
    let a : PrimeIndex T P := ⟨p,(fac x).2 (Nat.mem_primeFactors.mpr ⟨hp,hpdiv,(fac x).1.ne_zero⟩)⟩
    have mem := mem_erase.mp (Fintype.mem_piFinset.mp hz a)
    have hit := h a x hpdiv
    rcases hx with rfl|rfl
    · exact (mem_erase.mp mem.2).1 hit
    · exact mem.1 hit
  unfold doubleKernel
  by_cases hc : compatible (lcms d e)
  · by_cases hi : lcms d e i = 1
    · by_cases hj : lcms d e j = 1
      · rw [if_pos ⟨hc,hi,hj⟩,joint_compatible _ roots _ hc alive]
        · refine prod_congr rfl fun x _ => ?_
          simp_rw [size]
          exact product_factors _ (fac x).1 (fac x).2 (fun p => ((p-2:ℕ):ℝ)⁻¹)
        · intro p x h
          have aux (y : ι) (hy : lcms d e y = 1) : roots p x ≠ roots p y := by
            intro eq
            have xy := inj p eq
            rw [xy,hy] at h
            exact (mem_filter.mp p.property).2.1.not_dvd_one h
          exact mem_erase.mpr ⟨aux _ hj,mem_erase.mpr ⟨aux _ hi,mem_univ _⟩⟩
      · rw [if_neg (fun a => hj a.2.2)]; exact vanish j (Or.inr rfl) hj
    · rw [if_neg (fun a => hi a.2.1)]; exact vanish i (Or.inl rfl) hi
  · rw [if_neg (fun a => hc a.1)]
    exact joint_collision _ _ _ inj (fun x => (fac x).2) (fun x => (fac x).1.ne_zero) hc

theorem double_model (roots : Roots ι T P) (inj : ∀ p, Function.Injective (roots p))
    (ne : i ≠ j) (large : ∀ p : PrimeIndex T P, 2 < p.val) (y : (ι → ℕ) → ℝ) :
    modelMean (doubleSifted roots i j) (fun x => (amplitude roots (coefficients T P y) x)^2) =
      algebraic (coefficients T P y) (doubleKernel i j) T P := by
  rw [model_square]
  exact sum_congr rfl fun d hd => sum_congr rfl fun e he =>
    congrArg (_ * ·) (double_density hd he roots inj ne large)

end
end Erdos287.Scheme11Grouped
