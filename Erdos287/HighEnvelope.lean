import Erdos287.Scheme2ParityLock
import Erdos287PrimeTheory.ArityEnvelope

namespace Erdos287
open Finset Scheme2 Real

/-- In the tail starting at a member x, each unit gap saves exactly one
from the maximal possible total displacement with gaps of size two. -/
theorem tail_step_identity {A : Finset ℕ} (h : IsExceptionalSet A) {x : ℕ} (hx : x ∈ A) :
    A.max' h.nonempty + (stepsAbove A x).card = x + 2*(A.filter (x < ·)).card := by
  classical
  let M := A.max' h.nonempty
  have xmax : x ≤ M := A.le_max' _ hx
  have Mmem : M ∈ A := A.max'_mem _
  let S := (Ico x M).filter (· ∈ A)
  let R := (Ico x M).filter (fun m => m+1 ∈ A)
  let C := A.filter (x < ·)
  have uni : S ∪ R = Ico x M := by
    ext m
    simp only [S,R,mem_union,mem_filter,mem_Ico]
    have gap (lo : x ≤ m) (hi : m < M) := h.gap_le_two m ((A.min'_le _ hx).trans lo) hi
    tauto
  have inter : S ∩ R = stepsAbove A x := by
    ext m
    simp only [S,R,stepsAbove,unitStepFinset,mem_inter,mem_filter,mem_Ico]
    have upper (hm : m+1 ∈ A) : m < M := A.le_max' _ hm
    tauto
  have im : R.image (·+1) = C := by
    ext m
    constructor
    · rintro hm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      obtain ⟨hh,mem⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem,by have := (mem_Ico.mp hh).1; omega⟩
    · intro hm
      obtain ⟨mem,lo⟩ := mem_filter.mp hm
      have hi : m ≤ M := A.le_max' _ mem
      have pred : m-1+1=m := by omega
      exact mem_image.mpr ⟨m-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,pred ▸ mem⟩,pred⟩
  have rcard : R.card=C.card := by rw [← im,card_image_of_injective _ (fun i j eq => by omega)]
  have both : insert M S = insert x C := by
    ext m
    simp only [S,C,mem_insert,mem_filter,mem_Ico]
    have upper (mem : m ∈ A) : m ≤ M := A.le_max' _ mem
    by_cases eq : m=M
    · subst m; by_cases e : x=M <;> (simp_all; try omega)
    · by_cases e : m=x
      · subst m; simp_all; omega
      · constructor <;> rintro (a|a) <;> simp_all <;> omega
  have scard := congrArg Finset.card both
  rw [card_insert_of_notMem (by simp [S]),card_insert_of_notMem (by simp [C])] at scard
  have count := card_union_add_card_inter S R
  rw [uni,inter,Nat.card_Ico] at count
  change M + _ = x+2*C.card
  omega

private theorem rank_tail (A : Finset ℕ) (i : Fin A.card) :
    (A.filter (A.orderEmbOfFin rfl i < ·)).card = A.card-1-i.val := by
  let s := A.orderEmbOfFin rfl
  have im : (Ioi i).image s = A.filter (s i < ·) := by
    ext m
    constructor
    · intro hm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      exact mem_filter.mpr ⟨A.orderEmbOfFin_mem rfl _,s.strictMono (mem_Ioi.mp hj)⟩
    · rintro hm
      obtain ⟨mem,lt⟩ := mem_filter.mp hm
      let j := (A.orderIsoOfFin rfl).symm ⟨m,mem⟩
      have eq : s j = m := congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply ⟨m,mem⟩)
      exact mem_image.mpr ⟨j,mem_Ioi.mpr (s.lt_iff_lt.mp (eq ▸ lt)),eq⟩
  change (A.filter (s i < ·)).card = _
  rw [← im,card_image_of_injective _ s.injective,Fin.card_Ioi]

/-- One-based index i+1, with all subtractions here performed in the integers. -/
theorem denominator_lift {A : Finset ℕ} (h : IsExceptionalSet A) (T U : ℕ)
    (count : U ≤ (stepsAbove A T).card) (i : Fin A.card) :
    let n := A.orderEmbOfFin rfl i
    let b : ℤ := (A.max' h.nonempty : ℤ)-2*((A.card:ℤ)-1-i.val)
    max b (min (T:ℤ) (b+U)) ≤ (n:ℤ) := by
  let n := A.orderEmbOfFin rfl i
  have disp := tail_step_identity h (A.orderEmbOfFin_mem rfl i)
  rw [rank_tail A i] at disp
  have ilt := i.isLt
  by_cases below : n < T
  · have sub : stepsAbove A T ⊆ stepsAbove A n := by
      intro m hm
      obtain ⟨ha,ht⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨ha,below.le.trans ht⟩
    have bound := count.trans (card_le_card sub)
    change _ + (stepsAbove A n).card = _ at disp
    change max _ (min _ _) ≤ (n:ℤ)
    change _ + (stepsAbove A n).card = n+_ at disp
    omega
  · dsimp only
    change ¬ A.orderEmbOfFin rfl i < T at below
    omega

private theorem high_log_gain {A : Finset ℕ} (h : IsExceptionalSet A) {U : ℕ}
    (count : U ≤ (stepsAbove A (2*(A.max' h.nonempty/5+1))).card)
    (small : 10*U ≤ A.max' h.nonempty) (large : 1000 ≤ A.max' h.nonempty)
    (rough : 2*A.max' h.nonempty ≤ 5*A.card) (span : 2*A.card < A.max' h.nonempty) :
    let M : ℝ := A.max' h.nonempty
    2 + (U:ℝ)/(25*M) ≤ log (M/(M-2*A.card)) := by
  classical
  let M := A.max' h.nonempty
  let k := A.card
  let s := A.orderEmbOfFin rfl
  change 10*U ≤ M at small
  change 1000 ≤ M at large
  change 2*M ≤ 5*k at rough
  change 2*k < M at span
  change U ≤ (stepsAbove A (2*(M/5+1))).card at count
  let b : ℝ := M-2*(k:ℝ)
  have bp : 0 < b := sub_pos.mpr (by exact_mod_cast span)
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  let r : Fin k := ⟨M/40,by omega⟩
  let credit : ℝ := (U:ℝ)/(M:ℝ)^2
  let F (i : ℕ) := log (b+2*(i:ℝ))
  have term (i : Fin k) :
      2*(1/(s i:ℝ)) + (if i<r then 2*credit else 0) ≤ F (i.val+1)-F i.val := by
    let x : ℝ := b+2*(i.val:ℝ)
    have xp : 0<x := by dsimp [x]; positivity
    have yp : 0<x+2 := by linarith
    have L := denominator_lift h _ U count i
    change max ((M:ℤ)-2*((k:ℤ)-1-i.val)) (min (2*(M/5+1):ℕ) _) ≤ (s i:ℤ) at L
    have ilt := i.isLt
    have hn : M+2*(i.val+1) ≤ s i+2*k := by omega
    have hxy : x+2 ≤ s i := by
      have a : (M:ℝ)+2*((i.val:ℝ)+1) ≤ (s i:ℝ)+2*k := by exact_mod_cast hn
      dsimp [x,b]; linarith
    have np := yp.trans_le hxy
    have nM : (s i:ℝ) ≤ M := by exact_mod_cast A.le_max' _ (A.orderEmbOfFin_mem rfl i)
    have area : 2/(x+2) ≤ F (i.val+1)-F i.val := by
      have p := Real.one_sub_inv_le_log_of_pos (div_pos yp xp)
      rw [Real.log_div yp.ne' xp.ne'] at p
      have eq : 1-((x+2)/x)⁻¹ = 2/(x+2) := by field_simp; ring
      rw [eq] at p
      simpa [F,x,Nat.cast_add,mul_add,add_assoc] using p
    apply le_trans _ area
    split_ifs with hi
    · change i.val < M/40 at hi
      have inc : M+2*(i.val+1)+U ≤ s i+2*k := by
        have cap : (M:ℤ)-2*((k:ℤ)-1-i.val)+U ≤ (2*(M/5+1):ℕ) := by omega
        omega
      have hr : (M:ℝ)+2*((i.val:ℝ)+1)+U ≤ (s i:ℝ)+2*k := by exact_mod_cast inc
      have lift : x+2+U ≤ s i := by dsimp [x,b]; linarith
      have prod : (x+2)*(s i:ℝ) ≤ (M:ℝ)^2 := by
        simpa [pow_two] using mul_le_mul (hxy.trans nM) nM np.le mp.le
      have u0 : (0:ℝ) ≤ U := by positivity
      have num := mul_le_mul_of_nonneg_left prod u0
      have diff := mul_le_mul_of_nonneg_right (show (U:ℝ) ≤ (s i:ℝ)-(x+2) by linarith) (sq_nonneg (M:ℝ))
      dsimp [credit]
      field_simp [np.ne',yp.ne',mp.ne']
      nlinarith only [num,diff]
    · linarith [one_div_le_one_div_of_le yp hxy,show 2/(x+2)=2*(1/(x+2)) by ring]
  have total := sum_le_sum (s:=univ) (fun i _ => term i)
  have harmon : ∑ i : Fin k, 1/(s i:ℝ) = 1 := by
    apply (Erdos287GapTheory.sum_reciprocals_rat_iff_real _).mp
    rw [← Erdos287GapTheory.sum_denominators_reciprocals_rat s.strictMono]
    have den : Erdos287GapTheory.denominators s = A := A.image_orderEmbOfFin_univ rfl
    rw [den]; simpa [one_div] using h.sum_inv_eq_one
  have sel : univ.filter (fun i : Fin k => i<r) = Iio r := by ext; simp
  have telescope : (∑ i : Fin k, (F (i.val+1)-F i.val)) = log (M:ℝ)-log b := by
    have eq := sum_range_sub F k
    rw [← Fin.sum_univ_eq_sum_range] at eq
    have last : b+2*(k:ℝ)=M := by dsimp [b]; ring
    simpa [F,last] using eq
  rw [sum_add_distrib,← mul_sum,harmon,telescope,← sum_filter,sel,sum_const,Fin.card_Iio,nsmul_eq_mul] at total
  change 2+(U:ℝ)/(25*M) ≤ log ((M:ℝ)/b)
  rw [Real.log_div mp.ne' bp.ne']
  have low : M ≤ 50*r.val := by change M ≤ 50*(M/40); omega
  have rr : (M:ℝ) ≤ 50*(r.val:ℝ) := by exact_mod_cast low
  have creditBound : (U:ℝ)/(25*M) ≤ (r.val:ℝ)*(2*credit) := by
    dsimp [credit]
    field_simp [mp.ne']
    nlinarith only [mul_le_mul_of_nonneg_left rr (show (0:ℝ)≤U by positivity)]
  linarith

/-- A finite improvement on the harmonic constant for each certified high gap. -/
theorem exceptional_ratio_of_high_steps {A : Finset ℕ} (h : IsExceptionalSet A)
    (ordered : Erdos287GapTheory.Exceptional A.card (A.max' h.nonempty)) {U : ℕ}
    (count : U ≤ (stepsAbove A (2*(A.max' h.nonempty/5+1))).card)
    (small : 10*U ≤ A.max' h.nonempty) :
    (A.max' h.nonempty:ℝ)/A.card ≤
      2*exp 2/(exp 2-1) - (U:ℝ)/(400*(A.max' h.nonempty:ℝ)) := by
  let M := A.max' h.nonempty
  let k := A.card
  let E := exp 2
  have large : 1000 ≤ M := by have := (Erdos287PrimeTheory.exceptional_arity_cutoffs ordered).2; omega
  change 10*U ≤ M at small
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have kp : (0:ℝ)<k := by exact_mod_cast card_pos.mpr h.nonempty
  have km : k ≤ M := Erdos287GapTheory.exceptional_length_le_max ordered
  have km' : (k:ℝ) ≤ M := by exact_mod_cast km
  have rough : 2*M ≤ 5*k := by
    have q := (Erdos287PrimeTheory.exceptional_arity_envelope ordered).2
    change (M:ℝ)<(58/25)*(k:ℝ) at q
    exact_mod_cast (show 2*(M:ℝ) ≤ 5*(k:ℝ) by linarith)
  have upperU : (U:ℝ) ≤ M := by exact_mod_cast (show U ≤ M by omega)
  have un : (0:ℝ)≤U := by positivity
  have epos : 1 < E := Real.one_lt_exp_iff.mpr (by norm_num)
  have eb : E < 9 := by
    have q : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    dsimp [E]; rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [mul_self_lt_mul_self (exp_pos 1).le q]
  let b : ℝ := M - 2*(k:ℝ)
  have bound : E*b + (U:ℝ)/50 ≤ M := by
    by_cases half : E*b < (M:ℝ)/2
    · linarith
    have bp : 0 < b := by
      by_contra! neg
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ E) neg
      linarith
    have span : 2*k < M := by exact_mod_cast (sub_pos.mp bp)
    have gain := high_log_gain h count small large rough span
    let z : ℝ := U/(25*(M:ℝ))
    change 2+z ≤ log ((M:ℝ)/b) at gain
    have ex := (Real.le_log_iff_exp_le (div_pos mp bp)).mp gain
    rw [Real.exp_add] at ex
    have lin := Real.add_one_le_exp z
    have a := mul_le_mul_of_nonneg_left lin (show 0 ≤ E by linarith)
    have ebound : E*(z+1)*b ≤ M :=
      (mul_le_mul_of_nonneg_right a bp.le).trans ((le_div_iff₀ bp).mp ex)
    have zn : 0 ≤ z := by dsimp [z]; positivity
    have prod := mul_le_mul_of_nonneg_right (le_of_not_gt half) zn
    have eq : (M:ℝ)*z=(U:ℝ)/25 := by dsimp [z]; field_simp
    nlinarith only [eq,ebound,prod]
  have denom : 0<E-1 := by linarith
  change (M:ℝ)/k ≤ 2*E/(E-1) - (U:ℝ)/(400*(M:ℝ))
  have coeff : (E-1)*(k:ℝ) ≤ 8*(M:ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith : E-1≤8) kp.le).trans (by linarith)
  have first : (E-1)*(M:ℝ)+(U:ℝ)/50 ≤ 2*E*k := by dsimp [b] at bound; linarith
  have mult := mul_le_mul_of_nonneg_right first mp.le
  have loss := mul_le_mul_of_nonneg_right coeff un
  field_simp [kp.ne',denom.ne',mp.ne']
  nlinarith only [mult,loss]

theorem exceptional_ratio_of_short_intervals {A : Finset ℕ} (h : IsExceptionalSet A)
    (ordered : Erdos287GapTheory.Exceptional A.card (A.max' h.nonempty)) {δ : ℕ}
    (size : 20*δ ≤ A.max' h.nonempty)
    (supply : AlmostAllShortIntervalPrimes (A.max' h.nonempty) δ) :
    (A.max' h.nonempty:ℝ)/A.card ≤ 2*exp 2/(exp 2-1) - 1/(4000*(δ:ℝ)) := by
  let M := A.max' h.nonempty
  let U := M/(5*δ)
  have large : 1000 ≤ M := by have := (Erdos287PrimeTheory.exceptional_arity_cutoffs ordered).2; omega
  have dp := supply.1
  change 20*δ ≤ M at size
  have dp' : (0:ℝ)<δ := by exact_mod_cast (show 0<δ by omega)
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have small : 10*U ≤ M := (Nat.mul_le_mul_right U (show 10≤5*δ by omega)).trans (Nat.mul_div_le ..)
  have count := high_steps_ge_of_almost_all_short_primes h large size supply
  have bound := exceptional_ratio_of_high_steps h ordered count small
  have uratio : M ≤ 10*δ*U := by
    have dpos : 0<5*δ := by omega
    have n : M < (U+1)*(5*δ) := by simpa [U,Nat.mul_comm] using Nat.lt_mul_div_succ M dpos
    have up : 1 ≤ U := (Nat.le_div_iff_mul_le dpos).mpr (by omega)
    have t := Nat.mul_le_mul_right (5*δ) (show U+1 ≤ 2*U by omega)
    nlinarith only [n,t]
  have ur : (M:ℝ) ≤ 10*(δ:ℝ)*U := by exact_mod_cast uratio
  apply bound.trans (sub_le_sub_left _ _)
  change 1/(4000*(δ:ℝ)) ≤ (U:ℝ)/(400*(M:ℝ))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

private theorem grid_image_subset {k B w : ℕ} (wp : 0<w) (cover : k≤B*w) :
    univ.image (fun i : Fin k => (i.val/w,i.val%w)) ⊆ range B ×ˢ range w := by
  intro z hz
  obtain ⟨i,_,eq⟩ := mem_image.mp hz
  rw [← eq]
  exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul wp).mpr (i.isLt.trans_le cover)),
    mem_range.mpr (Nat.mod_lt _ wp)⟩

/-- A rational certificate for comparison with 58/25. The 200 columns use
integer upper approximations to the reciprocal, with denominator 1000.
Only the size of the length and the elementary tail displacement enter. -/
theorem rational_grid_envelope {A : Finset ℕ} (h : IsExceptionalSet A) (large : 1000000 ≤ A.card) :
    (A.max' h.nonempty:ℚ)/A.card < 2319/1000 := by
  classical
  let k := A.card
  let M := A.max' h.nonempty
  let s := A.orderEmbOfFin rfl
  let w := (k+199)/200
  let f (j : ℕ) := 1000000/(319+10*j)+1
  change 1000000≤k at large
  have wp : 0<w := by dsimp [w]; omega
  have cover : k ≤ 200*w := by dsimp [w]; omega
  have sk : (0:ℚ)<k := by exact_mod_cast (show 0<k by omega)
  change (M:ℚ)/k < 2319/1000
  by_contra! far
  have mk : 2319*k ≤ 1000*M := by
    have t := (le_div_iff₀ sk).mp far
    exact_mod_cast (show 2319*(k:ℚ) ≤ 1000*(M:ℚ) by linarith)
  let grid (i : Fin k) := (i.val/w,i.val%w)
  have column (i : Fin k) : (1000*(k:ℚ))/(s i:ℚ) ≤ (f (grid i).1:ℕ) := by
    let j := i.val/w
    let d := 319+10*j
    have jr : j*w ≤ i.val := Nat.div_mul_le_self .. 
    have scale := Nat.mul_le_mul_left j cover
    have jk : j*k ≤ 200*i.val := by nlinarith only [jr,scale]
    have tail := denominator_lift h 0 0 (Nat.zero_le _) i
    change max ((M:ℤ)-2*((k:ℤ)-1-i.val)) _ ≤ (s i:ℤ) at tail
    have disp : M+2*i.val+2 ≤ s i+2*k := by omega
    have row : d*k ≤ 1000*s i := by dsimp [d]; nlinarith only [mk,jk,disp]
    have divb : 1000000 < f j*d := by
      exact Nat.lt_mul_div_succ _ (show 0<319+10*j by omega) |>.trans_eq (Nat.mul_comm ..)
    have p1 := Nat.mul_le_mul_right (f j) row
    have p2 := Nat.mul_le_mul_right k divb.le
    have sc : 1000*k ≤ f j*s i := by nlinarith only [p1,p2]
    have pos : (0:ℚ)<s i := by exact_mod_cast (show 0<s i from (by have := h.two_le _ (A.orderEmbOfFin_mem rfl i); omega))
    apply (div_le_iff₀ pos).mpr
    exact_mod_cast sc
  have inj : Function.Injective grid := by
    intro i j hij
    have eq₁ := congrArg Prod.fst hij
    have eq₂ := congrArg Prod.snd hij
    apply Fin.ext
    simpa [grid] using (show i.val=j.val from by
      change i.val/w=j.val/w at eq₁; change i.val%w=j.val%w at eq₂
      calc i.val = i.val%w+w*(i.val/w) := (Nat.mod_add_div ..).symm
           _ = j.val := by rw [eq₁,eq₂,Nat.mod_add_div])
  have subset : univ.image grid ⊆ (range 200) ×ˢ (range w) := grid_image_subset wp cover
  have certificate : ∑ j ∈ range 200, f j = 199827 := by decide +kernel
  have total : ∑ i : Fin k, f (grid i).1 ≤ 199827*w := calc
    _ = ∑ z ∈ univ.image grid, f z.1 := (sum_image (f:=fun z => f z.1) inj.injOn).symm
    _ ≤ ∑ z ∈ (range 200) ×ˢ (range w), f z.1 :=
      sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [sum_product]
      simp only [sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,certificate]
      exact Nat.mul_comm _ _
  have harmon : ∑ i : Fin k, 1/(s i:ℚ) = 1 := by
    rw [← Erdos287GapTheory.sum_denominators_reciprocals_rat s.strictMono]
    have den : Erdos287GapTheory.denominators s = A := A.image_orderEmbOfFin_univ rfl
    rw [den]; simpa [one_div] using h.sum_inv_eq_one
  have hsum := sum_le_sum (s:=univ) (fun i _ => column i)
  simp_rw [div_eq_mul_inv,← Finset.mul_sum] at hsum
  simp only [one_div] at harmon
  rw [harmon,mul_one] at hsum
  have needed : 1000*k ≤ ∑ i : Fin k, f (grid i).1 := by exact_mod_cast hsum
  dsimp [w] at total
  omega

end Erdos287
