import Erdos287.Scheme11EulerTail
import Erdos287GapTheory.ModelComparison

/-!
# Local model comparisons in arbitrary dimension

The atom-box arguments follow DiagonalTransfer, FoldedDiagonal and
ModelComparison in Erdos287GapTheory. Only the bound on the cube and
vanishing beyond the simplex enter the finite comparison. Smoothness
enters later in transferring the resulting box to a Lebesgue integral.
-/
namespace Erdos287.Scheme11Box

open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel Ordinary PrimeConditioned Maynard.Cube Transfer
open scoped Classical
noncomputable section

private theorem mass_positive (P : ℕ) {R : ℝ} (hR : 1≤R) : 0<sieveMass P R := by
  apply sum_pos' (fun _ _ => by positivity)
  exact ⟨1,by simp [Nat.one_le_floor_iff _|>.mpr hR],by simp⟩

private theorem point_in_cube {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℕ} {R : ℝ}
    (hR : 1<R) {r : ι→ℕ} (hr : r∈atomBox ι P R) : inCube (logPoint R r) := by
  intro i
  obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hr i)).1
  have ha : (1:ℝ)≤r i := by exact_mod_cast a
  exact ⟨div_nonneg (Real.log_nonneg ha) (Real.log_pos hR).le,
    (div_le_one (Real.log_pos hR)).mpr (Real.log_le_log (by linarith) ((Nat.le_floor_iff (by linarith : 0≤R)).mp b))⟩

private theorem divide_estimate {x y G C : ℝ} {k : ℕ} (hG : 0<G) (h : |x-y|≤G^k*C) :
    |x/G^k-y/G^k|≤C := by
  rw [← sub_div,abs_div,abs_of_pos (pow_pos hG _),div_le_iff₀ (pow_pos hG _)]
  simpa only [mul_comm C] using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def simplexSupport (f : Point ι → ℝ) : Prop :=
  ∀ x, inCube x → 1 < ∑ i, x i → f x = 0

def squareTest (f : Point ι → ℝ) (x : Point ι) := (f x)^2
def pairTest (f : Point ι → ℝ) {κ : Type*} (e₁ e₂ : ι → κ) (x : Point κ) :=
  f (pulled e₁ x) * f (pulled e₂ x)
def markedTest (f : Point ι → ℝ) (m : ι) := pairTest f some (secondSlot m)

private theorem cutoff {P : ℕ} {R : ℝ} {f : Point ι → ℝ} (supp : simplexSupport f)
    (hR : 1<R) {r : ι→ℕ} (h : r∈atomBox ι P R) (hout : ¬(∏ i,r i)≤⌊R⌋₊) :
    f (logPoint R r)=0 := by
  apply supp _ (point_in_cube hR h)
  have hn (i : ι) : 0<r i := (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp h i)).1).1
  have hpos : 0<R := zero_lt_one.trans hR
  have hl : Real.log R < Real.log (∏ i,(r i:ℝ)) := by
    apply Real.log_lt_log hpos
    have H : R < ((∏ i,r i : ℕ):ℝ) := lt_of_not_ge (fun he => hout ((Nat.le_floor_iff hpos.le).mpr he))
    simpa using H
  rw [Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hn i).ne')] at hl
  unfold logPoint
  rw [← sum_div]
  exact (one_lt_div (Real.log_pos hR)).mpr hl

/-- Extending the ordinary diagonal from the simplex to the atom box costs
only the probability of a collision. The product cutoff costs exactly zero. -/
theorem ordinary_diagonal_removal {k W d : ℕ} {f : Point (Fin k) → ℝ} (supp : simplexSupport f)
     (hW : W≠0) (hd : 0<d) {R : ℝ} (hR : 1<R)
    {B : ℝ} (hB : 0≤B)
    (bounded : ∀ r∈atomBox (Fin k) (preMod W (d+1)) R, |squareTest f (logPoint R r)|≤B) :
    let P := preMod W (d+1)
    let term := fun r : Fin k→ℕ => squareTest f (logPoint R r)*(∏ i,atomProb P R (r i))
    |(∑ r∈atomBox (Fin k) P R,term r) - ∑ r∈support ⌊R⌋₊ P,term r| ≤
      B*((k*(k-1)/2:ℕ):ℝ)/d := by
  intro P term
  let S := (atomBox (Fin k) P R).filter fun r => Pairwise (fun i j => (r i).Coprime (r j))
  have sub : support (ι:=Fin k) ⌊R⌋₊ P ⊆ S := by
    intro r h
    obtain ⟨ha,hc,_⟩ := support_box.mp h
    exact mem_filter.mpr ⟨ha,hc⟩
  have eq : (∑ r∈support ⌊R⌋₊ P,term r)=∑ r∈S,term r := by
    apply sum_subset sub
    intro r hr hn
    obtain ⟨ha,hc⟩ := mem_filter.mp hr
    have hz := cutoff supp hR ha (fun ht => hn (support_box.mpr ⟨ha,hc,ht⟩))
    simp [term,squareTest,hz]
  rw [eq]
  have H := remove_pairwise hW hd hR.le (fun r : Fin k→ℕ => squareTest f (logPoint R r)) hB bounded
  rw [coordinate_pair_count] at H
  simpa only [mul_div_assoc,S,P,term,atomBox,Finset.sum_filter] using H

/-- Both simplex cutoffs in a marginal product are free. Any remaining loss
from imposing the two tuple supports is contained in a single collision
event on the enlarged box. In particular the two free entries may agree. -/
theorem marginal_support_removal {f : Point ι → ℝ} (supp : simplexSupport f)
    {κ : Type*} [Fintype κ] [LinearOrder κ]
    (e₁ e₂ : ι→κ) (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    {W d : ℕ} (hW : W≠0) (hd : 0<d) {R : ℝ} (hR : 1<R) {B : ℝ} (hB : 0≤B)
    (bounded : ∀ r∈atomBox κ (preMod W (d+1)) R,|pairTest f e₁ e₂ (logPoint R r)|≤B) :
    let P := preMod W (d+1)
    let box := atomBox κ P R
    let good := fun r : κ→ℕ => (r ∘ e₁)∈support ⌊R⌋₊ P ∧ (r ∘ e₂)∈support ⌊R⌋₊ P
    let M := fun r : κ→ℕ => ∏ i,atomProb P R (r i)
    let term := fun r => pairTest f e₁ e₂ (logPoint R r)*M r
    |(∑ r∈box,term r)-∑ r∈box.filter good,term r| ≤
       B*((((univ : Finset (κ×κ)).filter (fun v => v.1<v.2)).card:ℝ)/d) := by
  intro P box good M term
  have pos (r : κ→ℕ) : 0≤M r := prod_nonneg fun _ _ =>
    div_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  have vanish {r : κ→ℕ} (hr : r∈box) (hc : Pairwise (fun i j => (r i).Coprime (r j))) (hg : ¬good r) :
      pairTest f e₁ e₂ (logPoint R r)=0 := by
    have factor (e : ι→κ) (he : Function.Injective e) (hs : r ∘ e ∉ support ⌊R⌋₊ P) :
        f (pulled e (logPoint R r))=0 := by
      have ha : r ∘ e ∈ atomBox ι P R := Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hr (e i)
      apply cutoff supp hR ha
      exact fun ht => hs (support_box.mpr ⟨ha,fun _ _ hij => hc (he.ne hij),ht⟩)
    by_cases h : (r ∘ e₁)∈support ⌊R⌋₊ P
    · exact mul_eq_zero_of_right _ (factor e₂ h₂ (fun hh => hg ⟨h,hh⟩))
    · exact mul_eq_zero_of_left (factor e₁ h₁ h) _
  have err : (∑ r∈box,term r)-∑ r∈box.filter good,term r =
      ∑ r∈box,if good r then 0 else term r := by
    rw [sum_filter,← sum_sub_distrib]
    apply sum_congr rfl; intro r _
    change term r - (if good r then term r else 0) = if good r then 0 else term r
    by_cases h : good r <;> simp [h]
  rw [err]
  apply (abs_sum_le_sum_abs _ _).trans
  have H := shared_prime_bound (ι:=κ) P hR.le hd (fun p hp hs => prime_dvd_preMod hp hW (Or.inr hs))
  apply le_trans _ (mul_le_mul_of_nonneg_left H hB)
  rw [mul_sum]
  apply sum_le_sum; intro r hr
  by_cases hc : Pairwise (fun i j => (r i).Coprime (r j))
  · rw [if_neg (not_not.mpr hc),mul_zero]
    by_cases hg : good r <;> simp [hg,term,vanish hr hc]
  · rw [if_pos hc]
    by_cases hg : good r
    · simpa [hg] using mul_nonneg hB (pos r)
    · rw [if_neg hg,abs_mul,abs_of_nonneg (pos r)]
      exact mul_le_mul_of_nonneg_right (bounded r hr) (pos r)

theorem normalized_folded_box (f : Point ι → ℝ) (m : ι) (P : ℕ) (R : ℝ) :
    projectedDiagonal m (fun r => f (logPoint R r)) ⌊R⌋₊ P /
      (sieveMass P R)^(Fintype.card (Option ι)) =
      ∑ b∈pairedBox m P R, markedTest f m (logPoint R b) * ∏ j,atomProb P R (b j) := by
  rw [folded_box,Finset.sum_div]
  apply sum_congr rfl; intro b _
  unfold atomProb
  rw [prod_div_distrib,prod_const,card_univ,mul_div_assoc]
  rfl

/-- The folded diagonal with its actual normalization and both free slots,
compared to the unrestricted product probability on the enlarged box. -/
theorem folded_removal {k W d : ℕ} {f : Point (Fin k) → ℝ} (supp : simplexSupport f)
     (m : Fin k) (hW : W≠0) (hd : 0<d)
    {R : ℝ} (hR : 1<R) {B : ℝ} (hB : 0≤B)
    (bounded : ∀ b∈atomBox (Option (Fin k)) (preMod W (d+1)) R, |markedTest f m (logPoint R b)|≤B) :
    let P := preMod W (d+1)
    let box := atomBox (Option (Fin k)) P R
    |(∑ b∈box,markedTest f m (logPoint R b)*∏ i,atomProb P R (b i)) -
        projectedDiagonal m (fun r => f (logPoint R r)) ⌊R⌋₊ P/(sieveMass P R)^(k+1)| ≤
        B*((k+1:ℝ)^2/d) := by
  intro P box
  let _ : LinearOrder (Option (Fin k)) := inferInstanceAs (LinearOrder (WithBot (Fin k)))
  have ec : Fintype.card (Option (Fin k))=k+1 := by simp
  rw [←ec,Scheme11Box.normalized_folded_box]
  have H := Scheme11Box.marginal_support_removal supp some (secondSlot m) (Option.some_injective _)
    (secondSlot_injective m) hW hd hR hB bounded
  have cnt (J : Finset (Option (Fin k)×Option (Fin k))) : (J.card:ℝ)≤(k+1:ℝ)^2 := by
    have h := J.card_le_univ
    simpa [pow_two] using (show (J.card:ℝ)≤(Fintype.card (Option (Fin k)×Option (Fin k)):ℝ) by exact_mod_cast h)
  have H' := H.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (cnt _) (Nat.cast_nonneg d)) hB)
  simpa only [pairedBox,box,P,markedTest,Finset.sum_filter] using H'

variable {k W d : ℕ} {f : Point (Fin k) → ℝ} {B : ℝ}

theorem ordinary_box_estimate (supp : simplexSupport f) (hB : 0 ≤ B)
    (bound : ∀ x, inCube x → |f x| ≤ B)
    (hW : W≠0) (hd : 0<d) (cap : (k:ℝ)^2 ≤ d) {R : ℝ} (hR : 1<R)
    (roots : Roots (Fin k) ⌊R⌋₊ (preMod W (d+1))) (inj : ∀ p,Function.Injective (roots p)) :
    let P := preMod W (d+1)
    let G := sieveMass P R
    let y := fun r : Fin k→ℕ => f (logPoint R r)
    |modelMean full (fun x => Z roots y x^2)/G^k - boxSum P R G (squareTest f)| ≤
       B^2*((2*(k:ℝ)^2+((k*(k-1)/2:ℕ):ℝ))/d) := by
  intro P G y
  let D := diagonal y ⌊R⌋₊ P
  have hG := mass_positive P hR.le
  have hy (r) (hr : r∈support ⌊R⌋₊ P) : |y r|≤B :=
    bound _ (point_in_cube hR (support_box.mp hr).1)
  have H := Scheme11Euler.ordinary_polynomial hW hd roots inj hB hy
    (by simpa only [Fintype.card_fin] using cap)
  have Gfloor : sieveMass P (⌊R⌋₊:ℝ)=G := by simp [G,sieveMass]
  change |_-D|≤_* (sieveMass P (⌊R⌋₊:ℝ))^_ * _ at H
  rw [Gfloor,Fintype.card_fin] at H
  have H₁ : |modelMean full (fun x => Z roots y x^2)/G^k - D/G^k| ≤ B^2*(2*(k:ℝ)^2/d) := by
    apply divide_estimate hG
    convert H using 1
    ring
  have H₂ := Scheme11Box.ordinary_diagonal_removal supp hW hd hR (sq_nonneg B) (fun r hr => by
    rw [squareTest,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (bound _ (point_in_cube hR hr)) _)
  have eq : D/G^k=∑ r∈support (ι:=Fin k) ⌊R⌋₊ P, squareTest f (logPoint R r)*(∏ i,atomProb P R (r i)) := by
    unfold D diagonal
    rw [sum_div]
    apply sum_congr rfl
    intro r _
    simp only [atomProb,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,squareTest,y,mul_div_assoc,G]
  apply (abs_sub_le _ (D/G^k) _).trans
  have h₂ : |D/G^k-boxSum P R G (squareTest f)|≤B^2*((k*(k-1)/2:ℕ):ℝ)/d := by
    rw [abs_sub_comm,eq]
    simpa [boxSum,atomProb,P,G,D,y] using H₂
  exact (add_le_add H₁ h₂).trans_eq (by ring)

theorem prime_box_estimate (supp : simplexSupport f) (hB : 0 ≤ B)
    (bound : ∀ x, inCube x → |f x| ≤ B)
    (hW : W≠0) (hd : 0<d) (cap : 2*(k:ℝ)*(k-1:ℝ) ≤ d) {R : ℝ} (hR : 1<R)
    (m : Fin k) (roots : Roots (Fin k) ⌊R⌋₊ (preMod W (d+1))) (inj : ∀ p,Function.Injective (roots p)) :
    let P := preMod W (d+1)
    let G := sieveMass P R
    let y := fun r : Fin k→ℕ => f (logPoint R r)
    |modelMean (sifted roots m) (fun x => Z roots y x^2)/G^(k+1) - boxSum P R G (markedTest f m)| ≤
       B^2*((4*(k:ℝ)*(k-1:ℝ)+(k+1:ℝ)^2)/d) := by
  intro P G y
  let D := projectedDiagonal m y ⌊R⌋₊ P
  have hG := mass_positive P hR.le
  have hy (r) (hr : r∈support ⌊R⌋₊ P) : |y r|≤B :=
    bound _ (point_in_cube hR (support_box.mp hr).1)
  have pos : 1 ≤ k := Nat.zero_lt_of_lt m.isLt
  have card : Fintype.card (Remaining m)=k-1 := by
    cases k with
    | zero => omega
    | succ n => simp [Remaining]
  have H := Scheme11Euler.conditioned_polynomial hW hd m roots inj hB hy (by
    rw [card,Nat.cast_sub pos,Nat.cast_one,sub_add_cancel]
    exact cap)
  have Gfloor : sieveMass P (⌊R⌋₊:ℝ)=G := by simp [G,sieveMass]
  change |_-D|≤_* (sieveMass P (⌊R⌋₊:ℝ))^_ * _ at H
  rw [Gfloor,card,Nat.cast_sub pos,Nat.cast_one,sub_add_cancel,show k-1+2=k+1 by omega] at H
  have H₁ : |modelMean (sifted roots m) (fun x => Z roots y x^2)/G^(k+1)-D/G^(k+1)|≤
      B^2*(4*(k:ℝ)*(k-1:ℝ)/d) := by
    apply divide_estimate hG
    convert H using 1
    ring
  have H₂ := Scheme11Box.folded_removal supp m hW hd hR (sq_nonneg B) (fun r hr => by
    have cube := point_in_cube hR hr
    unfold markedTest pairTest
    rw [abs_mul,pow_two]
    exact mul_le_mul (bound _ (fun i => cube (some i))) (bound _ (fun i => cube (secondSlot m i)))
      (abs_nonneg _) hB)
  apply (abs_sub_le _ (D/G^(k+1)) _).trans
  have h₂ : |D/G^(k+1)-boxSum P R G (markedTest f m)|≤B^2*((k+1:ℝ)^2/d) := by
    rw [abs_sub_comm]
    simpa [boxSum,atomProb,P,G,D,y] using H₂
  exact (add_le_add H₁ h₂).trans_eq (by ring)

private theorem scale_error {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ℕ) (R G L : ℝ)
    (f : Point ι→ℝ) {n : ℕ} (hn : Fintype.card ι=n) {M A I E : ℝ}
    (hg : 0<G) (hl : 0≤L) (h : |M/G^n-boxSum P R G f|≤A) (hb : |boxSum P R L f-I|≤E) :
    |M/L^n-I|≤(G/L)^n*A+E := by
  have fac : M/L^n=(G/L)^n*(M/G^n) := by rw [div_pow]; field_simp [hg.ne']
  rw [fac]
  apply (abs_sub_le _ (boxSum P R L f) _).trans
  apply add_le_add _ hb
  rw [box_scale P R G L hg.ne' f,hn,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (div_nonneg hg.le hl) _)]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (div_nonneg hg.le hl) _)

private theorem pre_pos (W D : ℕ) : 0<preMod W D :=
  Nat.mul_pos (prod_pos (fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos)) (primorial_pos _)

def doubleTest (f : Point (Fin k) → ℝ) (m : Fin k) (x : V (k+1)) :=
  f (Fin.tail x)*f (Function.update (Fin.tail x) m (x 0))

theorem contDiff_doubleTest (hf : ContDiff ℝ 1 f) (m : Fin k) : ContDiff ℝ 1 (doubleTest f m) := by
  have htail : ContDiff ℝ 1 (Fin.tail (α:=fun _ : Fin (k+1) => ℝ)) := contDiff_pi.mpr fun i => contDiff_apply _ _ _
  have hreplace : ContDiff ℝ 1 (fun x : V (k+1) => Function.update (Fin.tail x) m (x 0)) := by
    apply contDiff_pi.mpr; intro i; by_cases h : i=m
    · subst i; simpa using (show ContDiff ℝ 1 (fun x : V (k+1) => x 0) from contDiff_apply _ _ _)
    · simpa [Function.update_of_ne h,Fin.tail] using (show ContDiff ℝ 1 (fun x : V (k+1) => x i.succ) from contDiff_apply _ _ _)
  exact (hf.comp htail).mul (hf.comp hreplace)

/-- The additional coordinate integrates out to the usual marginal. -/
theorem double_cube_J (hf : ContDiff ℝ 1 f) (m : Fin k) :
    mean (doubleTest f m) = mean (fun x : V k => f x * integrate m f x) := by
  rw [split_inner (0:Fin (k+1)) (contDiff_doubleTest hf m).continuous]
  simp only [Fin.insertNth_zero,doubleTest,Fin.tail_cons,Fin.cons_zero,intervalIntegral.integral_const_mul]
  rfl

theorem marginal_square {n : ℕ} {g : Point (Fin (n+1)) → ℝ}
    (hg : Continuous g) (m : Fin (n+1)) :
    mean (fun x : V (n+1) => g x * integrate m g x) =
      mean (fun x : V n => (∫ t in (0:ℝ)..1,g (m.insertNth t x))^2) := by
  rw [split_inner m (f:=fun x : V (n+1) => g x * integrate m g x) (hg.mul (continuous_integrate m hg))]
  unfold integrate
  simp_rw [Fin.update_insertNth,intervalIntegral.integral_mul_const,pow_two]

theorem option_box (f : Point (Fin k) → ℝ) (m : Fin k) (P : ℕ) (R L : ℝ) :
    boxSum P R L (markedTest f m)=boxSum P R L (doubleTest f m) := by
  unfold boxSum
  let g : (Option (Fin k)→ℕ)→(Fin (k+1)→ℕ) := fun b => Fin.cons (α:=fun _ => ℕ) (b none) (b ∘ some)
  apply sum_bij (fun b _ => g b)
  · intro b hb; apply Fintype.mem_piFinset.mpr; intro i
    exact Fin.cases (Fintype.mem_piFinset.mp hb none) (fun j => Fintype.mem_piFinset.mp hb (some j)) i
  · intro a _ b _ he; funext j
    cases j with
    | none => exact congrFun he 0
    | some i => exact congrFun he i.succ
  · intro r hr
    let b := fun o : Option (Fin k) => o.elim (r 0) (Fin.tail r)
    have hb : b∈atomBox (Option (Fin k)) P R := by
      apply Fintype.mem_piFinset.mpr; intro j
      cases j with
      | none => exact Fintype.mem_piFinset.mp hr 0
      | some i => exact Fintype.mem_piFinset.mp hr i.succ
    refine ⟨b,hb,?_⟩; funext i; exact Fin.cases rfl (fun _ => rfl) i
  · intro b _
    apply congrArg₂ (·*·)
    · unfold markedTest pairTest doubleTest
      apply congrArg₂ (·*·)
      · rfl
      · apply congrArg f
        funext i
        by_cases h : i=m <;> simp [logPoint,pulled,g,secondSlot,h,Function.update_of_ne,Fin.tail]
    · rw [Fintype.prod_option,Fin.prod_univ_succ]; rfl


theorem ordinary_model_to_I (hf : ContDiff ℝ 1 f) (supp : simplexSupport f)
    (hB : 0 ≤ B) (bound : ∀ x, inCube x → |f x| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W d : ℕ}, W≠0 → 0<d → (k:ℝ)^2 ≤ d →
    ∀ {R : ℝ}, 1<R → ∀ roots : Roots (Fin k) ⌊R⌋₊ (preMod W (d+1)),
    (∀ p,Function.Injective (roots p)) →
    let P := preMod W (d+1)
    let L := residueDensity P*Real.log R
    let y := fun r : Fin k→ℕ => f (logPoint R r)
    |modelMean full (fun x => Z roots y x^2)/L^k - mean (squareTest f)| ≤
      (sieveMass P R/L)^k * (B^2*((2*(k:ℝ)^2+((k*(k-1)/2:ℕ):ℝ))/d)) +
        abelError k P R C := by
  obtain ⟨C,hC,H⟩ := full_sieve_transfer k (squareTest f) (hf.pow 2)
  refine ⟨C,hC,?_⟩
  intro W d hW hd cap R hR roots hi P L y
  refine scale_error P R _ L (squareTest f) (Fintype.card_fin _) (mass_positive P hR.le)
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_pos hR).le)
    (Scheme11Box.ordinary_box_estimate supp hB bound hW hd cap hR roots hi) ?_
  rw [box_as_atomic]
  exact H (pre_pos W _) hR

theorem prime_model_to_J (hf : ContDiff ℝ 1 f) (supp : simplexSupport f)
    (hB : 0 ≤ B) (bound : ∀ x, inCube x → |f x| ≤ B) (m : Fin k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W d : ℕ}, W≠0 → 0<d → 2*(k:ℝ)*(k-1:ℝ) ≤ d →
    ∀ {R : ℝ}, 1<R → ∀ roots : Roots (Fin k) ⌊R⌋₊ (preMod W (d+1)),
    (∀ p,Function.Injective (roots p)) →
    let P := preMod W (d+1)
    let L := residueDensity P*Real.log R
    let y := fun r : Fin k→ℕ => f (logPoint R r)
    |modelMean (sifted roots m) (fun x => Z roots y x^2)/L^(k+1) -
        mean (fun x : V k => f x * integrate m f x)| ≤
      (sieveMass P R/L)^(k+1) * (B^2*((4*(k:ℝ)*(k-1:ℝ)+(k+1:ℝ)^2)/d)) +
        abelError (k+1) P R C := by
  obtain ⟨C,hC,H⟩ := full_sieve_transfer (k+1) (doubleTest f m) (contDiff_doubleTest hf m)
  refine ⟨C,hC,?_⟩
  intro W d hW hd cap R hR roots hi P L y
  refine scale_error P R _ L (markedTest f m) (by simp : Fintype.card (Option (Fin k))=k+1)
    (mass_positive P hR.le)
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_pos hR).le)
    (Scheme11Box.prime_box_estimate supp hB bound hW hd cap hR m roots hi) ?_
  rw [Scheme11Box.option_box,box_as_atomic,← Scheme11Box.double_cube_J hf m]
  exact H (pre_pos W _) hR

end
end Erdos287.Scheme11Box
