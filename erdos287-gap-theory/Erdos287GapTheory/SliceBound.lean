import Erdos287GapTheory.SimplexTransfer

namespace Erdos287GapTheory.AffineSieve.Transfer
open Finset
open scoped Classical
noncomputable section
namespace Slice

/-- A pair bounds the absolute value and the absolute derivative. -/
abbrev Bounds := ℝ×ℝ
def plus (a b : Bounds) : Bounds := (a.1+b.1,a.2+b.2)
def times (a b : Bounds) : Bounds := (a.1*b.1,a.2*b.1+a.1*b.2)
def power (a : Bounds) : ℕ→Bounds
  | 0 => (1,0)
  | n+1 => times (power a n) a

structure Controls (f : ℝ→ℝ) (a : Bounds) (t : ℝ) : Prop where
  diff : DifferentiableAt ℝ f t
  value : |f t|≤a.1
  slope : |deriv f t|≤a.2

private theorem constant (t c : ℝ) : Controls (fun _ => c) (|c|,0) t :=
  ⟨differentiableAt_const c,le_rfl,by simp⟩

private theorem add {f g : ℝ→ℝ} {a b : Bounds} {t : ℝ} (hf : Controls f a t) (hg : Controls g b t) :
    Controls (fun u => f u+g u) (plus a b) t := by
  refine ⟨hf.diff.add hg.diff,(abs_add_le ..).trans (add_le_add hf.value hg.value),?_⟩
  rw [deriv_fun_add hf.diff hg.diff]
  exact (abs_add_le ..).trans (add_le_add hf.slope hg.slope)

private theorem mul {f g : ℝ→ℝ} {a b : Bounds} {t : ℝ} (hf : Controls f a t) (hg : Controls g b t) :
    Controls (fun u => f u*g u) (times a b) t := by
  refine ⟨hf.diff.mul hg.diff,?_,?_⟩
  · rw [abs_mul]; exact mul_le_mul hf.value hg.value (abs_nonneg _) ((abs_nonneg _).trans hf.value)
  · rw [deriv_fun_mul hf.diff hg.diff]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hf.slope hg.value (abs_nonneg _) ((abs_nonneg _).trans hf.slope))
      (mul_le_mul hf.value hg.slope (abs_nonneg _) ((abs_nonneg _).trans hf.value))

private theorem pow {f : ℝ→ℝ} {a : Bounds} {t : ℝ} (hf : Controls f a t) (n : ℕ) :
    Controls (fun u => (f u)^n) (power a n) t := by
  induction n with
  | zero => simpa [power] using constant t 1
  | succ n ih => simpa only [pow_succ,power] using mul ih hf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem coordinate_jets (x : Point ι) (hx : inCube x) (i : ι)
    {t : ℝ} (ht : t∈Set.Icc 0 1) :
    let K := (Fintype.card ι:ℝ)+1
    let s := fun u => slack (Function.update x i u)
    let z := fun u => squareSum (Function.update x i u)
    Controls s (K,1) t ∧ Controls z (K,2) t := by
  intro K s z
  let S := ∑ j∈univ.erase i,x j
  let Z := ∑ j∈univ.erase i,(x j)^2
  have es : s = fun u => 1-(S+u) := by
    funext u; unfold s slack
    rw [← sum_erase_add univ (Function.update x i u) (mem_univ i),Function.update_self]
    congr 2
    exact sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  have ez : z = fun u => Z+u^2 := by
    funext u; unfold z squareSum
    rw [← sum_erase_add univ (fun j => (Function.update x i u j)^2) (mem_univ i),Function.update_self]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hc (j : ι) : Function.update x i t j∈Set.Icc 0 1 := by
    by_cases he : j=i
    · simpa [he] using ht
    · simpa [Function.update_of_ne he] using hx j
  have hsum {f : ι→ℝ} (h : ∀ j, f j∈Set.Icc 0 1) :
      0≤∑ j,f j ∧ ∑ j,f j≤(Fintype.card ι:ℝ) :=
    ⟨sum_nonneg fun j _ => (h j).1,by simpa using (sum_le_sum (s:=univ) (fun j _ => (h j).2))⟩
  have hs := hsum hc
  have hz := hsum (f:=fun j => (Function.update x i t j)^2)
    (fun j => ⟨sq_nonneg _,by nlinarith [(hc j).1,(hc j).2,mul_nonneg (hc j).1 (sub_nonneg.mpr (hc j).2)]⟩)
  have ds : HasDerivAt s (-1) t := by
    rw [es]
    simpa only using (((hasDerivAt_id' t).const_add S).const_sub (1:ℝ))
  have dz : HasDerivAt z (2*t) t := by
    rw [ez]
    simpa using ((hasDerivAt_pow 2 t).const_add Z)
  refine ⟨⟨ds.differentiableAt,?_,by simp [ds.deriv]⟩,⟨dz.differentiableAt,?_,?_⟩⟩
  · dsimp [s,slack,K]; rw [abs_le]; constructor <;> linarith [hs.1,hs.2,Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
  · dsimp [z,squareSum,K]; rw [abs_of_nonneg hz.1]; linarith [hz.2]
  · rw [dz.deriv,abs_of_nonneg (by linarith [ht.1] : 0≤2*t)]; linarith [ht.2]

def tailBounds (K : ℝ) : List Maynard.Term → Bounds
  | [] => (0,0)
  | u::l => plus (times (times (|((u.2.2):ℝ)|,0) (power (K,1) (u.1-3)))
                     (power (K,2) u.2.1)) (tailBounds K l)

/-- Explicit finite arithmetic in the ten rational coefficients. The
second component is a uniform bound for every coordinate derivative. -/
def witnessBounds (k : ℕ) : Bounds :=
  let K := (k:ℝ)+1
  times (K^3,3*K^2) (tailBounds K Maynard.Short.witness)

theorem witness_slice (x : Point ι) (hx : inCube x) (i : ι) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    Controls (fun u => testF (Function.update x i u)) (witnessBounds (Fintype.card ι)) t := by
  let K := (Fintype.card ι:ℝ)+1
  let s := fun u => slack (Function.update x i u)
  let z := fun u => squareSum (Function.update x i u)
  obtain ⟨hs,hz⟩ := coordinate_jets x hx i ht
  have htP (l : List Maynard.Term) : Controls (fun u => tailPoly l (s u) (z u)) (tailBounds K l) t := by
    induction l with
    | nil => simpa [tailPoly,tailBounds] using constant t 0
    | cons a l ih =>
      simpa only [tailBounds,tailPoly,List.map_cons,List.sum_cons] using
        add (mul (mul (constant t (a.2.2:ℝ)) (pow hs (a.1-3))) (pow hz a.2.1)) ih
  have hj : HasDerivAt (fun u => cubeClip (s u)) (3*(max (s t) 0)^2 * deriv s t) t :=
    (hasDerivAt_cubeClip (s t)).comp t hs.diff.hasDerivAt
  have K0 : 0≤K := by dsimp [K]; positivity
  have hm : max (s t) 0 ≤ K := max_le ((le_abs_self (s t)).trans hs.value) K0
  have hm0 : 0 ≤ max (s t) 0 := le_max_right _ _
  have hclip : Controls (fun u => cubeClip (s u)) (K^3,3*K^2) t := by
    refine ⟨hj.differentiableAt,?_,?_⟩
    · unfold cubeClip
      rw [abs_of_nonneg (pow_nonneg hm0 3)]
      exact pow_le_pow_left₀ hm0 hm _
    · rw [hj.deriv,abs_mul,abs_of_nonneg (mul_nonneg (show (0:ℝ)≤3 by norm_num) (sq_nonneg _))]
      calc
        _ ≤ (3*K^2)*1 := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm 2) (by norm_num))
          hs.slope (abs_nonneg _) (by positivity)
        _ = _ := by simp
  exact mul hclip (htP _)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- A convenient decimal ceiling for the dimension-400 witness. -/
theorem numerical_bounds : (witnessBounds 400).1 ≤ 10^61 ∧ (witnessBounds 400).2 ≤ 10^60 := by
  norm_num [witnessBounds,tailBounds,Maynard.Short.witness,power,times,plus]

theorem witness_slice_400 (x : Point (Fin 400)) (hx : inCube x) (i : Fin 400)
    {t : ℝ} (ht : t∈Set.Icc 0 1) :
    Controls (fun u => testF (Function.update x i u)) (10^61,10^60) t := by
  have H := witness_slice x hx i ht
  rw [Fintype.card_fin] at H
  exact ⟨H.diff,H.value.trans numerical_bounds.1,H.slope.trans numerical_bounds.2⟩

private theorem pulled_slice {κ : Type*} [DecidableEq κ] (e : Fin 400→κ) (he : Function.Injective e)
    (x : Point κ) (hx : inCube x) (j : κ) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    Controls (fun u => testF (pulled e (Function.update x j u))) (10^61,10^60) t := by
  by_cases h : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := h
    have eq (u : ℝ) : pulled e (Function.update x (e i) u) = Function.update (pulled e x) i u := by
      funext a; by_cases ha : a=i
      · simp [ha,pulled]
      · simp [pulled,Function.update_of_ne ha,Function.update_of_ne (he.ne ha)]
    simpa only [eq] using witness_slice_400 (pulled e x) (fun a => hx (e a)) i ht
  · have eq (u : ℝ) : pulled e (Function.update x j u) = pulled e x := by
      funext a; exact Function.update_of_ne (fun ha => h ⟨a,ha⟩) _ _
    simp only [eq]
    have v := (witness_slice_400 (pulled e x) (fun a => hx (e a)) 0 (hx (e 0))).value
    refine ⟨differentiableAt_const _,?_,by simp⟩
    simpa only [show x (e 0)=pulled e x 0 from rfl,Function.update_eq_self] using v

theorem phiI_slice_400 (x : Point (Fin 400)) (hx : inCube x) (i : Fin 400)
    {t : ℝ} (ht : t∈Set.Icc 0 1) :
    |deriv (fun u => phiI (Function.update x i u)) t| ≤ 2*10^121 := by
  have H := witness_slice_400 x hx i ht
  have sq := (mul H H).slope
  simpa only [phiI,pow_two] using (sq.trans_eq (by norm_num [times]))

theorem phiJ_slice_400 {κ : Type*} [DecidableEq κ] (e₁ e₂ : Fin 400→κ)
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (x : Point κ) (hx : inCube x) (j : κ) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    |deriv (fun u => phiJ e₁ e₂ (Function.update x j u)) t| ≤ 2*10^121 := by
  have v := (mul (pulled_slice e₁ h₁ x hx j ht) (pulled_slice e₂ h₂ x hx j ht)).slope
  exact v.trans_eq (by norm_num [times])

end Slice
end
end Erdos287GapTheory.AffineSieve.Transfer
