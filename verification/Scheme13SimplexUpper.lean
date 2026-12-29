import verification.Scheme13FibreUpper

/-! Simplex upper bound in the actual box notation, following
D. H. J. Polymath, arXiv:1407.4897, Corollary 6.4. -/
namespace Erdos287.Scheme13SimplexUpper
open Finset Real MeasureTheory Erdos287GapTheory.Maynard.Cube
open Scheme13BoxInner Scheme13FibreUpper
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {n : ℕ} {δ : ℝ} {f : V n → ℝ} {x : V n}

def Vanish (δ : ℝ) (f : V n → ℝ) := ∀ x, δ ≤ ∑ i, x i → f x = 0

def weight (δ : ℝ) (i : Fin n) (x : V n) := δ-(∑ j, x j) + n*x i

def addend (δ : ℝ) (f : V n → ℝ) (i : Fin n) (x : V n) :=
  weight δ i x * (f x)^2

theorem addend_cont (i : Fin n) (hf : Continuous f) : Continuous (addend δ f i) := by
  unfold addend weight
  fun_prop

theorem sum_update (i : Fin n) (x : V n) (t : ℝ) :
    (∑ j, Function.update x i t j) = t + ∑ j ∈ univ.erase i, x j := by
  rw [← add_sum_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _

theorem one_fibre (hk : 2 ≤ n) (zero : Vanish δ f) (hf : Continuous f)
    (i : Fin n) (hx : x ∈ box n δ) :
    op δ i f x * op δ i f x ≤ ratio n * op δ i (addend δ f i) x := by
  let L := δ - ∑ j ∈ univ.erase i, x j
  let v := fun t => f (Function.update x i t)
  have k : 1 < (n:ℝ) := by exact_mod_cast hk
  have l : L ≤ δ := sub_le_self _ (sum_nonneg fun j _ => hx.1 j)
  have a : Continuous v := by
    apply hf.comp
    apply continuous_pi
    intro j
    by_cases eq : j=i
    · simp [eq]; exact continuous_id
    · simp [Function.update_of_ne eq,continuous_const]
  have z (t : ℝ) (ht : L ≤ t) : v t = 0 := by
    apply zero
    rw [sum_update]
    exact sub_le_iff_le_add.mp ht
  rw [← sq]
  refine (fibre k l a z).trans_eq ?_
  congr 1
  unfold op
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp [v,cost,L,addend,weight]
  rw [sum_update,Function.update_self]
  ring

theorem one (i : Fin n) (hd : 0 < δ) : op δ i (fun _ => 1) = fun _ => δ := by
  ext x
  simp only [op,setIntegral_const,Real.volume_real_Icc,sub_zero,smul_eq_mul,mul_one]
  exact max_eq_left (by positivity)

theorem total (i : Fin n) (hd : 0 < δ) (hf : Continuous f) :
    (∫ x in box n δ, op δ i f x) = δ * ∫ x in box n δ, f x := by
  have h := adjoint (δ:=δ) i hf (show Continuous (fun _ => (1:ℝ)) from continuous_const)
  rw [one i hd] at h
  simp only [dot,mul_one,integral_mul_const] at h
  rw [h,mul_comm]

theorem coordinate (hk : 2 ≤ n) (hd : 0 < δ) (zero : Vanish δ f) (hf : Continuous f)
    (i : Fin n) : dot δ f (op δ i f) ≤ ratio n *
      ∫ x in box n δ, addend δ f i x := by
  have a := addend_cont (δ:=δ) i hf
  have b : IntegrableOn (fun x => ratio n * op δ i (addend δ f i) x) (box n δ) :=
    (continuous_const.mul (op_cont i a)).integrableOn_Icc
  have h := setIntegral_mono_on (integrable_pair (op_cont i hf) (op_cont i hf)) b
    measurableSet_Icc (fun _ hx => one_fibre hk zero hf i hx)
  rw [integral_const_mul,total i hd a] at h
  apply le_of_mul_le_mul_left _ hd
  rw [← diagonal hd.le i hf,mul_left_comm δ]
  exact h

theorem price_sum (δ : ℝ) (x : V n) :
    (∑ i, addend δ f i x) = (n:ℝ)*δ*(f x*f x) := by
  unfold addend weight
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  ring

theorem polymath (hk : 2 ≤ n) (hd : 0 < δ) (zero : Vanish δ f) (hf : Continuous f) :
    (∑ i, dot δ f (op δ i f)) ≤ δ * n * ratio n * dot δ f f := by
  have z := sum_le_sum (s:=univ) fun i _ => coordinate hk hd zero hf i
  have good (i : Fin n) (_ : i ∈ univ) : IntegrableOn (addend δ f i) (box n δ) :=
    (addend_cont i hf).integrableOn_Icc
  rw [← mul_sum,← integral_finsetSum _ good] at z
  simp_rw [price_sum] at z
  rw [integral_const_mul] at z
  refine z.trans_eq ?_
  unfold dot
  ring

theorem log_form (hk : 2 ≤ n) (hd : 0 < δ) (zero : Vanish δ f) (hf : Continuous f) :
    (∑ i, dot δ f (op δ i f)) ≤ δ * (log n+1) * dot δ f f := by
  refine (polymath hk hd zero hf).trans (mul_le_mul_of_nonneg_right ?_ (pos _ _))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd.le
  have n1 : 1 < (n:ℝ) := by exact_mod_cast hk
  rw [ratio,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr n1)]
  linarith only [log_le_sub_one_of_pos (show 0 < (n:ℝ) by linarith)]

theorem actual (hk : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1) (h : Scheme13Models.Test f δ) :
    (∑ i, mean (fun x => f x * Erdos287GapTheory.AffineSieve.Transfer.integrate i f x)) ≤
      δ*n*ratio n*mean (Scheme11Box.squareTest f) := by
  have t := Scheme13CubeBridge.test_thin h
  simp_rw [Scheme13CubeBridge.single hu t,Scheme13CubeBridge.mass hu t]
  exact polymath hk hd h.vanishes h.smooth.continuous

end
end Erdos287.Scheme13SimplexUpper
