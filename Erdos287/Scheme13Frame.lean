import Erdos287.Scheme13Retention
import Erdos287.Scheme12Projection

namespace Erdos287.Scheme13Frame
open Finset Real Erdos287GapTheory.AffineSieve Transfer LocalModel Ordinary PrimeConditioned
open Scheme12FarCDF Scheme12Relative Scheme13FarPresieve Scheme13Dimensions
open Scheme13BoxLaw Scheme13Tilt Scheme13Normalizers Scheme13Collisions Scheme13Truncation
open Scheme13Retention
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K P : ℕ} {N h W : ℝ}

def tensor (v : ℕ → ℝ) (r : ι → ℕ) := ∏ i, v (r i)

def marked (v : ℕ → ℝ) (m i : ι) := fun r : ℕ => if i=m then v r else v r ^ 2

structure Frame (K P : ℕ) (N h W : ℝ) : Prop where
  shape : Shape K h W
  nn : 0 ≤ N
  onset : dy 39999 ≤ log N
  pos : 0 < P
  pre : log P ≤ dy 7100
  small : ∀ p : ℕ, p.Prime → p ≤ precut K+1 → p ∣ P

section Frame
variable (f : Frame K P N h W)
include f

theorem Frame.hn : 1 < N := (Real.log_pos_iff f.nn).mp ((dy_pos _).trans_le f.onset)
theorem Frame.hl : 2 ≤ residueDensity P * log N * h := bulk f.pos f.pre f.onset f.shape
theorem Frame.lower : 0 < residueDensity P * log N * h := lt_of_lt_of_le zero_lt_two f.hl

theorem Frame.moments : Moments P N h W :=
  three_moments f.nn f.pos f.pre f.onset f.shape.small f.shape.wpos f.shape.cap

theorem Frame.first_pos : 0 < first P N h W :=
  pos_of_mul_pos_left
    (show 0 < first P N h W * (residueDensity P * log N * h)⁻¹ by
      rw [← div_eq_mul_inv]
      exact lt_of_lt_of_le (by norm_num) (scalar f.shape f.moments).1)
    (inv_nonneg.mpr f.lower.le)

theorem Frame.heavy : 1 ≤ second P N h W := by
  have t := (le_div_iff₀ f.lower).mp (scalar f.shape f.moments).2.1
  linarith only [f.hl,t]

theorem Frame.second_pos : 0 < second P N h W := zero_lt_one.trans_le f.heavy

theorem Frame.score :
    let p := (first P N h W)^2 / (second P N h W * (residueDensity P * log N))
    1 ≤ log N*p ∧ 1 ≤ log N*p^2 ∧ (1-τ)*(1/50)*(868*log 2-11/10) ≤ (K:ℝ)*p := by
  have b := scalar f.shape f.moments
  exact xp_bounds f.shape f.onset (efficiency f.shape
    (pos_of_mul_pos_left f.lower f.shape.hpos.le) b.1 f.second_pos b.2.2)

theorem Frame.val_nn (r : ℕ) : 0 ≤ value N h W r := (value_bounds f.hn f.shape.hpos r).1
theorem Frame.val_le (r : ℕ) : value N h W r ≤ 1 := (value_bounds f.hn f.shape.hpos r).2

theorem Frame.one_law : Law P N (value N h W) :=
  ⟨f.val_nn,value_anti f.hn f.shape.hpos,f.first_pos⟩

theorem Frame.two_law : Law P N (fun r => value N h W r ^ 2) :=
  ⟨fun _ => sq_nonneg _, fun {_ _} a b => pow_le_pow_left₀ (f.val_nn _)
    (f.one_law.anti a b) _,f.second_pos⟩

omit [DecidableEq ι] in
theorem Frame.tensor_nn (r : ι → ℕ) : 0 ≤ tensor (value N h W) r :=
  prod_nonneg fun _ _ => f.val_nn _

omit [DecidableEq ι] in
theorem Frame.tensor_le (r : ι → ℕ) : tensor (value N h W) r ≤ 1 :=
  prod_le_one (fun _ _ => f.val_nn _) (fun _ _ => f.val_le _)

theorem Frame.decreases :
    Scheme12Deletion.Decreasing (ι:=ι) (tensor (value N h W)) (bound N) P := by
  refine ⟨fun r _ => f.tensor_nn r,fun r hr s hs dv => ?_⟩
  have a {w : ι → ℕ} (hw : w ∈ support (bound N) P) (i : ι) : 0 < w i :=
    (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hw).1 i)).1
  exact prod_le_prod (fun i _ => f.val_nn _) (fun i _ =>
    f.one_law.anti (a hs i) (Nat.le_of_dvd (a hr i) (dv i)))

theorem Frame.mgf : total P N (fun r => tilted N h W r * value N h W r ^ 2) ≤
    second P N h W * exp (rate W) := tilt_ratio f.shape f.moments f.lower

theorem Frame.mgf_marked : total P N (fun r => tilted N h W r * value N h W r) ≤
    first P N h W * exp 1 := by
  unfold first total
  rw [sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [div_mul_eq_mul_div,mul_comm (value N h W r)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases e : arg N h r ≤ W-1
  · have wp := f.shape.wpos
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ((div_le_one (by linarith : 0 < W)).mpr (by linarith))) (f.val_nn _)
  · simp [value,cut,e]
end Frame

theorem remaining_count (m : ι) : Fintype.card (Remaining m) = Fintype.card ι - 1 := by
  change Fintype.card {i : ι // ¬i=m} = _
  rw [Fintype.card_subtype_compl (fun i => i=m)]
  simp

theorem unmarked (f : Frame (Fintype.card ι) P N h W) :
    (1-2/1000000) * (second P N h W)^(Fintype.card ι) ≤
      joint (ι:=ι) P N (fun _ r => value N h W r ^ 2) := by
  have a := joint_lower (fun _ : ι => f.two_law) f.hn f.shape f.small (fun _ => rate W)
    (by rw [sum_const,card_univ,nsmul_eq_mul]; linarith) (fun _ => f.mgf)
  rw [prod_const,card_univ] at a
  exact a

theorem with_mark (f : Frame (Fintype.card ι) P N h W) (m : ι) :
    (1-2/1000000) * (first P N h W * (second P N h W)^(Fintype.card ι-1)) ≤
      joint P N (marked (value N h W) m) := by
  let v := marked (value N h W) m
  have y : v m = value N h W := funext fun _ => if_pos rfl
  have q (i : ι) (e : i ≠ m) : v i = fun r => value N h W r ^ 2 := funext fun _ => if_neg e
  have hv (i : ι) : Law P N (v i) := by
    by_cases e : i = m
    · rw [e,y]; exact f.one_law
    · rw [q _ e]; exact f.two_law
  let u := fun i : ι => rate W + if i=m then 1 else 0
  have hu : (∑ i, u i) ≤ (Fintype.card ι:ℝ)*rate W + 1 := by
    simp [u,sum_add_distrib]
  have ha (i : ι) : total P N (fun r => tilted N h W r * v i r) ≤ total P N (v i) * exp (u i) := by
    by_cases e : i = m
    · have p : 0 ≤ rate W := add_nonneg (drift_range f.shape).1
        (mul_nonneg (by norm_num) (one_div_pos.mpr (dy_pos _)).le)
      have h1 := f.mgf_marked.trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (le_add_of_nonneg_left p)) f.first_pos.le)
      rw [e,y]; simpa only [u,if_true,first] using h1
    · rw [q _ e]; simpa only [u,e,if_false,add_zero,second] using f.mgf
  have b := joint_lower hv f.hn f.shape f.small u hu ha
  have l : (∏ i, total P N (v i)) = first P N h W * (second P N h W)^(Fintype.card ι-1) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ m]
    have z : ∀ i : Remaining m, v i = fun r => value N h W r ^ 2 :=
      fun i => funext fun r => if_neg i.property
    simp only [y,z,prod_const,card_univ,remaining_count]
    rfl
  rw [l] at b
  exact b

end
end Erdos287.Scheme13Frame
