import Erdos287.Scheme17ThirteenScale

/-! Truncation at exponent 9799/1000000 and relative single and double diagonals. -/
namespace Erdos287.Scheme17ThirteenTruncation
open Finset Real Erdos287GapTheory.AffineSieve Transfer
open Scheme17ThirteenFarCDF Scheme12Relative Scheme17ThirteenFarPresieve Scheme17ThirteenDimensions
open Scheme17ThirteenBoxLaw Scheme17ThirteenTilt Scheme17ThirteenNormalizers Scheme13Collisions
open scoped Classical
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K P : ℕ} {N h W : ℝ}

def bound (N : ℝ) := ⌊N^((9799:ℝ)/1000000)⌋₊
def rate (W : ℝ) := drift W + 8*(1/dy 12000)

theorem rate_bound (c : Shape K h W) :
    (K:ℝ)*rate W + 1 - (9799/1000000)/(h*W) ≤ -19 := by
  have p := c.hpos
  have w := zero_lt_one.trans c.wpos
  have a : (9799/1000000)/(h*W) = 800014*13*9799/1000000 := by
    rw [div_eq_iff (mul_pos p w).ne']
    have b := c.norm
    rw [c.relation] at b
    linarith only [b]
  rw [rate,mul_add,a]
  linarith only [(drift_range c).2,tilted_error c.ku]

theorem exp_small : exp (-19) ≤ τ := by
  have u : 10000000 ≤ exp 19 := by
    refine (show 10000000 ≤ dy 24 by norm_num [dy]).trans ?_
    rw [← Real.log_le_iff_le_exp (dy_pos _),dy,log_pow,Nat.cast_ofNat]
    linarith only [log_two_lt_d9]
  rw [exp_neg]
  unfold τ
  simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num) u)

theorem large_imp {r : ι → ℕ} (hr : r ∈ atomBox ι P N)
    (hn : 1 < N) (c : Shape K h W) (bad : ¬ (∏ i, r i) ≤ bound N) :
    exp ((9799/1000000)/(h*W)) ≤ ∏ i, tilted N h W (r i) := by
  have x := log_pos hn
  have n := zero_lt_one.trans hn
  have p := c.hpos
  have w := zero_lt_one.trans c.wpos
  have a (i : ι) : 0 < r i := (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hr i)).1).1
  have l : N^((9799:ℝ)/1000000) < ((∏ i, r i : ℕ):ℝ) :=
    lt_of_not_ge fun h => bad ((Nat.le_floor_iff (by positivity)).mpr h)
  have z := log_lt_log (by positivity) l
  rw [Nat.cast_prod, log_rpow n, log_prod (fun i _ => Nat.cast_ne_zero.mpr (a i).ne')] at z
  unfold tilted arg
  rw [← Real.exp_sum, exp_le_exp, ← sum_div, ← sum_div]
  field_simp
  linarith only [z]

theorem product_tail {v : ι → ℕ → ℝ} (hv : ∀ i, Law P N (v i)) (hn : 1 < N)
    (c : Shape (Fintype.card ι) h W) (u : ι → ℝ)
    (hu : (∑ i, u i) ≤ (Fintype.card ι:ℝ)*rate W + 1)
    (huv : ∀ i, total P N (fun r => tilted N h W r * v i r) ≤ total P N (v i) * exp (u i)) :
    (∑ r ∈ atomBox ι P N,
      if ¬ (∏ i, r i) ≤ bound N then ∏ i, prob P N (v i) (r i) else 0) ≤ τ := by
  let s := (9799/1000000)/(h*W)
  let w := fun i r => prob P N (v i) r
  have nn (i : ι) (r : ℕ) : 0 ≤ tilted N h W r * w i r :=
    mul_nonneg (exp_pos _).le ((hv i).prob_nn _)
  have mg (i : ι) : (∑ r ∈ sieveAtoms P N, tilted N h W r * w i r) ≤ exp (u i) := by
    simp only [w,prob,← mul_div_assoc,← sum_div]
    rw [div_le_iff₀ (hv i).pos,mul_comm (exp _)]
    exact huv i
  rw [← mul_le_mul_iff_right₀ (exp_pos s),mul_sum]
  calc
    _ ≤ ∑ r ∈ atomBox ι P N, ∏ i, tilted N h W (r i) * w i (r i) := by
      refine sum_le_sum fun r hr => ?_
      split
      next bad =>
        rw [prod_mul_distrib]
        exact mul_le_mul_of_nonneg_right (large_imp hr hn c bad)
          (prod_nonneg fun i _ => (hv i).prob_nn _)
      next => rw [mul_zero]; exact prod_nonneg fun i _ => nn i _
    _ = ∏ i, ∑ r ∈ sieveAtoms P N, tilted N h W r * w i r :=
      (Finset.prod_univ_sum (fun _ : ι => sieveAtoms P N)
        (fun i r => tilted N h W r * w i r)).symm
    _ ≤ ∏ i, exp (u i) := prod_le_prod
      (fun i _ => sum_nonneg fun r _ => nn i r) (fun i _ => mg i)
    _ ≤ exp s * τ := by
      rw [← Real.exp_sum,← div_le_iff₀' (exp_pos s),← Real.exp_sub]
      exact (exp_le_exp.mpr ((sub_le_sub_right hu s).trans
        (rate_bound c))).trans exp_small

theorem cut_le (hn : 1 < N) : bound N ≤ ⌊N⌋₊ :=
  Nat.floor_mono (by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num : (9799:ℝ)/1000000 ≤ 1))

theorem supp_mem (hn : 1 < N) {r : ι → ℕ} :
    r ∈ support (bound N) P ↔ r ∈ atomBox ι P N ∧
      Pairwise (fun i j => (r i).Coprime (r j)) ∧ (∏ i,r i) ≤ bound N := by
  unfold bound
  rw [support_box]
  constructor
  · rintro ⟨a,b,t⟩
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_),b,t⟩
    obtain ⟨e,f⟩ := mem_filter.mp (Fintype.mem_piFinset.mp a i)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp e).1,(mem_Icc.mp e).2.trans (cut_le hn)⟩,f⟩
  · rintro ⟨a,b,t⟩
    have p : 0 < ∏ i,r i := prod_pos fun i _ =>
      (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp a i)).1).1
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_),b,t⟩
    obtain ⟨e,f⟩ := mem_filter.mp (Fintype.mem_piFinset.mp a i)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp e).1,
      (Nat.le_of_dvd p (dvd_prod_of_mem r (mem_univ i))).trans t⟩,f⟩

end
end Erdos287.Scheme17ThirteenTruncation

namespace Erdos287.Scheme17ThirteenRetention
open Finset Real Erdos287GapTheory.AffineSieve Transfer
open Scheme17ThirteenFarCDF Scheme12Relative Scheme17ThirteenFarPresieve Scheme17ThirteenDimensions
open Scheme17ThirteenBoxLaw Scheme17ThirteenTilt Scheme17ThirteenNormalizers Scheme13Collisions Scheme17ThirteenTruncation
open scoped Classical
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K P d : ℕ} {N h W : ℝ}

theorem good_prob {v : ι → ℕ → ℝ} (hv : ∀ i, Law P N (v i)) (hn : 1 < N)
    (c : Shape (Fintype.card ι) h W) (hd : d = precut (Fintype.card ι))
    (small : ∀ p : ℕ, p.Prime → p≤d+1 → p∣P) (u : ι → ℝ)
    (hu : (∑ i, u i) ≤ (Fintype.card ι:ℝ)*rate W + 1)
    (huv : ∀ i, total P N (fun r => tilted N h W r * v i r) ≤ total P N (v i) * exp (u i)) :
    1-2/1000000 ≤ ∑ r ∈ support (bound N) P, ∏ i, prob P N (v i) (r i) := by
  have k := c.kp
  have hd' : 0 < d := by rw [hd,precut]; positivity
  have q := shared hv hd' small
  have eq : (Fintype.card ι:ℝ)^2/d = 1/1000000 := by
    rw [hd,precut,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  rw [eq] at q
  have z := product_tail hv hn c u hu huv
  let S := atomBox ι P N
  let m := fun r : ι → ℕ => ∏ i, prob P N (v i) (r i)
  have all : (∑ r ∈ S, m r) = 1 := by
    unfold m S atomBox
    rw [← prod_univ_sum (fun _ : ι => sieveAtoms P N) (fun i r => prob P N (v i) r)]
    exact prod_eq_one fun i _ => (hv i).prob_unit
  have good : support (ι:=ι) (bound N) P = S.filter (fun r =>
      Pairwise (fun i j => (r i).Coprime (r j)) ∧ (∏ i,r i) ≤ bound N) := by
    ext r
    rw [supp_mem hn,mem_filter]
  rw [good,sum_filter]
  let bad := fun r : ι → ℕ => ¬Pairwise (fun i j => (r i).Coprime (r j))
  let out := fun r : ι → ℕ => ¬(∏ i,r i) ≤ bound N
  apply le_trans (b:=(∑ r ∈ S, m r) - (∑ r ∈ S, if bad r then m r else 0) -
      (∑ r ∈ S, if out r then m r else 0))
  · rw [all]
    exact le_trans (by unfold τ; norm_num : (1:ℝ)-2/1000000 ≤ 1-1/1000000-τ)
      (sub_le_sub (sub_le_sub_left q _) z)
  · rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun r _ => ?_
    have nn : 0 ≤ m r := prod_nonneg fun i _ => (hv i).prob_nn _
    unfold bad out
    unfold m at nn ⊢
    split_ifs <;> first | linarith only [nn] | tauto

def joint (P : ℕ) (N : ℝ) (v : ι → ℕ → ℝ) :=
  ∑ r ∈ support (bound N) P, ∏ i, v i (r i) / ((r i).totient:ℝ)

theorem joint_lower {v : ι → ℕ → ℝ} (hv : ∀ i, Law P N (v i)) (hn : 1 < N)
    (c : Shape (Fintype.card ι) h W)
    (small : ∀ p : ℕ, p.Prime → p≤precut (Fintype.card ι)+1 → p∣P)
    (u : ι → ℝ) (hu : (∑ i, u i) ≤ (Fintype.card ι:ℝ)*rate W + 1)
    (huv : ∀ i, total P N (fun r => tilted N h W r * v i r) ≤ total P N (v i) * exp (u i)) :
    (1-2/1000000) * (∏ i, total P N (v i)) ≤ joint P N v := by
  have z := good_prob hv hn c rfl small u hu huv
  simp only [prob,prod_div_distrib,← sum_div] at z
  unfold joint
  simp only [prod_div_distrib]
  exact (le_div_iff₀ (prod_pos fun i _ => (hv i).pos)).mp z

theorem joint_upper {v : ι → ℕ → ℝ} (hv : ∀ i r, 0 ≤ v i r) (hn : 1 < N) :
    joint P N v ≤ ∏ i, total P N (v i) := by
  unfold total
  rw [prod_univ_sum (fun _ : ι => sieveAtoms P N)
    (fun i r => v i r / (r.totient:ℝ))]
  apply sum_le_sum_of_subset_of_nonneg (fun r hr => (supp_mem hn |>.mp hr).1)
  exact fun _ _ _ => prod_nonneg fun _ _ => div_nonneg (hv _ _) (Nat.cast_nonneg _)

end
end Erdos287.Scheme17ThirteenRetention

namespace Erdos287.Scheme17ThirteenFrame
open Finset Real Erdos287GapTheory.AffineSieve Transfer LocalModel Ordinary PrimeConditioned
open Scheme17ThirteenFarCDF Scheme12Relative Scheme17ThirteenFarPresieve Scheme17ThirteenDimensions
open Scheme17ThirteenBoxLaw Scheme17ThirteenTilt Scheme17ThirteenNormalizers Scheme13Collisions Scheme17ThirteenTruncation
open Scheme17ThirteenRetention
open scoped Classical
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K P : ℕ} {N h W : ℝ}

structure Frame (K P : ℕ) (N h W : ℝ) : Prop where
  shape : Shape K h W
  nn : 0 ≤ N
  onset : dy 299999 ≤ log N
  pos : 0 < P
  pre : log P ≤ dy 82000
  small : ∀ p : ℕ, p.Prime → p ≤ precut K+1 → p ∣ P

section Frame
variable (f : Frame K P N h W)
include f

theorem Frame.hn : 1 < N := (Real.log_pos_iff f.nn).mp ((dy_pos _).trans_le f.onset)
theorem Frame.hl : 2 ≤ residueDensity P * log N * h := bulk f.pos f.pre f.onset f.shape
theorem Frame.lower : 0 < residueDensity P * log N * h := lt_of_lt_of_le zero_lt_two f.hl

theorem Frame.moments : SharpMoments P N h W :=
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
    1 ≤ log N*p ∧ 1 ≤ log N*p^2 ∧ 76792/1000 ≤ (K:ℝ)*p := by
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
end Erdos287.Scheme17ThirteenFrame

namespace Erdos287.Scheme17ThirteenDiagonal
open Finset Erdos287GapTheory.AffineSieve Transfer LocalModel Ordinary PrimeConditioned
open Scheme17ThirteenFrame Scheme17ThirteenBoxLaw Scheme17ThirteenNormalizers Scheme17ThirteenTruncation Scheme13Collisions
open scoped Classical
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℕ} {N h W : ℝ}

def rest (m : ι) (u : ι → ℕ) : Remaining m → ℕ := fun i => u i

def invs (m : ι) (u : ι → ℕ) := ∏ i : Remaining m, ((u i).totient:ℝ)⁻¹

theorem ordinary_eq (P : ℕ) (N : ℝ) (v : ℕ → ℝ) :
    diagonal (ι:=ι) (tensor v) (bound N) P =
      Scheme17ThirteenRetention.joint (ι:=ι) P N (fun _ r => v r ^ 2) := by
  refine sum_congr rfl fun r _ => ?_
  simp only [tensor,div_eq_mul_inv,prod_mul_distrib,prod_pow]

theorem ordinary_bounds (f : Frame (Fintype.card ι) P N h W) :
    let D := diagonal (ι:=ι) (tensor (value N h W)) (bound N) P
    (1-2/1000000) * (second P N h W)^(Fintype.card ι) ≤ D ∧
      D ≤ (second P N h W)^(Fintype.card ι) := by
  dsimp only
  rw [ordinary_eq]
  refine ⟨unmarked f,?_⟩
  have a := Scheme17ThirteenRetention.joint_upper (P:=P) (ι:=ι)
    (v:=fun _ r => value N h W r ^ 2) (fun _ _ => sq_nonneg _) f.hn
  rw [prod_const,card_univ] at a
  exact a

theorem cross (m : ι) (v : ℕ → ℝ) (P : ℕ) (N : ℝ) :
    (∑ u ∈ projected m (bound N) P, folded m (tensor v) (bound N) P u *
      tensor v (rest m u) * invs m u) = Scheme17ThirteenRetention.joint P N (marked v m) := by
  have maps (r : ι → ℕ) (hr : r ∈ support (bound N) P) :
      eraseSlot m r ∈ projected m (bound N) P := mem_image_of_mem (eraseSlot m) hr
  unfold Scheme17ThirteenRetention.joint
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun u _ => ?_
  rw [folded,sum_mul,sum_mul]
  refine sum_congr rfl fun r hr => ?_
  have e : rest m u = fun i : Remaining m => r i := by
    funext i
    rw [rest,← (mem_filter.mp hr).2]
    simp [eraseSlot,Function.update_of_ne i.property]
  have z : invs m u = ∏ i : Remaining m, ((r i).totient:ℝ)⁻¹ := by
    rw [invs]
    exact prod_congr rfl fun i _ => congrArg (fun a : ℕ => (a.totient:ℝ)⁻¹) (congrFun e i)
  rw [z,e,tensor,tensor,Fintype.prod_eq_mul_prod_subtype_ne _ m]
  conv_rhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ m]
  have a (i : Remaining m) : marked v m i (r i) = v (r i)^2 := if_neg i.property
  simp only [a,show marked v m m (r m) = v (r m) from if_pos rfl,div_eq_mul_inv,
    prod_mul_distrib,prod_pow]
  ring

theorem reference (m : ι) (v : ℕ → ℝ) (hn : 1 < N) (P : ℕ) :
    (∑ u ∈ projected m (bound N) P, tensor v (rest m u) ^ 2 * invs m u) ≤
      (total P N (fun r => v r ^ 2))^(Fintype.card ι-1) := by
  have inj : Set.InjOn (rest m) ↑(projected m (bound N) P) := by
    intro u hu u' hu' he
    funext i
    by_cases h : i = m
    · subst i
      exact (projected_unit m hu).trans (projected_unit m hu').symm
    · exact congrFun he ⟨i,h⟩
  let f : (Remaining m → ℕ) → ℝ := fun u => ∏ i, v (u i)^2 / ((u i).totient:ℝ)
  have sub : (projected m (bound N) P).image (rest m) ⊆ atomBox (Remaining m) P N := by
    intro u hu
    obtain ⟨_,hu',rfl⟩ := mem_image.mp hu
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu'
    refine Fintype.mem_piFinset.mpr fun i => ?_
    change eraseSlot m r i ∈ sieveAtoms P N
    rw [eraseSlot, Function.update_of_ne i.property]
    exact Fintype.mem_piFinset.mp ((supp_mem hn).mp hr).1 i
  have eq : ∑ u ∈ atomBox (Remaining m) P N, f u =
      (total P N (fun r => v r ^ 2))^(Fintype.card ι-1) := by
    unfold f atomBox
    rw [← prod_univ_sum (fun _ : Remaining m => sieveAtoms P N)
      (fun _ r => v r ^ 2 / ((r.totient):ℝ)),prod_const,card_univ,remaining_count]
    rfl
  rw [← eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f:=f)
    (fun i _ _ => prod_nonneg fun j _ => div_nonneg (sq_nonneg _) (by positivity)))
  rw [sum_image inj]
  refine le_of_eq (sum_congr rfl fun u _ => ?_)
  simp only [f, tensor, rest, invs, div_eq_mul_inv, prod_mul_distrib, prod_pow]

theorem tangent (m : ι) (v : ℕ → ℝ) (hn : 1 < N) (P : ℕ) (a : ℝ) :
    2*a*Scheme17ThirteenRetention.joint P N (marked v m) -
        a^2*(total P N (fun r => v r ^ 2))^(Fintype.card ι-1) ≤
      projectedDiagonal m (tensor v) (bound N) P := by
  refine le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (reference m v hn P) (sq_nonneg a)) _) ?_
  rw [← cross, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun u _ => ?_
  change _ ≤ (folded m (tensor v) (bound N) P u)^2 * invs m u
  have nn : 0 ≤ invs m u := prod_nonneg fun i _ => by positivity
  linarith only [mul_nonneg (sq_nonneg (folded m (tensor v) (bound N) P u -
    a*tensor v (rest m u))) nn]

theorem single_bound (f : Frame (Fintype.card ι) P N h W) (m : ι) :
    (1-4/1000000) * (second P N h W ^ (Fintype.card ι-1) * first P N h W ^ 2) ≤
      projectedDiagonal m (tensor (value N h W)) (bound N) P := by
  refine le_trans ?_ (tangent m (value N h W) f.hn P (first P N h W))
  have e := mul_le_mul_of_nonneg_left (with_mark f m)
    (mul_nonneg (show (0:ℝ)≤2 by norm_num) f.first_pos.le)
  unfold second at *
  linarith only [e]

end
end Erdos287.Scheme17ThirteenDiagonal

namespace Erdos287.Scheme17ThirteenRelativeBoxes
open Finset Erdos287GapTheory.AffineSieve Transfer LocalModel Ordinary PrimeConditioned
open Scheme12Relative Scheme13Gram Scheme17ThirteenDiagonal Scheme17ThirteenFrame
open Scheme17ThirteenBoxLaw Scheme17ThirteenNormalizers Scheme17ThirteenTruncation Scheme17ThirteenFarPresieve
open scoped Classical
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K J P d : ℕ} {N h W : ℝ}

theorem models (hw : J ≠ 0)
    (f : Frame (Fintype.card ι) (preMod J (precut (Fintype.card ι)+1)) N h W)
    (r : Roots ι (bound N) (preMod J (precut (Fintype.card ι)+1)))
    (inj : ∀ p, Function.Injective (r p)) :
    let P := preMod J (precut (Fintype.card ι)+1)
    let y := tensor (ι:=ι) (value N h W)
    let B := second P N h W
    let A := first P N h W
    let m₀ := modelMean full (fun x => Z r y x ^ 2)
    ((1-ε) * B^Fintype.card ι ≤ m₀ ∧ m₀ ≤ (1+ε) * B^Fintype.card ι) ∧
    ∀ m, (1-ε) * (B^(Fintype.card ι-1) * A^2) ≤
      modelMean (sifted r m) (fun x => Z r y x ^ 2) := by
  intro P y B A m₀
  have k := f.shape.kp
  obtain ⟨hd,cap,cap',_⟩ := range_cut k
  have bp : 0 < B := f.second_pos
  have ap : 0 < A := f.first_pos
  constructor
  · obtain ⟨l,u⟩ := ordinary_bounds f
    have s := ordinary_relative hw hd r inj f.decreases cap
    obtain ⟨a,b⟩ := rel_bound k rfl (by linarith only [sq_nonneg (Fintype.card ι:ℝ)] :
      (Fintype.card ι:ℝ)^2 ≤ 2*(Fintype.card ι:ℝ)^2) s
      ((mul_nonneg (by norm_num) (pow_pos bp _).le).trans l)
    change (1-2/1000000)*B^Fintype.card ι ≤ _ at l
    change _ ≤ B^Fintype.card ι at u
    unfold ε
    exact ⟨le_trans (by linarith only [l,pow_pos bp (Fintype.card ι)]) a,
      b.trans (by linarith only [u,pow_pos bp (Fintype.card ι)])⟩
  intro m
  have e : (Fintype.card (Remaining m):ℝ) = (Fintype.card ι:ℝ) - 1 := by
    rw [remaining_count,Nat.cast_sub k,Nat.cast_one]
  have cm : 2*((Fintype.card (Remaining m):ℝ)+1)*Fintype.card (Remaining m)
      ≤ 2*(Fintype.card ι:ℝ)^2 := by
    rw [e]; linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
  have cc := cm.trans (le_trans (by linarith only [sq_nonneg (Fintype.card ι:ℝ)]) cap')
  have l := single_bound f m
  change (1-4/1000000)*(B^(Fintype.card ι-1)*A^2) ≤ _ at l
  have p : 0 < B^(Fintype.card ι-1)*A^2 := by positivity
  have a := rel_bound k rfl cm (single_relative hw hd r inj f.decreases m cc)
    ((mul_nonneg (by norm_num) p.le).trans l)
  refine le_trans ?_ a.1
  unfold ε
  linarith only [l,p]

end
end Erdos287.Scheme17ThirteenRelativeBoxes

namespace Erdos287.Scheme17ThirteenDouble
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve Transfer LocalModel Ordinary PrimeConditioned
open Scheme11Projection Scheme11Grouped Scheme12AuxModel Scheme12Centered Scheme12AuxRows
open Scheme12Relative Scheme12Projection Scheme17ThirteenFrame Scheme17ThirteenFarPresieve
open Scheme13System Scheme17ThirteenBoxLaw Scheme17ThirteenNormalizers Scheme17ThirteenTruncation Scheme17ThirteenRelativeBoxes
open scoped Classical
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {k P T J : ℕ} {N h W R : ℝ}

theorem pair_limit (hw : J ≠ 0) (f : Frame (k+2) (preMod J (precut (k+2)+1)) N h W)
    {A : Sites (Fin k) → ℕ} (s : System A (preMod J (precut (k+2)+1)))
    (hr : 1 ≤ R) (hu : R ≤ N) :
    let P := preMod J (precut (k+2)+1)
    let T := bound N
    let y := tensor (ι:=Sites (Fin k)) (value N h W)
    mainForm (coefficients T P y) none (some none) P T R ≤
      (1+ε) * (second P N h W ^ k * first P N h W ^ 4 / sieveMass P R) := by
  intro P T y
  obtain ⟨r,law,inj⟩ := roots_exist s ⌊N⌋₊
  obtain ⟨hp,_,h0,cap⟩ := range_cut f.shape.kp
  have e : (Fintype.card (Fin k):ℝ)+2 = ((k+2:ℕ):ℝ) := by simp
  rw [← e] at h0 cap
  have b := relative_principal hw hp A r law inj (cut_le f.hn)
    (Nat.floor_mono hu) hr (f.decreases (ι:=Sites (Fin k))) h0
  refine b.trans (mul_le_mul ?_ ?_ ?_ (by unfold ε; norm_num))
  · exact add_le_add le_rfl (cap.trans (by unfold ε; norm_num))
  · exact div_le_div_of_nonneg_right
      (diagonal_limit _ f.val_nn P T N) (Scheme11SelbergAux.mass_pos P hr).le
  · exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
      (prod_nonneg fun _ _ => by positivity)) (Scheme11SelbergAux.mass_pos P hr).le

end
end Erdos287.Scheme17ThirteenDouble
