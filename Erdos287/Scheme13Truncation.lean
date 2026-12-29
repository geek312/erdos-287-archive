import Erdos287.Scheme13Collisions

/-! Weighted product estimates with at most one first-power coordinate. -/
namespace Erdos287.Scheme13Truncation
open Finset Real Erdos287GapTheory.AffineSieve Transfer
open Scheme12FarCDF Scheme12Relative Scheme13FarPresieve Scheme13Dimensions
open Scheme13BoxLaw Scheme13Tilt Scheme13Normalizers Scheme13Collisions
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K P : ℕ} {N h W : ℝ}

def bound (N : ℝ) := ⌊N^((1:ℝ)/50)⌋₊
def rate (W : ℝ) := drift W + 8*(1/dy 5000)

theorem rate_bound (c : Shape K h W) :
    (K:ℝ)*rate W + 1 - (1/50)/(h*W) ≤ -19 := by
  have p := c.hpos
  have w := zero_lt_one.trans c.wpos
  have a : (1/50)/(h*W) = 30160*14/50 := by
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
    exp ((1/50)/(h*W)) ≤ ∏ i, tilted N h W (r i) := by
  have x := log_pos hn
  have n := zero_lt_one.trans hn
  have p := c.hpos
  have w := zero_lt_one.trans c.wpos
  have a (i : ι) : 0 < r i := (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hr i)).1).1
  have l : N^((1:ℝ)/50) < ((∏ i, r i : ℕ):ℝ) :=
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
  let s := (1/50)/(h*W)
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
    Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num : (1:ℝ)/50 ≤ 1))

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
end Erdos287.Scheme13Truncation
