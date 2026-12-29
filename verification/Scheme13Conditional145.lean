import verification.Scheme13CriticalDual

/-! A dyadic certificate at a fixed dimension. The two variables in
Distribution measure different moduli. The constants here are rational. -/
namespace Erdos287.Scheme13Conditional145
open Filter Finset Real Scheme13Product Scheme13EndpointAssumption
open Scheme13FlexibleGeometry Scheme13RootControl
noncomputable section
set_option maxHeartbeats 1800000

variable {G d r J : ℕ} {b δ μ β θ α : ℝ}

def floorLog (r : ℕ) : ℝ := r * 0.6931471803-4

theorem log_lower (hg : 5 ≤ G) :
    floorLog r ≤ log (breadth (G*2^r) 20) := by
  have g : 5 ≤ (G:ℝ) := by exact_mod_cast hg
  have gp : (0:ℝ) < G := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<21/G)
  rw [show (21:ℝ)/G=((G:ℝ)/21)⁻¹ by field_simp,log_inv] at h
  have he : (21:ℝ)/G ≤ 21/5 := by gcongr
  unfold floorLog breadth
  push_cast
  rw [show (20:ℝ)+1=21 by norm_num,show (G:ℝ)*2^r/21=G/21*2^r by ring,
    log_mul (by positivity) (by positivity),log_pow]
  rw [inv_div] at h
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) r)]

theorem dyadic_finite (hd : 0 < d) (hg : 2*d ≤ G) (hG : 5 ≤ G)
    (geom : (G:ℝ) < (1+exp 1)*d)
    (hb : 0 < b) (hδ : 0 < δ) (hc : δ ≤ b/3) (hu : 2*δ < 1/2)
    (ht : b < θ) (ht' : θ ≤ 1) (hj : b ≤ (θ-b)*J) (ha : 2*δ ≤ α) (ha' : α ≤ 1)
    (hm : 0 < μ) (hβ : 0 < β) (gap : (d:ℝ)*G+d*β*μ < G*μ)
    (hl : 2 ≤ floorLog r) (first : μ < retained 20 * (δ * (floorLog r-11/10)))
    (pair : 2/b < β*(retained 20)^2)
    (h : Distribution (G*2^r) θ α) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have hk := Scheme13GroupFiniteness.size (r:=r) rfl hG
  have lo : floorLog r ≤ log (breadth (G*2^r) 20) := log_lower hG
  have ha₀ : 0 < retained 20 := retained_pos (by decide)
  have step := first.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_right lo _) hδ.le) ha₀.le)
  have pass := product_pass (by decide : 0 < 20) hk (hl.trans lo) hδ hb hm hβ step pair
  have hw : 1 < breadth (G*2^r) 20 :=
    (log_pos_iff (by unfold breadth; positivity)).mp (lt_of_lt_of_le (by norm_num) (hl.trans lo))
  exact Scheme13FlexibleGeometry.finite (by omega) geom (pow_pos (by decide) _)
    (supply_of_pass hd hg hb hδ hc hu ht ht' hj ha ha' hm hβ.le gap hk hw pass h)

theorem finite_145_of_dyadic_distribution
    (h : Distribution (145*2^400000000000) (673/1250) (1/500000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine dyadic_finite (d:=39) (b:=10767/20000) (δ:=1/1000001)
    (μ:=270000) (β:=929/250) (J:=10767) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ h
  all_goals norm_num [floorLog,retained]
  linarith [exp_one_gt_d9]

/-- Reduced dimensions with a longer initial greedy segment.
Each assumption is attached to the displayed dimension. -/
theorem compact_26
    (h : Distribution (26*2^11348000) (27/50) (1/1600)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine dyadic_finite (d:=7) (b:=27/50*1000000/1000001) (δ:=1/3200)
    (μ:=2458) (β:=37037075/10000000) (J:=1000000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ h
  all_goals norm_num [floorLog,retained]
  linarith [exp_one_gt_d9]

theorem compact_145
    (h : Distribution (145*2^64700000000) (673/1250) (1/500000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine dyadic_finite (d:=39) (b:=673/1250*1000000/1000001) (δ:=1/1000000)
    (μ:=44830) (β:=3714714/1000000) (J:=1000000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ h
  all_goals norm_num [floorLog,retained]
  linarith [exp_one_gt_d9]

end
end Erdos287.Scheme13Conditional145
