import Erdos287.Scheme13FixedTrials

/-! Variable truncation of the Scheme 10 product test. The tilt is arbitrary.
The choice W = K/(a+1) keeps the loss in the first moment bounded.
The two integral inequalities below adapt Scheme10Simplex.moment_lower
and Scheme11Product.product_pass. -/
namespace Erdos287.Scheme13Product
open Real MeasureTheory Filter Topology
open Scheme8 Scheme10Tensor Scheme10Simplex Scheme10.KernelBox Scheme10Kernel
open Scheme11Product (Strict)
open private cut_anti inner_anti from Erdos287.Scheme10Simplex
open private scale_box from Erdos287.Scheme11Product
noncomputable section

variable {W S h u : ℝ} {j K : ℕ}

def retained (a : ℕ) := 1 - (46/125:ℝ)^a
def breadth (K a : ℕ) := (K:ℝ)/(a+1)
def ceiling (K a : ℕ) := (K*drift (breadth K a)+(a+1:ℝ))*breadth K a
def val (K a : ℕ) (δ : ℝ) (j : ℕ) :=
  moment (breadth K a) g (ceiling K a) (δ/ceiling K a) K j
def Pass (K a : ℕ) (b δ μ β : ℝ) :=
  Strict K b μ β (val K a δ 0) (val K a δ 1) (val K a δ 2)

theorem retained_pos {a : ℕ} (ha : 0 < a) : 0 < retained a :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) ha.ne')

theorem retained_limit : Tendsto retained atTop (𝓝 1) := by
  unfold retained
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 46/125) (by norm_num))

theorem tail_bound (a : ℕ) : exp (-(a:ℝ)) ≤ (46/125:ℝ)^a := by
  have h : exp (-1) ≤ 46/125 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  rw [show -(a:ℝ)=(a:ℝ)*(-1) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h _

set_option maxHeartbeats 800000 in
theorem retained_lower {g : ℝ → ℝ} (a : ℕ) (p : Weight W g) (hw : 1 < W) (hh : 0 < h)
    (hu : 0 ≤ u) (hs : S = (K*u+(a+1:ℝ))*W) (hj : j ≤ 1)
    (mgf : (∫ y in Set.Icc 0 (W-1), exp (y/W)*(g y)^2) ≤
      mass W (fun y => (g y)^2) * exp u) :
    (retained a) * box (mass W g) (mass W (fun y => g y ^ 2)) h K j ≤
      moment W g S h K j := by
  have hp : 0 < W := by linarith
  have hf : ∀ x ≤ S-W, (mass W g ^ j)^2 ≤ inner W g S j x := by
    intro x hx
    apply pow_le_pow_left₀ (pow_nonneg (mass_nn p) _)
    have ht : x + j*(W-1) ≤ S := by
      have hj' : (j:ℝ) ≤ 1 := by exact_mod_cast hj
      nlinarith
    simpa only [one_mul] using fold_full p (cut_anti S) (a:=1)
      (T:=S) (fun t h => by simp [cut,h]) j x ht
  have ht := fold_tail (weight_sq p) hp (inner_anti p S j) (fun _ => sq_nonneg _)
    (sq_nonneg _) hf mgf (K-j) 0
  have hku : ((K-j:ℕ):ℝ)*u ≤ K*u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K j) hu
  have htr : (retained a) ≤ 1 - exp ((0-(S-W))/W+((K-j:ℕ):ℝ)*u) := by
    unfold retained
    apply sub_le_sub_left
    apply le_trans _ (tail_bound a)
    apply exp_le_exp.mpr
    rw [hs, show (0-((K*u+(a+1:ℝ))*W-W))/W= -(K*u+a) by field_simp; ring]
    linarith
  unfold moment box
  rw [mul_left_comm, mul_comm (retained a)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ht) (by positivity)
  exact mul_le_mul_of_nonneg_left htr
    (mul_nonneg (sq_nonneg _) (pow_nonneg (mass_nn (weight_sq p)) _))

theorem ceiling_bound {a K : ℕ} (hw : 1 < breadth K a) :
    breadth K a ≤ ceiling K a := by
  let W := breadth K a
  have wp : 0 < W := zero_lt_one.trans hw
  have hq : 0 < 1-1/W := sub_pos.mpr ((div_lt_one wp).mpr hw)
  have hu : 1 ≤ log W/(1-1/W) := by
    rw [le_div_iff₀ hq, one_mul, one_div]
    exact one_sub_inv_le_log_of_pos wp
  have hd : 0 < drift W := div_pos (by linarith) wp
  apply le_mul_of_one_le_left wp.le
  change 1 ≤ (K:ℝ)*drift W+(a+1:ℝ)
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hd.le,Nat.cast_nonneg (α:=ℝ) a]

set_option maxHeartbeats 1000000 in
private theorem scaled {a K : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hw : 1 < breadth K a) (hs : 0 < ceiling K a) :
    δ*(1-1/breadth K a) ≤ (K:ℝ)*(δ/ceiling K a)*(log (breadth K a)+11/10) := by
  let W := breadth K a
  let q := 1-1/W
  have wp : 0 < W := zero_lt_one.trans hw
  have qp : 0 < q := sub_pos.mpr ((div_lt_one wp).mpr hw)
  have hK : (K:ℝ) = (a+1:ℝ)*W := by
    unfold W breadth
    field_simp
  have h1 : q ≤ 1 := sub_le_self _ (by positivity)
  have h2 : q * ceiling K a = (K:ℝ) * (log W + 3/5*q) := by
    change q * (((K:ℝ)*((log W/q-1+3/5)/W)+(a+1:ℝ))*W) = _
    rw [hK]; field_simp; ring
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hs]
  change δ*q*ceiling K a ≤ (K:ℝ)*δ*(log W+11/10)
  rw [mul_assoc δ,h2,← mul_assoc,mul_comm δ (K:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

set_option maxHeartbeats 2000000 in
theorem product_pass {a K : ℕ} (ha : 0 < a) {δ b μ β : ℝ} (hk : 2 ≤ K)
    (hl : 2 ≤ log (breadth K a)) (hd : 0 < δ) (hb : 0 < b) (hm : 0 < μ)
    (hβ : 0 < β) (first : μ < (retained a) * (δ * (log (breadth K a)-11/10)))
    (pair : 2/b < β*(retained a)^2) : Pass K a b δ μ β := by
  let W := breadth K a
  let L := log W
  let q := 1-1/W
  have hL : 0 < L := by change 2 ≤ L at hl; linarith
  have hp : 0 < W := by
    have : 0 < K := by omega
    unfold W breadth
    positivity
  have hw : 1 < W := (log_pos_iff hp.le).mp hL
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hp).mpr hw)
  have h1 : q ≤ 1 := sub_le_self _ (by positivity)
  have hu : 0 ≤ drift W := by
    have hz : 1 ≤ L/q := (le_div_iff₀ hq).mpr (by change 2 ≤ L at hl; linarith)
    exact div_nonneg (by change 0 ≤ L/q-1+3/5; linarith) hp.le
  have hs : 0 < ceiling K a := mul_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) hu) (by positivity)) hp
  have hh : 0 < δ/ceiling K a := by positivity
  have p : Weight W g := ⟨g_cont,fun _ hy => g_nonneg hy.1⟩
  have hmass : mass W g = L := box_first hw
  have hm2 : mass W (fun y => g y ^ 2) = q := box_second hw
  have upper (j : ℕ) : val K a δ j ≤ box L q (δ/ceiling K a) K j := by
    change moment W g (ceiling K a) (δ/ceiling K a) K j ≤ _
    simpa only [hmass,hm2] using (moment_upper (j:=j) (S:=ceiling K a) (K:=K) p hh)
  have lower (j : ℕ) (hj : j ≤ 1) : (retained a) * box L q (δ/ceiling K a) K j ≤ val K a δ j := by
    have ht := retained_lower a (K:=K) (S:=ceiling K a) p hw hh hu rfl hj
      (by rw [hm2]; exact box_mgf hw)
    rwa [hmass,hm2] at ht
  let B := box L q (δ/ceiling K a) K
  let V := val K a δ
  have bp (j : ℕ) : 0 < B j := by unfold B box; positivity
  have hr : 0 < (retained a) := retained_pos ha
  have vp : 0 < V 0 := (mul_pos hr (bp 0)).trans_le (lower 0 (by decide))
  have jp : 0 < V 1 := (mul_pos hr (bp 1)).trans_le (lower 1 le_rfl)
  have cp : 0 ≤ V 2 := moment_nonneg p hh
  refine ⟨vp,jp,?_,?_⟩
  · have rate : δ*(L-11/10) ≤ δ*L^2/(L+11/10) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hd]
    have ramp := scale_box hd hk hh hL hq (scaled hd hw hs)
    calc
      _ ≤ μ * B 0 := mul_le_mul_of_nonneg_left (upper 0) hm.le
      _ < (retained a) * (δ * (L-11/10)) * B 0 := mul_lt_mul_of_pos_right first (bp 0)
      _ = (retained a) * (δ * (L-11/10) * B 0) := by ring
      _ ≤ (retained a) * (K * B 1) := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right rate (bp 0).le).trans ramp) hr.le
      _ = K * ((retained a) * B 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lower 1 le_rfl) (by positivity)
  · have eq : B 0 * B 2 = B 1 ^ 2 := box_identity hk
    calc
      _ ≤ (2/b) * (B 0 * B 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul (upper 0) (upper 2) cp (bp 0).le) (by positivity)
      _ = (2/b) * B 1 ^ 2 := by rw [eq]
      _ < β*(retained a)^2 * B 1 ^ 2 := mul_lt_mul_of_pos_right pair (pow_pos (bp 1) 2)
      _ = β*((retained a) * B 1)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_pos hr (bp 1)).le (lower 1 le_rfl) 2) hβ.le


end
end Erdos287.Scheme13Product
