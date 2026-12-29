import Erdos287.Scheme10KernelProof

/-! A support- and level-dependent product test. The sufficient inequalities
refer to the actual truncated iterated integrals. -/
namespace Erdos287.Scheme11Product
open Scheme8 Scheme10Tensor Scheme10Simplex Scheme10.KernelBox Scheme10Kernel Real
noncomputable section

def value (K : ℕ) (δ : ℝ) (j : ℕ) :=
  moment (width K) g (cap K) (δ/cap K) K j

def Strict (K : ℕ) (b μ β I J C : ℝ) : Prop :=
  0 < I ∧ 0 < J ∧ μ * I < K * J ∧ (2/b) * (I*C) < β * J^2

def Pass (K : ℕ) (b δ μ β : ℝ) : Prop :=
  Strict K b μ β (value K δ 0) (value K δ 1) (value K δ 2)

private theorem scale_box {K : ℕ} {h L q δ : ℝ} (_hd : 0 < δ) (hk : 2 ≤ K)
    (hh : 0 < h) (hl : 0 < L) (hq : 0 < q)
    (hc : δ*q ≤ K*h*(L+11/10)) :
    δ*L^2/(L+11/10)*box L q h K 0 ≤ (K:ℝ)*box L q h K 1 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h' : q^K = q * q^(K-1) := by
    conv_lhs => rw [show K=K-1+1 by omega, pow_succ,mul_comm]
  simp only [box, Nat.add_zero,Nat.sub_zero,pow_zero,one_pow,one_mul,pow_one,
    pow_succ h K,h']
  convert mul_le_mul_of_nonneg_right hc (show 0 ≤ L^2*h^K*q^(K-1) by positivity) using 1 <;> ring

set_option maxHeartbeats 1200000 in
private theorem scaled {K : ℕ} {δ : ℝ} (hd : 0 < δ) (hw : 1 < width K) (hs : 0 < cap K) :
    δ*(1-1/width K) ≤ (K:ℝ)*(δ/cap K)*(log (width K)+11/10) := by
  let W := width K
  let q := 1-1/W
  have wp : 0 < W := by unfold W; linarith
  have qp : 0 < q := sub_pos.mpr ((div_lt_one wp).mpr hw)
  have hK : (K:ℝ) = 14*W := by unfold W width; ring
  have h1 : q ≤ 1 := sub_le_self _ (by positivity)
  have h2 : q * cap K = (K:ℝ) * (log W + 11/10*q) := by
    change q * (((K:ℝ)*((log W/q-1+3/5)/W)+21)*W) = _
    rw [hK]; field_simp; ring
  rw [mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  change δ*q * cap K ≤ K*δ*(log W+11/10)
  rw [mul_assoc,h2]
  have hb : log W + 11/10*q ≤ log W+11/10 := by linarith
  rw [← mul_assoc,mul_comm δ]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

set_option maxHeartbeats 2000000 in
theorem product_pass {K : ℕ} {δ b μ β : ℝ} (hk : 2 ≤ K)
    (hl : 2 ≤ log (width K)) (hd : 0 < δ) (hb : 0 < b) (hm : 0 < μ)
    (hβ : 0 < β) (first : μ < retention * (δ * (log (width K)-11/10)))
    (pair : 2/b < β*retention^2) : Pass K b δ μ β := by
  let W := width K
  let L := log W
  let q := 1-1/W
  have hL : 0 < L := by change 2 ≤ L at hl; linarith
  have hp : 0 < W := by
    have : 0 < K := by omega
    unfold W width
    positivity
  have hw : 1 < W := (log_pos_iff hp.le).mp hL
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hp).mpr hw)
  have h1 : q ≤ 1 := sub_le_self _ (by positivity)
  have hu : 0 ≤ drift W := by
    have hz : 1 ≤ L/q := (le_div_iff₀ hq).mpr (by change 2 ≤ L at hl; linarith)
    exact div_nonneg (by change 0 ≤ L/q-1+3/5; linarith) hp.le
  have hs : 0 < cap K := mul_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) hu) (by norm_num)) hp
  have hh : 0 < δ/cap K := by positivity
  have p : Weight W g := ⟨g_cont,fun _ hy => g_nonneg hy.1⟩
  have hmass : mass W g = L := box_first hw
  have hm2 : mass W (fun y => g y ^ 2) = q := box_second hw
  have upper (j : ℕ) : value K δ j ≤ box L q (δ/cap K) K j := by
    change moment W g (cap K) (δ/cap K) K j ≤ _
    simpa only [hmass,hm2] using (moment_upper (j:=j) (S:=cap K) (K:=K) p hh)
  have lower (j : ℕ) (hj : j ≤ 1) : retention * box L q (δ/cap K) K j ≤ value K δ j := by
    have ht := moment_lower (K:=K) (S:=cap K) p hw hh hu rfl hj
      (by rw [hm2]; exact box_mgf hw)
    rwa [hmass,hm2] at ht
  let B := box L q (δ/cap K) K
  let V := value K δ
  have bp (j : ℕ) : 0 < B j := by unfold B box; positivity
  have hr : 0 < retention := by norm_num [retention]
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
      _ < retention * (δ * (L-11/10)) * B 0 := mul_lt_mul_of_pos_right first (bp 0)
      _ = retention * (δ * (L-11/10) * B 0) := by ring
      _ ≤ retention * (K * B 1) := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right rate (bp 0).le).trans ramp) hr.le
      _ = K * (retention * B 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lower 1 le_rfl) (by positivity)
  · have eq : B 0 * B 2 = B 1 ^ 2 := box_identity hk
    calc
      _ ≤ (2/b) * (B 0 * B 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul (upper 0) (upper 2) cp (bp 0).le) (by positivity)
      _ = (2/b) * B 1 ^ 2 := by rw [eq]
      _ < β*retention^2 * B 1 ^ 2 := mul_lt_mul_of_pos_right pair (pow_pos (bp 1) 2)
      _ = β*(retention * B 1)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_pos hr (bp 1)).le (lower 1 le_rfl) 2) hβ.le

def dyadicFloor (r : ℕ) : ℝ := (r:ℝ)*0.6931471803-9/5

theorem log_floor {G r : ℕ} (hg : 5 ≤ G) :
    dyadicFloor r ≤ log (width (G*2^r)) := by
  have g : 5 ≤ (G:ℝ) := by exact_mod_cast hg
  have gp : (0:ℝ) < G := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<14/G)
  rw [show (14:ℝ)/G=((G:ℝ)/14)⁻¹ by field_simp,log_inv] at h
  have he : (14:ℝ)/G ≤ 14/5 := by gcongr
  unfold dyadicFloor width
  push_cast
  rw [show (G:ℝ)*2^r/14=G/14*2^r by ring,log_mul (by positivity) (by positivity),log_pow]
  rw [inv_div] at h
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) r)]

theorem dyadic_pass {G r : ℕ} {δ b μ β : ℝ} (hg : 5 ≤ G)
    (hl : 2 ≤ dyadicFloor r) (hd : 0 < δ) (hb : 0 < b) (hm : 0 < μ)
    (hβ : 0 < β) (first : μ < retention * (δ * (dyadicFloor r-11/10)))
    (pair : 2/b < β*retention^2) : Pass (G*2^r) b δ μ β := by
  have hn : 1 ≤ (2:ℕ)^r := Nat.one_le_pow _ _ (by decide)
  have hK : 2 ≤ G*2^r := by nlinarith
  have hr : 0 < retention := by norm_num [retention]
  exact product_pass hK (hl.trans (log_floor hg)) hd hb hm hβ
    (first.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (log_floor hg) _) hd.le) hr.le)) pair

theorem far_product : Pass (5*2^870) (9/20) (1/50) 12 (9/2) := by
  apply dyadic_pass <;> norm_num [dyadicFloor,retention]

theorem near401_product :
    Pass (401*2^800000000) (999/2000) (1/5000) 100000 (4005/1000) := by
  apply dyadic_pass <;> norm_num [dyadicFloor,retention]

theorem near701_product :
    Pass (701*2^7300000000) (999/2000) (1/5000) 1000000 (40045/10000) := by
  apply dyadic_pass <;> norm_num [dyadicFloor,retention]

end
end Erdos287.Scheme11Product
