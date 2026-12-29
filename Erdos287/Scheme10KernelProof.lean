import Erdos287.Scheme10Simplex
import Erdos287.Scheme10KernelBox

/-! The three integrals are actual iterated integrals for the sharply
restricted product. Only the application to sieve sums needs asymptotics. -/
namespace Erdos287.Scheme10Kernel
open Scheme7 Scheme8 Scheme10Tensor Scheme10Simplex Scheme10.KernelBox Real
noncomputable section

def width (K : ℕ) : ℝ := (K:ℝ)/14
def drift (W : ℝ) : ℝ := (log W/(1-1/W)-1+3/5)/W
def cap (K : ℕ) : ℝ := (K*drift (width K)+21)*width K
def step (K : ℕ) : ℝ := 1/(1000000*cap K)
def test (m j : ℕ) := moment (width (11*m)) g (cap (11*m)) (step (11*m)) (11*m) j

private theorem scale_box {K : ℕ} {h L q : ℝ} (hk : 2 ≤ K)
    (hh : 0 < h) (hl : 0 < L) (hq : 0 < q)
    (hc : q ≤ K*h*(1000000*(L+11/10))) :
    L^2/(1000000*(L+11/10))*box L q h K 0 ≤ (K:ℝ)*box L q h K 1 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h' : q^K = q * q^(K-1) := by
    conv_lhs => rw [show K=K-1+1 by omega, pow_succ,mul_comm]
  simp only [box, Nat.add_zero,Nat.sub_zero,pow_zero,one_pow,one_mul,pow_one,
    pow_succ h K,h']
  convert mul_le_mul_of_nonneg_right hc (show 0 ≤ L^2*h^K*q^(K-1) by positivity) using 1 <;> ring

set_option maxHeartbeats 1200000 in
private theorem scaled {K : ℕ} (hw : 1 < width K) (hs : 0 < cap K) :
    1-1/width K ≤ (K:ℝ)*step K*(1000000*(log (width K)+11/10)) := by
  let W := width K
  let q := 1-1/W
  have wp : 0 < W := by unfold W; linarith
  have qp : 0 < q := sub_pos.mpr ((div_lt_one wp).mpr hw)
  have hK : (K:ℝ) = 14*W := by unfold W width; ring
  have h1 : q ≤ 1 := sub_le_self _ (by positivity)
  have h2 : q * cap K = (K:ℝ) * (log W + 11/10*q) := by
    change q * (((K:ℝ)*((log W/q-1+3/5)/W)+21)*W) = _
    rw [hK]; field_simp; ring
  unfold step
  rw [mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  change q * (1000000*cap K) ≤ (K:ℝ)*1*(1000000*(log W+11/10))
  nlinarith only [h2,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) K)]

set_option maxHeartbeats 1800000 in
theorem kernel_of_width {m : ℕ} (hk : 2 ≤ 11*m)
    (hl : 76200000000 ≤ log (width (11*m))) :
    Nonempty (KernelBounds m (test m 0) (test m 1) (test m 2)) := by
  let K := 11*m
  let W := width K
  let L := log W
  let q := 1-1/W
  have hk' : 2 ≤ K := hk
  have hL : 0 < L := by change 76200000000 ≤ L at hl; linarith
  have hp : 0 < W := by
    have : 0 < K := by omega
    unfold W width
    positivity
  have hw : 1 < W := (log_pos_iff hp.le).mp hL
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hp).mpr hw)
  have h1 : q ≤ 1 := sub_le_self _ (by positivity)
  have hu : 0 ≤ drift W := by
    have hz : 1 ≤ L/q := (le_div_iff₀ hq).mpr (by change 76200000000 ≤ L at hl; linarith)
    exact div_nonneg (by change 0 ≤ L/q-1+3/5; linarith) hp.le
  have hs : 0 < cap K := mul_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) hu) (by norm_num)) hp
  have hh : 0 < step K := by unfold step; positivity
  have p : Weight W g := ⟨g_cont,fun _ hy => g_nonneg hy.1⟩
  have hm : mass W g = L := box_first hw
  have hm2 : mass W (fun y => g y ^ 2) = q := box_second hw
  have upper (j : ℕ) : test m j ≤ box L q (step K) K j := by
    change moment W g (cap K) (step K) K j ≤ _
    simpa only [hm,hm2] using (moment_upper (j:=j) (S:=cap K) (K:=K) p hh)
  have lower (j : ℕ) (hj : j ≤ 1) : retention * box L q (step K) K j ≤ test m j := by
    have ht := moment_lower (K:=K) (S:=cap K) p hw hh hu rfl hj
      (by rw [hm2]; exact box_mgf hw)
    rwa [hm,hm2] at ht
  refine ⟨⟨L,box L q (step K) K 0,box L q (step K) K 1,box L q (step K) K 2,
    hl,lt_of_lt_of_le ?_ (lower 0 (by decide)),?_,moment_nonneg p hh,box_identity hk',
    ?_,upper 0,lower 1 le_rfl,upper 2⟩⟩
  · have hr : 0 < retention := by norm_num [retention]
    unfold box; positivity
  · unfold box; positivity
  · have ht := scale_box hk' hh hL hq (scaled hw hs)
    rw [show (11:ℝ)*(m:ℝ)=(K:ℝ) by unfold K; push_cast; rfl]
    exact ht

theorem dyadic_width {r : ℕ} (hr : 110000000000 ≤ r) :
    76200000000 ≤ log (width (11*2^r)) := by
  have hr' : (110000000000:ℝ) ≤ r := by exact_mod_cast hr
  unfold width
  push_cast
  rw [show 11*(2:ℝ)^r/14=11/14*2^r by ring,log_mul (by norm_num) (by positivity),log_pow]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<14/11)
  rw [show (14:ℝ)/11=(11/14:ℝ)⁻¹ by norm_num,log_inv] at h
  nlinarith [Real.log_two_gt_d9]

theorem dyadic_kernel {r : ℕ} (hr : 110000000000 ≤ r) :
    Nonempty (KernelBounds (2^r) (test (2^r) 0) (test (2^r) 1) (test (2^r) 2)) :=
  kernel_of_width (by have : 0 < 2^r := by positivity
                      omega) (dyadic_width hr)

theorem finite_of_product_asymptotics {r : ℕ} (hr : 110000000000 ≤ r)
    {F : ElevenArray (2^r)} {w : ℕ → ℕ → ℝ} {H : ℕ → ℝ}
    (h : SieveAsymptotics F w H (test (2^r) 0) (test (2^r) 1) (test (2^r) 2)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨k⟩ := dyadic_kernel hr
  exact finite_of_sieve_asymptotics k h

end
end Erdos287.Scheme10Kernel
