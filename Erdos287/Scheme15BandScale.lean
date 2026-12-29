import Erdos287.Scheme15BandGrid
/-! Dilation by an integer unit extends coverage from a bounded
multiplicative interval at a threshold to all larger real lengths. -/
namespace Erdos287.Scheme15Band
open Filter Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem threshold_of_local {H : ℝ→ℝ} (t : Tendsto H atTop atTop)
    (local_fill : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ W : ℕ, H p ≤ (W:ℝ) →
      (W:ℝ) ≤ 3*H p → W≤p → Fill p W) : Threshold H := by
  filter_upwards [local_fill,(t.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with p ok one hp V lo hi
  change 1 ≤ H p at one
  have a := zero_lt_one.trans_le one
  have v := a.trans_le lo
  let d := ⌊V/H p⌋₊
  have dp : 1 ≤ d := Nat.le_floor (by rw [Nat.cast_one];exact (one_le_div a).mpr lo)
  have dp' : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have q := zero_lt_one.trans_le dp'
  have dl : (d:ℝ) ≤ V/H p := Nat.floor_le (by positivity)
  have ds : (d:ℝ) < p := (dl.trans (div_le_self v.le one)).trans_lt hi
  have v' : H p ≤ V/d := (le_div_iff₀ q).mpr (by
    rw [mul_comm];exact (le_div_iff₀ a).mp dl)
  have u : V < (d+1:ℝ)*H p := (div_lt_iff₀ a).mp (Nat.lt_floor_add_one _)
  have up : V/d ≤ 2*H p := (div_le_iff₀ q).mpr (by nlinarith)
  let W := ⌈V/d⌉₊
  have w : V/d ≤ W := Nat.le_ceil _
  have lim : (W:ℝ) ≤ 3*H p := by
    have h : (W:ℝ) < V/d+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have wp : W ≤ p := Nat.ceil_le.mpr ((div_le_self v.le dp').trans hi.le)
  let _ : Fact p.Prime := ⟨hp⟩
  have nz : (d:ZMod p) ≠ 0 := by
    intro f
    have dv := (ZMod.natCast_eq_zero_iff d p).mp f
    exact (not_le_of_gt (Nat.cast_lt.mp ds)) (Nat.le_of_dvd dp dv)
  intro x
  obtain ⟨S,mem,sum⟩ := ok hp W (v'.trans w) lim wp (d*x)
  refine ⟨S.image (d*·),?_,?_⟩
  · intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    obtain ⟨h,l⟩ := mem n hn
    have k : (n:ℝ) < V/d := by
      by_contra! g
      exact (not_le_of_gt l) (Nat.cast_le.mpr (Nat.ceil_le.mpr g))
    have low := (div_lt_iff₀ q).mp (w.trans_lt h)
    have high := (lt_div_iff₀ q).mp k
    push_cast
    constructor <;> nlinarith
  · rw [sum_image (fun i _ j _ e => Nat.eq_of_mul_eq_mul_left dp e)]
    simp only [Nat.cast_mul,mul_inv,← mul_sum,sum,inv_mul_cancel_left₀ nz]
end
end Erdos287.Scheme15Band
