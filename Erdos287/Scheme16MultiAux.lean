import Erdos287.Scheme16MultiLift

/-! The same fixed deletion budget passes through every level of
prime adjunction and through dilation by a unit modulo p. -/
namespace Erdos287.Scheme16Multi
open Real Finset Filter Scheme14Digit Scheme15Completion Scheme15Band
noncomputable section
set_option maxHeartbeats 2200000

variable {k W p : ℕ} {R : Finset ℕ}

def FreeStep (k W : ℕ) (r : ℕ) :=
  r.Prime ∧ cut W < r ∧ (W:ℝ)/r ≤ cut W ∧ FreeFill k r ((W:ℝ)/r)

theorem free_extend (wp : 0<W) (initial : FreeGrid k W (Nat.lcmUpto (cut W)) (κ W))
    (steps : ∀ r ∈ R, FreeStep k W r) :
    FreeGrid k W (modulus W R) (κ W+2*(∑ r ∈ R, (1:ℝ)/r)) := by
  induction R using Finset.induction_on with
  | empty => simpa [modulus] using initial
  | @insert r R h ih =>
    have rest (q) (hq : q ∈ R) := steps q (mem_insert_of_mem hq)
    obtain ⟨prime,high,short,fill⟩ := steps r (mem_insert_self _ _)
    have pos : 0 < modulus W R := (prod_pos (fun q hq => (rest q hq).1.pos)).trans_le
      large_modulus
    have m : modulus W (insert r R) = r * modulus W R := by
      rw [modulus,modulus,prod_insert h,mul_assoc]
    rw [m,sum_insert h,show κ W + 2*(1/(r:ℝ) + ∑ q ∈ R, (1:ℝ)/q) =
      κ W + 2*(∑ q ∈ R, (1:ℝ)/q) + 2/r by ring]
    exact free_lift_prime (ih rest) pos (dvd_mul_left _ _) wp prime
      (avoid prime high h (fun q hq => (rest q hq).1)) short fill

theorem free_expansion (hp : p.Prime) (wp : W ≤ p) (b : Base W)
    (initial : FreeGrid k W (Nat.lcmUpto (cut W)) (κ W))
    (steps : ∀ r ∈ R, FreeStep k W r) (outside : p ∉ R) (high : cut W < p)
    (sz : p^2 ≤ modulus W R) (cost : 2*(∑ r ∈ R, (1:ℝ)/r) ≤ κ W) : FreeFill k p W :=
  free_fill_grid hp wp b sz (avoid hp high outside (fun q hq => (steps q hq).1))
    (by linarith only [cost]) (free_extend (by have := b.1; omega) initial steps)

theorem free_threshold_of_local {H : ℝ→ℝ} (t : Tendsto H atTop atTop)
    (local_fill : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ W : ℕ, H p ≤ (W:ℝ) →
      (W:ℝ) ≤ 3*H p → W≤p → FreeFill k p W) : Stable k H := by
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
  intro F small x
  obtain ⟨S,mem,sum,ds⟩ := ok hp W (v'.trans w) lim wp (pull d F) (pull_card small _) (d*x)
  refine ⟨S.image (d*·),?_,?_,pull_disjoint dp ds⟩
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
end Erdos287.Scheme16Multi
