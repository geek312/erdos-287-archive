import Erdos287.Scheme13Spacing

/-! Matching the integer sample to the larger maximum. -/
namespace Erdos287.Scheme13Sampling
open Finset Filter Real Topology Scheme5 Scheme6 Scheme9Isolation
open Scheme13Window Scheme13Spacing
noncomputable section
variable {B U Y N n : ℕ}

def short (B : ℕ) (hb : 2 ≤ B) : Span := ⟨0,B,by omega⟩
def startAt (U B Y : ℕ) : ℕ := B * Y / U

theorem start_grows (hu : 0 < U) (hb : 2 ≤ B) : Tendsto (startAt U B) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [eventually_ge_atTop (m*U)] with Y hy
  exact (Nat.le_div_iff_mul_le hu).mpr (hy.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem sampling (hu : 0 < U) (hb : 2 ≤ B) (hy : U ≤ Y)
    (hn : n ∈ win (short B hb) (startAt U B Y)) :
    Y ≤ U*n ∧ B*Y < U*n+U ∧ U*n ≤ (B+1)*Y := by
  obtain ⟨nl,nu⟩ := mem_Icc.mp hn
  change B*Y/U ≤ n at nl
  change n ≤ (B+1)*(B*Y/U)/B at nu
  have h₁ : B*Y < U*n+U := by
    have h := Nat.lt_mul_div_succ (B*Y) hu
    rw [Nat.mul_succ] at h
    exact h.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ nl) _)
  have h₂ := Nat.mul_le_mul_right Y hb
  refine ⟨by omega,h₁,?_⟩
  have bp : 0 < B := by omega
  have h := Nat.mul_le_mul_left U ((Nat.le_div_iff_mul_le bp).mp nu)
  have k := Nat.mul_le_mul_left (B+1) (Nat.mul_div_le (B*Y) U)
  apply Nat.le_of_mul_le_mul_left _ bp
  calc
    _ = U*(n*B) := by ring
    _ ≤ _ := h
    _ = (B+1)*(U*(B*Y/U)) := by ring
    _ ≤ _ := k
    _ = _ := by ring

theorem margins {a b x : ℝ} (U D : ℕ)
    (hl : a*(x+1) < B) (hu : (B:ℝ)+1 < b*(x-1)) :
    ∀ᶠ Y : ℕ in atTop,
      a*(x+1)*Y + U < (B:ℝ)*Y ∧ ((B:ℝ)+1)*Y + D < b*(x-1)*Y := by
  have h := castTop.const_mul_atTop (sub_pos.mpr hl)
  have k := castTop.const_mul_atTop (sub_pos.mpr hu)
  filter_upwards [h.eventually (eventually_gt_atTop (U:ℝ)), k.eventually (eventually_gt_atTop (D:ℝ))]
    with y hy hz
  constructor <;> linarith only [hy,hz]

theorem locate {a b x : ℝ} {V z D q Δ : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (hp : 0 < Δ) (hv : V ≤ D)
    (sl : (x-1)*Δ ≤ (q:ℝ)) (su : (q:ℝ) ≤ (x+1)*Δ)
    (ml : a*(x+1)*Y + U < (B:ℝ)*Y)
    (mu : ((B:ℝ)+1)*Y + D < b*(x-1)*Y)
    (nl : B*Y < U*n+U) (nu : U*n ≤ (B+1)*Y)
    (eq : q*z = U*n*Δ + V) : a*Y < z ∧ (z:ℝ) < b*Y := by
  have dl : a*(x+1)*Y < (U:ℝ)*n := by
    have : (B:ℝ)*Y < (U:ℝ)*n+U := by exact_mod_cast nl
    linarith
  have du : (U:ℝ)*n + V < b*(x-1)*Y := by
    have : (U:ℝ)*n ≤ ((B:ℝ)+1)*Y := by exact_mod_cast nu
    linarith [show (V:ℝ) ≤ D by exact_mod_cast hv]
  have e : (q:ℝ)*z = (U:ℝ)*n*Δ+V := by exact_mod_cast eq
  have qp : 0 < (q:ℝ) := by positivity
  have dp : 0 < (Δ:ℝ) := by positivity
  have up : 1 ≤ (Δ:ℝ) := by exact_mod_cast hp
  constructor
  · apply lt_of_mul_lt_mul_left _ qp.le
    calc
      _ ≤ ((x+1)*Δ)*(a*Y) := mul_le_mul_of_nonneg_right su (by positivity)
      _ = a*(x+1)*Y*Δ := by ring
      _ < _ := mul_lt_mul_of_pos_right dl dp
      _ ≤ _ := by rw [e]; exact le_add_of_nonneg_right (by positivity)
  · apply lt_of_mul_lt_mul_left _ qp.le
    calc
      _ = _ := e
      _ ≤ ((U:ℝ)*n+V)*Δ := by
        rw [add_mul]
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) up)
      _ < _ := mul_lt_mul_of_pos_right du dp
      _ = (x-1)*Δ*(b*Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right sl (by positivity)

end
end Erdos287.Scheme13Sampling
