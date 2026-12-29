import Erdos287.Scheme11SmoothKernel
import Erdos287.Scheme11Product

/-! Strict inequalities for actual C¹ approximants on the three layouts. -/
namespace Erdos287.Scheme11Applications

open Filter Topology Real Scheme10Kernel Scheme11Product Scheme11SmoothKernel
noncomputable section

def smoothValue (K : ℕ) (δ : ℝ) (j n : ℕ) :=
  approxMoment (width K) (cap K) (δ/cap K) K j n

/-- Every sufficiently late member of one explicit sequence is admissible
and satisfies the strict tests. Coordinates are normalized by h = δ/cap K. -/
def SmoothPass (K : ℕ) (b δ μ β : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    let F := approx (K := K) (width K) (cap K) n
    let V := smoothValue K δ
    ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ (∀ x, 0 ≤ F x) ∧
    (∀ x e, F (x ∘ (e : Equiv.Perm (Fin K))) = F x) ∧
    (∀ x, cap K ≤ ∑ i, x i → F x = 0) ∧
    Strict K b μ β (V 0 n) (V 1 n) (V 2 n)

theorem cap_positive {G r : ℕ} (hG : 5 ≤ G) (hr : 2 ≤ dyadicFloor r) :
    0 < cap (G*2^r) := by
  let K := G*2^r
  have hK : 0 < K := Nat.mul_pos (by omega) (by positivity)
  have wp : 0 < width K := by unfold width; positivity
  have hl : 2 ≤ log (width K) := hr.trans (log_floor hG)
  have hw : 1 < width K := (log_pos_iff wp.le).mp (by linarith)
  have hq : 0 < 1-1/width K := sub_pos.mpr ((div_lt_one wp).mpr hw)
  have hz : 1 ≤ log (width K)/(1-1/width K) := by
    rw [le_div_iff₀ hq, one_mul, one_div]
    exact one_sub_inv_le_log_of_pos wp
  have hd : 0 < drift (width K) := div_pos (by linarith) wp
  change 0 < ((K:ℝ)*drift (width K)+21)*width K
  positivity

theorem smooth_pass {K : ℕ} {b δ μ β : ℝ} (hS : 0 < cap K)
    (p : Pass K b δ μ β) : SmoothPass K b δ μ β := by
  have ht (j : ℕ) : Tendsto (smoothValue K δ j) atTop (𝓝 (value K δ j)) :=
    approxMoment_tendsto hS K j
  obtain ⟨hi,hj,hlo,hhi⟩ := p
  have h₁ := ((ht 0).const_mul μ).eventually_lt ((ht 1).const_mul (K:ℝ)) hlo
  have h₂ := (((ht 0).mul (ht 2)).const_mul (2/b)).eventually_lt
    (((ht 1).pow 2).const_mul β) hhi
  unfold SmoothPass
  filter_upwards [(ht 0).eventually_const_lt hi,(ht 1).eventually_const_lt hj,
    h₁,h₂] with n hi' hj' hl' hu'
  exact ⟨approx_c1 _ _ n,approx_compact _ _ n,fun x => (approx_bounds n x).1,
    approx_symm n,approx_vanish n,hi',hj',hl',hu'⟩

theorem far_smooth : SmoothPass (5*2^870) (9/20) (1/50) 12 (9/2) :=
  smooth_pass (cap_positive (by decide) (by norm_num [dyadicFloor])) far_product

theorem near401_smooth :
    SmoothPass (401*2^800000000) (999/2000) (1/5000) 100000 (4005/1000) :=
  smooth_pass (cap_positive (by decide) (by norm_num [dyadicFloor])) near401_product

theorem near701_smooth :
    SmoothPass (701*2^7300000000) (999/2000) (1/5000) 1000000 (40045/10000) :=
  smooth_pass (cap_positive (by decide) (by norm_num [dyadicFloor])) near701_product

end
end Erdos287.Scheme11Applications

