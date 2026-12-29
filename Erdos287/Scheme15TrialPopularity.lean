import Erdos287.Scheme15TrialBudget
import Erdos287.Scheme14Retention

/-! Uniform margin calculation and fixed-site extraction. -/
namespace Erdos287.Scheme15Trial
open Finset Scheme5 Scheme11GroupLimits Scheme14Retention Scheme12FarCDF
open private cardinality largest event extract from Erdos287.Scheme14Retention
noncomputable section
set_option maxHeartbeats 1000000

variable {G m d N : ℕ} {T : Finset ℕ} {w : ℕ → ℝ} {S : ℕ → Fin G → ℕ}
variable {μ β : ℝ}

def Margin (G d : ℕ) (μ β : ℝ) : Prop :=
  1/1000000 ≤ ((G:ℝ) - ((d:ℝ)*G+d*β*μ)/μ) / (G:ℝ)^2

theorem retain (hd : 0 < d) (hg : 0 < G) (hμ : 0 < μ) (margin : Margin G d μ β)
    (hw : ∀ n ∈ T, 0 ≤ w n) (hc : ControlledMoments μ β T w S) :
    1/1000000 * (∑ n ∈ T, w n) ≤ ∑ n ∈ useful d T S, w n := by
  let η := (G:ℝ) - ((d:ℝ)*G+d*β*μ)/μ
  have hG : 0 < (G:ℝ) := by exact_mod_cast hg
  have hη : 0 < η := by
    have v : 0 < η / (G:ℝ)^2 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/1000000) margin
    simpa using (lt_div_iff₀ (sq_pos_of_pos hG)).mp v
  refine (mul_le_mul_of_nonneg_right (show 1/1000000 ≤ η / (G:ℝ)^2 from margin) hc.1.le).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hG), mul_comm _ ((G:ℝ)^2)]
  let W := ∑ n ∈ T, w n
  let P := first T w S
  let B := ∑ n ∈ T, w n * ((∑ g, S n g * (S n g - 1) : ℕ) : ℝ)
  change 0 < W ∧ μ * W ≤ P ∧ (G : ℝ) * W * B ≤ β * P ^ 2 at hc
  obtain ⟨hW, hj, hl⟩ := hc
  have hp : 0 < P := (mul_pos hμ hW).trans_le hj
  apply positive_mass_retention hd hg hη hw hp
  have hq : second T w S = P + B := by
    simp only [P, first, B, second, Nat.cast_add, mul_add, sum_add_distrib]
  rw [hq, show (G:ℝ)-η = ((d:ℝ)*G+d*β*μ)/μ by unfold η; ring,
    div_mul_eq_mul_div, le_div_iff₀ hμ]
  have diag := mul_le_mul_of_nonneg_right hj (show 0 ≤ (d : ℝ) * G * P by positivity)
  have off := mul_le_mul_of_nonneg_right hl (show 0 ≤ (d : ℝ) * μ by positivity)
  change (d:ℝ) * G * W * (P + B) * μ ≤ _ * P ^ 2
  linarith only [diag, off]

theorem popular {A : Fin G × Fin m → ℕ}
    (hd : 0 < d) (hg : 2*d ≤ G) (hk : 0 < G*m) (hu : ((G*m:ℕ):ℝ) ≤ dy 5000)
    (hn : 0 < (N:ℝ)) (hμ : 0 < μ) (margin : Margin G d μ β)
    (hw : ∀ n ∈ sampleWindow N, 0 ≤ w n)
    (hc : ControlledMoments μ β (sampleWindow N) w (count A))
    (high : (N:ℝ) * (∑ n ∈ sampleWindow N, w n ^ 2) ≤
      ratioCost (G*m) * (∑ n ∈ sampleWindow N, w n)^2 * Scheme14.loss N^(17*(G*m))) :
    Good d A N := by
  let T := sampleWindow N
  have low := retain hd (by omega) hμ margin hw hc
  have subset : useful d T (count A) ⊆ T := filter_subset _ _
  have ha : (0:ℝ) < 1/1000000 := by norm_num
  have bound := cardinality subset hc.1 ha hn low high
  have hs : (useful d T (count A)).Nonempty := by
    obtain h | h := (useful d T (count A)).eq_empty_or_nonempty
    · change _ ≤ ∑ n ∈ useful d T (count A), w n at low
      rw [h,sum_empty] at low
      exact ((mul_pos ha hc.1).not_ge low).elim
    exact h
  obtain ⟨⟨⟨g,i⟩,k,j⟩,U,hU,sub,pair,b⟩ :=
    largest _ hs (event A d) (extract hd hg)
  obtain ⟨x,hx⟩ := hU
  refine ⟨g,k,(pair x hx).1,(pair x hx).2.1,i,j,U,sub.trans subset,?_,
    fun n h => (pair n h).2.2⟩
  simp only [Fintype.card_prod,Fintype.card_fin] at b
  have ub : ((useful d T (count A)).card:ℝ) ≤ ((G*m:ℕ):ℝ)^2*U.card := by
    rw [sq]; exact_mod_cast b
  have hC := ratioCost_pos (G*m)
  have hL := Scheme14.loss_pos N
  have hp : 0 < ((G*m:ℕ):ℝ) := Nat.cast_pos.mpr hk
  unfold Scheme14.Size
  apply le_of_mul_le_mul_left _ (mul_pos hC (sq_pos_of_pos hp))
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ub hC.le)
    (pow_nonneg hL.le (17*(G*m)))
  have price := mul_le_mul_of_nonneg_right (c_budget hk hu) hn.le
  exact le_trans (show ratioCost (G*m) * ((G*m:ℕ):ℝ)^2 * (c * N) ≤ (1/1000000:ℝ)^2*N by
    convert price using 1; ring) ((bound.trans t).trans_eq (by ring))

end
end Erdos287.Scheme15Trial
