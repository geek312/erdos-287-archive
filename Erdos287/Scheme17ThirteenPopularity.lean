import Erdos287.Scheme17ThirteenBudget
import Erdos287.Scheme15TrialPopularity

/-! Uniform margin calculation and fixed-site extraction. -/
namespace Erdos287.Scheme17ThirteenSupply
open Scheme15Trial
open Finset Scheme5 Scheme11GroupLimits Scheme14Retention Scheme12FarCDF
open private cardinality largest event extract from Erdos287.Scheme14Retention
noncomputable section
set_option maxHeartbeats 1000000

variable {G m d N : ℕ} {T : Finset ℕ} {w : ℕ → ℝ} {S : ℕ → Fin G → ℕ}
variable {μ β : ℝ}

theorem popular_thirteen {A : Fin G × Fin m → ℕ}
    (hd : 0 < d) (hg : 2*d ≤ G) (hk : 0 < G*m) (hu : ((G*m:ℕ):ℝ) ≤ dy 12000)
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
end Erdos287.Scheme17ThirteenSupply
