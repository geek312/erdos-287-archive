import verification.weighted.Scheme13SignedPrice
import verification.weighted.Scheme13PanelWeights
import verification.Scheme13DimensionFloor

/-! A sharp scalar tangent combines arbitrary row budgets. No equality
of row sizes and no equality of the scores is assumed. -/
namespace Erdos287.Scheme13BudgetBound
open Real Finset Scheme13SignedPrice Scheme13WindowDual
open scoped Classical
noncomputable section
set_option maxHeartbeats 1650000
variable {a b G H h D δ θ I : ℝ} {ι : Type}

theorem tangent (ap : 0 < a) (bp : 0 < b) (hp : 0 ≤ h) (G H : ℝ) :
    (a*G+2*H)^2*value a b h ≤ b*(a*G^2*h+2*H^2) := by
  unfold value
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (mul_pos ap bp).le (sq_nonneg (G*h-H))]

theorem combine {S : Finset ι} {t : ι → ℝ} {d : ℕ}
    (ne : S.Nonempty) (ap : 0 < a) (bp : 0 < b) (ht : ∀ i, 0 ≤ t i)
    (budget : ∑ i ∈ S, t i ≤ H) (passed : (d:ℝ) < ∑ i ∈ S, value a b (t i)) :
    (d:ℝ)*S.card*a < (b*S.card-2*d)*H := by
  let G := (S.card:ℝ)
  have gp : 0 < G := by unfold G; exact_mod_cast card_pos.mpr ne
  have hp := (sum_nonneg (s:=S) (fun i _ => ht i)).trans budget
  have mp : 0 < a*G+2*H := by positivity
  have u := sum_le_sum (s:=S) (fun i _ => tangent ap bp (ht i) G H)
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at u
  have v := (mul_lt_mul_of_pos_left passed (sq_pos_of_pos mp)).trans_le u
  have z : (a*G+2*H)*d < b*G*H := by
    apply lt_of_mul_lt_mul_left _ mp.le
    unfold G at *
    linarith only [v,mul_le_mul_of_nonneg_left budget (show 0 ≤ b*a*(S.card:ℝ)^2 by positivity)]
  unfold G at z
  linarith only [z]

theorem global {G d K : ℕ} (gp : 0 < G) (dp : 0 < d)
    (h : (G:ℝ) ≤ (1+exp 1)*d) (hd : 4 ≤ D) (hp : 0 < δ)
    (hδ : D*δ ≤ 1) (hi : 0 < I) (hh : 0 ≤ H)
    (hb : 2*δ < b) (ht : b ≤ θ) (l : H ≤ δ*(log K+1)*I)
    (ineq : (d:ℝ)*G*((b-2*δ)*I) < (b*G-2*d)*H) :
    10000*G ≤ 37183*d ∧ 2*(d:ℝ) < θ*G ∧
    (d:ℝ)*G*(θ*D-2) < (θ*G-2*d)*(log K+1) := by
  have g₀ : 0 < (G:ℝ) := by positivity
  have d₀ : 0 < (d:ℝ) := by positivity
  have v : 1+exp 1 ≤ 37183/10000 := by linarith [exp_one_lt_d9]
  have u := h.trans (mul_le_mul_of_nonneg_right v d₀.le)
  have hs : δ*G ≤ d := by
    have s : 4*δ ≤ 1 := (mul_le_mul_of_nonneg_right hd hp.le).trans hδ
    linarith only [mul_le_mul_of_nonneg_right s g₀.le,u,d₀]
  have p : 0 < b*G-2*d := pos_of_mul_pos_left
    (lt_trans (mul_pos (mul_pos d₀ g₀) (mul_pos (sub_pos.mpr hb) hi)) ineq) hh
  obtain ⟨q,r⟩ := Scheme13GroupGram.relax hi d₀ g₀ hs ht p (by
    rw [mul_assoc _ (b-2*δ)]; exact ineq)
  refine ⟨by exact_mod_cast (show 10000*(G:ℝ) ≤ 37183*d by linarith only [u]),
    sub_pos.mp q,?_⟩
  have w := r.trans_le (mul_le_mul_of_nonneg_left l q.le)
  have t : 0 < θ := by linarith
  have c := mul_le_mul_of_nonneg_right hδ (show 0 ≤ (d:ℝ)*G*θ*I by positivity)
  apply lt_of_mul_lt_mul_right _ (mul_pos hp hi).le
  linarith only [c,w]

end
end Erdos287.Scheme13BudgetBound
