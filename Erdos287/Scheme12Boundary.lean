import Erdos287.Scheme12Transfer

/-! Why a positive level is essential. Lean's total division sends 2/0
to zero, vacating the smooth pair inequality even when the asserted
finite moments violate Cauchy–Schwarz. -/
namespace Erdos287.Scheme12Boundary

open Finset Filter Scheme5 Scheme11Applications Scheme12Transfer
noncomputable section

private theorem group_square {G : ℕ} (S : Fin G → ℕ) :
    (∑ g, S g) ^ 2 ≤ G * ((∑ g, S g) + ∑ g, S g * (S g - 1)) := by
  have heq (g : Fin G) : S g ^ 2 = S g + S g * (S g - 1) := by
    cases S g with
    | zero => decide
    | succ t => simp only [Nat.succ_sub_one]; ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℕ)) S
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_univ,
    Fintype.card_fin,heq,sum_add_distrib] using cs

theorem moment_necessary {G : ℕ} (hg : 0 < G) {μ β : ℝ} (hm : 0 < μ)
    {T : Finset ℕ} {w : ℕ → ℝ} {S : ℕ → Fin G → ℕ}
    (hw : ∀ n ∈ T, 0 ≤ w n) (hc : ControlledMoments μ β T w S) :
    1 ≤ (G:ℝ)/μ + β := by
  by_contra! h
  have q := (div_lt_iff₀ hm).mp (show (G:ℝ)/μ < 1-β by linarith)
  have gap : (G:ℝ)*G + G*β*μ < G*μ := by
    linarith only [mul_lt_mul_of_pos_left q (Nat.cast_pos.mpr hg : 0 < (G:ℝ))]
  have sur := moment_surplus_of_controlled (d:=G) hg hm gap hc
  let a (n : ℕ) := (↑(∑ g, S n g) : ℝ)
  let b (n : ℕ) := (↑((∑ g, S n g) + ∑ g, S n g * (S n g - 1)) : ℝ)
  have bound (n : ℕ) : a n ^ 2 ≤ (G : ℝ) * b n := by
    unfold a b
    exact_mod_cast group_square (S n)
  apply not_lt_of_ge _ sur
  rw [Finset.mul_sum T w (G : ℝ)]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul T
  · exact fun n hn => mul_nonneg (Nat.cast_nonneg _) (hw n hn)
  · exact fun n hn => mul_nonneg (hw n hn) (Nat.cast_nonneg _)
  · intro n _
    change (w n * a n) ^ 2 ≤ (G * w n) * (w n * b n)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (bound n) (sq_nonneg (w n))).trans_eq (by ring)

theorem no_five_moments {T : Finset ℕ} {w : ℕ → ℝ} {S : ℕ → Fin 5 → ℕ}
    (hw : ∀ n ∈ T, 0 ≤ w n) : ¬ ControlledMoments 12 (1/10) T w S := by
  intro hc
  have h := moment_necessary (by decide) (by norm_num) hw hc
  norm_num at h

theorem zero_smooth {m : ℕ} (hm : m = 2^870) :
    SmoothPass (5*m) 0 (1/50) 12 (1/10) := by
  have ok : SmoothPass (5*m) (9/20) (1/50) 12 (9/2) := by
    rw [hm]
    exact far_smooth
  unfold SmoothPass at ok ⊢
  filter_upwards [ok] with n hn
  obtain ⟨a,b,c,d,e,hi,hj,hf,_⟩ := hn
  refine ⟨a,b,c,d,e,hi,hj,hf,?_⟩
  rw [div_zero,zero_mul]
  exact mul_pos (by norm_num) (pow_pos hj _)

theorem zero_counterexample {m : ℕ} (hm : m = 2^870)
    (A : Fin 5 × Fin m → ℕ) (T : ℕ → Finset ℕ) :
    SmoothPass (5*m) 0 (1/50) 12 (1/10) ∧ ¬ Trials A T 0 (1/50) := by
  refine ⟨zero_smooth hm,?_⟩
  intro s
  obtain ⟨_,_,hw,hc⟩ := (smooth_trials (by norm_num) (by norm_num) (zero_smooth hm) s).exists
  exact no_five_moments hw hc

end
end Erdos287.Scheme12Boundary
