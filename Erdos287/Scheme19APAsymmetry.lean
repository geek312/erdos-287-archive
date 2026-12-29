import Erdos287.Scheme19APLcmLoss

namespace Erdos287.Scheme19AP
open Finset Real Filter Scheme18AP
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {m : ℕ} (R : Rows m)

theorem asymmetric_product (hm : 1 ≤ m) :
    log (R.h (0,0)) + ((m:ℝ)-1)^2*log ((max R.A R.B:ℕ):ℝ) ≤
      ∑ z ∈ pairs m, log (R.h z) := by
  let S := range (m-1) ×ˢ Ico 1 m
  have sub : insert (0,0) S ⊆ pairs m := by
    intro z hz
    rcases mem_insert.mp hz with rfl|u
    · exact mem_product.mpr ⟨mem_range.mpr hm,mem_range.mpr hm⟩
    obtain ⟨l,r⟩ := mem_product.mp u
    exact mem_product.mpr ⟨mem_range.mpr ((mem_range.mp l).trans_le (Nat.sub_le _ _)),
      mem_range.mpr (mem_Ico.mp r).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun z hz _ => log_nonneg (show (1:ℝ) ≤ R.h z by exact_mod_cast R.pos z hz)))
  rw [sum_insert (by simp [S])]
  apply add_le_add le_rfl
  have ca : (S.card:ℝ) = ((m:ℝ)-1)^2 := by
    simp only [S,card_product,card_range,Nat.card_Ico,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,sq]
  rw [←ca,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  rintro ⟨i,j⟩ h
  obtain ⟨l,r⟩ := mem_product.mp h
  have il := mem_range.mp l
  obtain ⟨a,b⟩ := interior_gap R (i:=i) (j:=j) (by omega) (mem_Ico.mp r).2 (mem_Ico.mp r).1
  apply log_le_log (Nat.cast_pos.mpr (R.a.trans_le (le_max_left _ _)))
  exact Nat.cast_le.mpr (max_le a b)

/-- Explicit dependence on the larger of the two primitive steps. -/
theorem asymmetric_common (hm : 1 ≤ m) {L : ℕ} (pos : 0 < L)
    (common : ∀ z ∈ pairs m, R.h z ∣ L) :
    log (R.h (0,0)) + (((m:ℝ)-1)^2-4*m)*log ((max R.A R.B:ℕ):ℝ) ≤ log L +
       (m:ℝ)^2*(3*log m+(log m)^2) := by
  have loss := (asymmetric_product R hm).trans (total_cost R hm pos common)
  have mp : 0 < m := hm
  have fac : log (m.factorial:ℝ) ≤ (m:ℝ)*log m := by
    have aux := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos m))
      (Nat.cast_le.mpr (Nat.factorial_le_pow m))
    rwa [Nat.cast_pow,Real.log_pow] at aux
  rw [repeatedBudget,Nat.cast_mul (R.A*R.B) m.factorial,log_mul (Nat.cast_ne_zero.mpr (Nat.mul_pos R.a R.b).ne')
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'),Nat.cast_mul,log_mul
    (Nat.cast_ne_zero.mpr R.a.ne') (Nat.cast_ne_zero.mpr R.b.ne')] at loss
  have a := log_le_log (Nat.cast_pos.mpr R.a) (Nat.cast_le.mpr (le_max_left R.A R.B))
  have b := log_le_log (Nat.cast_pos.mpr R.b) (Nat.cast_le.mpr (le_max_right R.A R.B))
  linarith only [loss,mul_le_mul_of_nonneg_left fac (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left (add_le_add a b) (Nat.cast_nonneg (α:=ℝ) m)]

theorem site_content_bound {x A Z : ℕ} (xp : 0 < x)
    (z : ∀ i ≤ m, x+A*i ≤ Z) :
    log (rowLcm x A (m+1)) + m * log (Nat.gcd x A) ≤ ((m:ℝ)+1)*log Z := by
  have upper : aprod x A (m+1) ≤ Z^(m+1) := by
    calc
      _ ≤ ∏ _i ∈ range (m+1), Z :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => z i (by
          have := mem_range.mp hi
          omega))
      _ = _ := by simp
  have pp : 0 < aprod x A (m+1) := prod_pos (fun _ _ => by positivity)
  have l := log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr upper)
  rw [Nat.cast_pow,log_pow,Nat.cast_succ] at l
  linarith [(ap_log_loss m x A xp).1]

theorem site_content_asymptotic {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x y A B Z : ℕ, 0 < x → x < y → 0 < A → 0 < B →
    (∀ i < m, ∀ j < m, x + A*i < y + B*j ∧ y+B*j-(x+A*i) ∣ x+A*i) →
    (∀ i < m, x+A*i ≤ Z) →
    log ((y-x:ℕ):ℝ) + (1-ε)*(m:ℝ)^3 + ((m:ℝ)-1)*log (Nat.gcd x A) ≤ m*log Z := by
  filter_upwards [gap_lcm_asymptotic ep,eventually_gt_atTop 0] with m h mp
  intro x y A B Z xp xy a b edges z
  have vl : 0 < rowLcm x A m := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr (fun i _ => by positivity))
  have v := h x y A B _ xy a b vl edges (fun i hi j hj =>
    (edges i hi j hj).2.trans (dvd_lcm (mem_range.mpr hi)))
  apply (add_le_add v le_rfl).trans
  cases m with
  | zero => omega
  | succ m =>
      rw [Nat.cast_succ,add_sub_cancel_right]
      exact site_content_bound xp (fun i hi => z i (by omega))
end
end Erdos287.Scheme19AP
