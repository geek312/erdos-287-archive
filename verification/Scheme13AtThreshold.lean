import verification.Scheme13FamilyDensity

/-! The critical family gives density one and pins both normalized
coordinates. No rate of convergence or finite cutoff is inferred. -/
namespace Erdos287.Scheme13AtThreshold
open Filter Real Finset Scheme13ParameterLimit Scheme13FamilyLimits Scheme13FamilyDensity
noncomputable section
set_option maxHeartbeats 950000

variable {α : ℝ}

theorem value : reach Critical = 1/exp 1 := by
  have h : 0 < 2-2/(1+exp 1) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]; linarith [exp_pos 1]
  unfold reach Critical
  rw [div_eq_div_iff h.ne' (exp_pos _).ne']
  field_simp
  ring

theorem count_value : countCut (1/exp 1) = 1-1/exp 1 := by
  unfold countCut
  rw [show (2:ℝ)=1+1 by norm_num,exp_add]
  field_simp
  ring

theorem endpoint (hp : 0 < α) (ha : α ≤ 1) (h : Family Critical α) : Reach (1/exp 1) := by
  rw [← value]
  exact of_family (by unfold Critical; positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith [exp_one_gt_d9])) hp ha h

theorem density_one (hp : 0 < α) (ha : α ≤ 1) (h : Family Critical α) :
    Scheme11Isolation.lowerDensity 1 := by
  have z : exp 1 * (1/exp 1) = 1 := by field_simp
  simpa only [z] using density (endpoint hp ha h) (by positivity) z.le

theorem size {A : Finset ℕ} (h : IsExceptionalSet A) :
    (A.card:ℝ) + A.min' h.nonempty ≤ A.max' h.nonempty + (1:ℝ) := by
  have sub : A ⊆ Icc (A.min' h.nonempty) (A.max' h.nonempty) :=
    fun x hx => mem_Icc.mpr ⟨A.min'_le _ hx,A.le_max' _ hx⟩
  have v := card_le_card sub
  rw [Nat.card_Icc] at v
  have a := A.min'_le _ (A.max'_mem h.nonempty)
  exact_mod_cast (show A.card+A.min' h.nonempty ≤ A.max' h.nonempty+1 by omega)

theorem coordinates (hp : 0 < α) (ha : α ≤ 1) (h : Family Critical α)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ hA : IsExceptionalSet A,
      A.max' hA.nonempty = M →
      |(A.min' hA.nonempty : ℝ)/M - 1/exp 1| < ε ∧
      |(A.card : ℝ)/M - (1-1/exp 1)| < ε := by
  have z : exp 1 * (1/exp 1) = 1 := by field_simp
  have lo : (1:ℝ)/3 ≤ 1/exp 1 :=
    (one_div_le_one_div_of_le (exp_pos 1) (by linarith [exp_one_lt_d9]))
  have v := lower (endpoint hp ha h) lo z.le (ε/2) (by positivity)
  rw [count_value] at v
  filter_upwards [v,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2/ε))] with M hm hM A ha' eq
  obtain ⟨a,b⟩ := hm A ha' eq
  have u := size ha'
  rw [eq] at u
  have m : 0 < (M:ℝ) := lt_trans (by positivity) hM
  have e := (div_lt_iff₀ he).mp hM
  rw [abs_lt,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ m,div_lt_iff₀ m,lt_div_iff₀ m,div_lt_iff₀ m]
  constructor <;> constructor <;> linarith

end
end Erdos287.Scheme13AtThreshold
