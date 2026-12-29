import Erdos287.Scheme13Omission

/-! The equally spaced plan works for all ratios up to two. It also fixes
the asymptotic lower endpoint of the permitted denominator region. -/
namespace Erdos287.Scheme13Near
open Finset Filter Real Topology Scheme9Isolation Scheme13Spacing Scheme13Omission
open private log_strict from Erdos287.Scheme9GRHIsolatedScales
noncomputable section

theorem harmonic_upper {A : Finset ℕ} (h : IsExceptionalSet A) :
    (A.min' h.nonempty:ℝ)-1 < A.max' h.nonempty / exp 1 := by
  let a := A.min' h.nonempty
  let M := A.max' h.nonempty
  have ha : 2 ≤ a := h.two_le _ (A.min'_mem _)
  have ham : a ≤ M := A.min'_le _ (A.max'_mem _)
  have p : 0 < (a:ℝ)-1 := by
    rw [sub_pos]; exact_mod_cast (show 1 < a by omega)
  have m : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hs : (∑ n ∈ A, (1:ℝ)/n) = 1 := by
    have h' := congrArg (fun x : ℚ => (x:ℝ)) h.sum_inv_eq_one
    push_cast at h'
    exact h'
  have hlt := log_strict ha ham
  have low : 1 ≤ ∑ n ∈ Icc a M, (1:ℝ)/n := by
    apply le_trans hs.ge
    exact sum_le_sum_of_subset_of_nonneg (fun n hn =>
      mem_Icc.mpr ⟨A.min'_le n hn,A.le_max' n hn⟩) (fun _ _ _ => by positivity)
  rw [← add_sum_Ioc_eq_sum_Icc ham] at low
  have v := (lt_div_iff₀ p).mp ((lt_log_iff_exp_lt (by positivity)).mp (low.trans_lt hlt))
  exact (lt_div_iff₀ (exp_pos 1)).mpr (by rw [mul_comm]; exact v)

theorem lower_of_miss {A : Finset ℕ} (h : IsExceptionalSet A) {z Y : ℕ} (miss : Missing Y z)
    (hy : A.max' h.nonempty ≤ Y) (hz : z < A.max' h.nonempty) :
    (z:ℝ) ≤ (A.min' h.nonempty:ℝ)-1 := by
  have ht : z < A.min' h.nonempty := by
    obtain ⟨no,nxt⟩ := miss A h hy
    exact lt_of_not_ge (fun he => (h.gap_le_two z he hz).elim no nxt)
  rw [le_sub_iff_add_le]
  exact_mod_cast ht

theorem rule_out {X Y z : ℕ} (miss : Missing Y z) (hxy : X ≤ Y)
    (low : X/exp 1 ≤ (z:ℝ)) (hi : (z:ℝ) < X) : ¬ ExceptionalMax X := by
  rintro ⟨A,h,rfl⟩
  exact (low.trans (lower_of_miss h miss hxy (by exact_mod_cast hi))).not_gt (harmonic_upper h)

theorem equal_spacing {c : ℝ} (hc : 0 < c) (hu : c < 1/3) :
    ∀ᶠ Y : ℕ in atTop, ∃ z : ℕ, c*Y < z ∧ (z:ℝ) < Y ∧ Missing Y z := by
  obtain ⟨d,hd⟩ := exists_nat_gt (c/(1-3*c))
  have h1 : 0 < 1-3*c := by linarith
  have dp : 0 < (d:ℝ) := lt_trans (by positivity) hd
  have hdp : 0 < d := by exact_mod_cast dp
  obtain ⟨t,ht,ht'⟩ := exists_between (show c*(3*(d:ℝ)+1) < d by
    linarith only [(div_lt_iff₀ h1).mp hd])
  have tp : 0 < t := lt_trans (by positivity) ht
  let G := 4*d+1
  let p : Plan G d := {
    c := fun g => g.val/t
    nn := fun g => by positivity
    mono := by
      intro g h e
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr e) tp
    lower := fun _ _ => c
    upper := fun _ _ => 1
    fits := by
      intro g h e
      have a : (d:ℝ)+g.val ≤ h.val := by
        have : d + g.val ≤ h.val := by unfold edge at e; omega
        exact_mod_cast this
      have b : (h.val:ℝ) ≤ g.val + (3*(d:ℝ)+1) := by
        have : h.val ≤ g.val+(3*d+1) := by unfold edge at e; dsimp [G] at e; omega
        exact_mod_cast this
      refine ⟨hc,zero_lt_one,?_,?_⟩
      · rw [← sub_div,← mul_div_assoc,div_lt_iff₀ tp,one_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hc.le) ht
      · rw [one_mul,← sub_div,lt_div_iff₀ tp,one_mul]
        linarith }
  filter_upwards [force hdp (show 4*d < G by unfold G; omega) p] with y h
  obtain ⟨g,j,_,z,hl,hh,miss⟩ := h
  exact ⟨z,hl,by simpa [p] using hh,miss⟩

theorem first_lower {c : ℝ} (hc : 0 < c) (hu : c < 1/3) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M →
      c*M < (A.min' h.nonempty:ℝ)-1 := by
  filter_upwards [equal_spacing hc hu] with M hm A ha h
  obtain ⟨z,lo,hi,miss⟩ := hm
  subst M
  exact lo.trans_le (lower_of_miss ha miss le_rfl (by exact_mod_cast hi))

theorem near {r : ℝ} (hr : 3/exp 1 < r) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, r*X ≤ Y → (Y:ℝ) ≤ 2*X →
      ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  have ep := exp_pos 1
  have rp := lt_trans (by positivity : 0 < 3/exp 1) hr
  have e3 : exp 1 < 3 := by linarith [exp_one_lt_d9]
  have r1 : 1 < r := lt_trans ((lt_div_iff₀ ep).mpr (by linarith)) hr
  obtain ⟨c,hc,hu⟩ := exists_between (show 1/(exp 1*r)<1/3 by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(div_lt_iff₀ ep).mp hr])
  have cp : 0 < c := lt_trans (by positivity) hc
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (equal_spacing cp hu)
  filter_upwards [eventually_ge_atTop Z] with X hx Y hxy hy ex
  have le : X ≤ Y := Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) X) r1.le).trans hxy)
  obtain ⟨z,lo,hi,miss⟩ := hZ Y (hx.trans le)
  rcases lt_or_ge z X with h | h
  · refine rule_out miss le (le_trans ?_ lo.le) (by exact_mod_cast h) ex.1
    have ce := (div_lt_iff₀ (mul_pos ep rp)).mp hc
    rw [div_le_iff₀ ep]
    calc
      (X:ℝ) ≤ (c*(exp 1*r))*X := le_mul_of_one_le_left (by positivity) ce.le
      _ = c*(r*X)*exp 1 := by ring
      _ ≤ _ := by gcongr
  · refine rule_out miss le_rfl ?_ hi ex.2
    rw [div_le_iff₀ ep]
    exact hy.trans (by rw [mul_comm (z:ℝ)]; gcongr; linarith [exp_one_gt_d9])

end
end Erdos287.Scheme13Near
