import Erdos287.Scheme11Pruned
import Erdos287.Scheme11EntropyLock
import Erdos287.Scheme11EntropyScale

/-! Use the longer entropy truncation and remove all listed multiples.
The resulting certificate is uniform in the prospective representation. -/
namespace Erdos287.Scheme11EntropyRoute
open Finset Filter Real Scheme11EntropyScale Scheme11Truncation
noncomputable section

theorem pruned_certificate : ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ,
    (∀ n ∈ H, 9*M < 20*n ∧ n ≤ M) ∧
    ((53:ℝ)/100*M*rate M ≤ (H.card:ℝ)) ∧
    ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → Disjoint H A := by
  obtain ⟨N,z⟩ := Scheme11Pruned.pruned_omissions
  filter_upwards [z,Scheme11EntropyScale.scales N,list_small] with M hm s e
  exact hm (T M) s.2.2.1 s.2.2.2 s.2.1 e

theorem forced_reciprocal_loss : ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ,
    (∀ n ∈ H, (M:ℝ)/exp 1+1 ≤ n ∧ n ≤ M) ∧
    (53:ℝ)/100*rate M ≤ (∑ n ∈ H, (1:ℝ)/n) ∧
    ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → Disjoint H A := by
  filter_upwards [pruned_certificate,eventually_ge_atTop 100] with M z h
  obtain ⟨H,hi,hc,hd⟩ := z
  have hm : (100:ℝ) ≤ M := by exact_mod_cast h
  have mp : (0:ℝ) < M := by linarith
  refine ⟨H,?_,?_,hd⟩
  · intro n hn
    refine ⟨?_,(hi n hn).2⟩
    have lo : (9:ℝ)*M < 20*n := by exact_mod_cast (hi n hn).1
    have a : (M:ℝ)/exp 1 ≤ 2*M/5 := (div_le_iff₀ (exp_pos _)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left exp_one_gt_d9.le mp.le])
    linarith only [lo,a,hm]
  · have e : (53:ℝ)/100*rate M ≤ H.card * (1/(M:ℝ)) := by
      rw [← mul_div_assoc, mul_one,le_div_iff₀ mp]
      linarith only [hc]
    refine e.trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun n hn => one_div_le_one_div_of_le
      (by exact_mod_cast (show 0 < n from by have := (hi n hn).1; omega))
      (by exact_mod_cast (hi n hn).2)

theorem entropy_upper_envelope : ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
    A.max' h.nonempty = M →
    (A.min' h.nonempty:ℝ)/M ≤ exp (-1) - rate M/(2*exp 1) ∧
    (A.card:ℝ)/M ≤ 1 - exp (-1) - rate M/20 := by
  filter_upwards [pruned_certificate,Scheme11Truncation.scales 0] with M f s A h hm
  obtain ⟨H,hi,hc,hd⟩ := f
  obtain ⟨_,_,_,_,x,y,b,_⟩ := s
  exact Scheme11Loss.loss h hm (hd A h hm) hi hc x y b

end
end Erdos287.Scheme11EntropyRoute
