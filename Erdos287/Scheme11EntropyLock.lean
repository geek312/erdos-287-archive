import Erdos287.Scheme11Truncation
import Erdos287.Scheme11PrimeHoles
import Erdos287.Scheme11Loss
import Erdos287.Scheme11UnconditionalIsolation

/-! A short truncation suffices for a first order logarithmic loss. -/
namespace Erdos287.Scheme11EntropyLock
open Finset Filter Real Scheme11Truncation Scheme9Paths Scheme9Isolation Scheme10Isolation
noncomputable section

theorem forced_omissions : ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ,
    (∀ n ∈ H, 9*M < 20*n ∧ n ≤ M) ∧
    (53:ℝ)/100*M*rate M ≤ (H.card:ℝ) ∧
    ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → Disjoint H A := by
  obtain ⟨N,hN⟩ := Scheme11PrimeHoles.many_holes
  filter_upwards [scales N,eventually_gt_atTop 1] with M s hm
  obtain ⟨a,b,c,d,_,_,_,z⟩ := s
  have t : 3*trunc M^2 ≤ M := by nlinarith
  obtain ⟨H,hi,hn⟩ := hN M (trunc M) a b t
  refine ⟨H,fun n h => ⟨(hi n h).1,(hi n h).2.1⟩,?_,?_⟩
  · unfold rate
    rw [← mul_div_assoc,div_le_iff₀ (log_pos (by exact_mod_cast hm : 1 < (M:ℝ)))]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg M)]) hn
  · intro A h e
    refine disjoint_left.mpr fun n hh ha => ?_
    obtain ⟨p,hp,dv,lo⟩ := (hi n hh).2.2
    have large : M / (3*trunc M) < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      nlinarith only [lo,Nat.zero_le M])
    have v := entropy_of_hit (A:=A) (fun k hk =>
      ⟨lt_of_lt_of_le (by decide : 0 < 2) (h.two_le k hk),e ▸ A.le_max' k hk⟩)
      h.sum_inv_eq_one (by omega) c hp large ha dv
    rw [d] at v
    exact notMem_empty _ v

theorem upper_envelope : ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
    A.max' h.nonempty = M →
    (A.min' h.nonempty:ℝ)/M ≤ exp (-1) - rate M/(2*exp 1) ∧
    (A.card:ℝ)/M ≤ 1 - exp (-1) - rate M/20 := by
  filter_upwards [forced_omissions,scales 0] with M f s A h hm
  obtain ⟨H,hi,hc,hd⟩ := f
  obtain ⟨_,_,_,_,x,y,b,_⟩ := s
  exact Scheme11Loss.loss h hm (hd A h hm) hi hc x y b

theorem unconditional_first_denominator_upper :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
    A.max' h.nonempty = M →
    (A.min' h.nonempty:ℝ) ≤ M / exp 1 * (1 - log (log M) / (2 * log M)) := by
  filter_upwards [upper_envelope,eventually_gt_atTop 1] with M s p A h e
  have hp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  apply ((div_le_iff₀ hp).mp (s A h e).1).trans_eq
  rw [exp_neg]
  unfold rate
  ring

theorem unconditional_arity_upper :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
    A.max' h.nonempty = M →
    (A.card:ℝ) ≤ M * (1 - exp (-1) - log (log M) / log M / 20) := by
  filter_upwards [upper_envelope,eventually_gt_atTop 0] with M s p A h e
  rw [mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast p : 0 < (M:ℝ))).mp (s A h e).2

theorem completion_domain_of_701 {m N : ℕ} (F : Grid 1032 m)
    (input : MomentSupply F (initial (G:=701) (by decide)) N 1000000 (40045/10000)) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
    A.max' h.nonempty = M →
    (A.min' h.nonempty:ℝ)/M ∈ Set.Ioc (332/1000)
      (exp (-1) - log (log M)/(2*exp 1*log M)) ∧
    (576:ℝ)/1000 < (A.card:ℝ)/M ∧ (A.card:ℝ)/M < 1 - exp (-1) := by
  obtain ⟨Z,hZ⟩ := Scheme11Isolation.near701_first_and_arity F input
  filter_upwards [upper_envelope,scales 0,eventually_ge_atTop Z] with M s b big A h hm
  obtain ⟨a,c⟩ := hZ A h (by rwa [hm])
  rw [hm] at a c
  obtain ⟨u,v⟩ := s A h hm
  obtain ⟨_,_,_,_,x,_⟩ := b
  refine ⟨⟨?_,u.trans_eq (by unfold rate; ring)⟩,by linarith only [c],by linarith only [v,x]⟩
  have ll := div_le_div_of_nonneg_right
    (sub_le_self (A.min' h.nonempty:ℝ) zero_le_one) (Nat.cast_nonneg M)
  linarith only [a,ll]

end
end Erdos287.Scheme11EntropyLock
