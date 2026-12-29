import Erdos287.Scheme12ContractedRosser

/-! Split each descending Rosser string before a tail that fits in
either of the two remaining boxes of greater relative capacity. -/
namespace Erdos287.Scheme13Packing
open Finset Scheme10Far Chen.LinearSieve
open scoped Classical
noncomputable section

def Fits (D : ℝ) (m : ℕ) : Prop :=
  ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R*S = D →
    ∃ a b : ℕ, a*b = m ∧ (a:ℝ) ≤ R ∧ (b:ℝ) ≤ S

theorem fits_one (D : ℝ) : Fits D 1 :=
  fun _ _ hr hs _ => ⟨1,1,by simp,by simpa using hr,by simpa using hs⟩

theorem Fits.step {D : ℝ} {p m : ℕ} (h : Fits (D/p) m)
    (hp : 0 < (p:ℝ)) (hsq : (p:ℝ)^2 ≤ D) : Fits D (p*m) := by
  intro R S hr hs eq
  by_cases le : (p:ℝ) ≤ R
  · obtain ⟨a,b,e,r,s⟩ := h (R/p) S ((one_le_div hp).mpr le) hs
      (by rw [div_mul_eq_mul_div,eq])
    exact ⟨p*a,b,by rw [mul_assoc,e],by rw [Nat.cast_mul,mul_comm]; exact (le_div_iff₀ hp).mp r,s⟩
  · have le' : (p:ℝ) ≤ S := by
      by_contra! hu
      have := mul_lt_mul (not_le.mp le) hu.le (by linarith) hp.le
      nlinarith
    obtain ⟨a,b,e,r,s⟩ := h R (S/p) hr ((one_le_div hp).mpr le')
      (by rw [← mul_div_assoc,eq])
    exact ⟨a,p*b,by rw [mul_left_comm,e],r,by rw [Nat.cast_mul,mul_comm]; exact (le_div_iff₀ hp).mp s⟩

structure Anchor (D : ℝ) (t m : ℕ) : Prop where
  pos : 0 < m
  divides : m ∣ t
  fit : Fits D m
  tail : (t:ℝ)^2 ≤ D*m

theorem one_anchor {D : ℝ} {t : ℕ} (hs : (t:ℝ)^2 ≤ D) : Anchor D t 1 :=
  ⟨one_pos,one_dvd _,fits_one _,by simpa using hs⟩

theorem Anchor.step {D : ℝ} {p t m : ℕ} (a : Anchor (D/p) t m)
    (hp : 0 < (p:ℝ)) (hsq : (p:ℝ)^2 ≤ D) : Anchor D (p*t) (p*m) := by
  refine ⟨Nat.mul_pos (by exact_mod_cast hp) a.pos, Nat.mul_dvd_mul_left _ a.divides,
    a.fit.step hp hsq, ?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_left a.tail (sq_nonneg _)).trans_eq ?_
  field_simp

theorem packing (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (z : ℕ) (upper : Bool) (D : ℝ) (hD : 1 < D)
    {ps : List ℕ} (hps : ps ∈ rosserTerms P z upper D) :
    ∃ m, Anchor D ps.prod m ∧ (m = 1 ∨ m < ps.prod) := by
  induction z using Nat.strong_induction_on generalizing upper D ps with
  | h z ih =>
    by_cases h : (ps.prod:ℝ)^2 ≤ D
    · exact ⟨1,one_anchor h,Or.inl rfl⟩
    rw [rosserTerms] at hps
    split_ifs at hps with hstop
    · simp at hps
    rcases List.mem_cons.mp hps with rfl | hps
    · exact False.elim (h (by simpa using hD.le))
    obtain ⟨p,_,he⟩ := List.mem_flatMap.mp hps
    split_ifs at he with hm
    · obtain ⟨qs,hq,rfl⟩ := List.mem_map.mp he
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p hm).two_le
      have hp : (0:ℝ) < p := by linarith
      have hsq : (p:ℝ)^2 ≤ D := by
        cases upper
        · have hz : (z:ℝ)^2 < D := by simpa using hstop
          have hl : (p:ℝ) < z := by exact_mod_cast p.isLt
          nlinarith
        · have v : (p:ℝ)^2 < D/p := rosserTerms_lower_level (by simpa using hq)
          exact (v.trans_le (div_le_self (by linarith) (by linarith))).le
      have hh : 1 < D/p := (lt_div_iff₀ hp).mpr (by nlinarith)
      obtain ⟨m,a,b⟩ := ih p p.isLt (!upper) (D/p) hh hq
      rw [List.prod_cons,Nat.cast_mul,mul_pow] at h
      have gt : 1 < qs.prod := by
        by_contra! bad
        have one : (qs.prod:ℝ) ≤ 1 := by exact_mod_cast bad
        exact h ((mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Nat.cast_nonneg _) one)).trans hsq)
      exact ⟨p.val*m,a.step hp hsq,Or.inr (Nat.mul_lt_mul_of_pos_left
        (b.elim (fun he => he.symm ▸ gt) id) (hP p hm).pos)⟩
    · simp at he

end
end Erdos287.Scheme13Packing
