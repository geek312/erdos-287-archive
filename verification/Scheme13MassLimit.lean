import verification.Scheme13QuadraticMass
import verification.Scheme13Oscillation

/-! An infinite family forces peaks in the ordinary densities
of the possible denominators of every nontrivial mass interval. -/
namespace Erdos287.Scheme13MassLimit
open Filter Real Finset Scheme13Oscillation Scheme13MassBands Scheme13MassSlice
open Scheme13QuadraticMass Scheme13FamilyLimits Scheme13Fusion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {p q B c ε : ℝ} {A : Finset ℕ}

theorem peak (h : IsExceptionalSet A) (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1)
    (cp : 0 < c) (cu : exp 1*c ≤ 1) (ep : 0 < ε)
    (lo : c*A.max' h.nonempty < (A.min' h.nonempty:ℝ)-1)
    (big : (1+exp (q-p))/ε ≤ c*A.max' h.nonempty) :
    let S := slice A p q
    let t := segment h hp pq hq
    let n := S.max' t.nonempty
    c*A.max' h.nonempty < (n:ℝ) ∧
    gain (exp 1*c-ε) (exp (p-q)) ≤ fraction (Hit p q) n := by
  let S := slice A p q
  let t := segment h hp pq hq
  let n := S.max' t.nonempty
  have mv := mem_filter.mp (S.min'_mem t.nonempty)
  have nv := mem_filter.mp (S.max'_mem t.nonempty)
  have hn : c*A.max' h.nonempty < (n:ℝ) := by
    have k : (A.min' h.nonempty:ℝ) ≤ n := by exact_mod_cast A.min'_le _ nv.1
    linarith
  have np : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have a := (mul_le_mul_of_nonneg_left lo.le (exp_pos 1).le).trans (front h mv.1 mv.2.2)
  have u := offset cp cu (back h nv.1 nv.2.1) a
    (show 1+exp (q-p) ≤ ε*n from by
      rw [mul_comm]
      exact (div_le_iff₀ ep).mp (big.trans hn.le))
  have k := cardinal np u (span h hp pq hq)
  rw [neg_sub] at k
  have inc : S ⊆ occurs (Hit p q) n := by
    intro j hj
    obtain ⟨v,l,r⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (h.two_le _ v),
      S.le_max' j hj⟩,A,h,v,l,r⟩
  exact ⟨hn,(le_div_iff₀ np).mpr (k.le.trans (by exact_mod_cast card_le_card inc))⟩

theorem often (f : Reach B) (du : exp 1*B ≤ 1)
    (e : {M : ℕ | ExceptionalMax M}.Infinite) (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1)
    (cp : 0 < c) (cb : c < B) (ep : 0 < ε) :
    ∃ᶠ X : ℕ in atTop, gain (exp 1*c-ε) (exp (p-q)) ≤ fraction (Hit p q) X := by
  apply frequently_atTop.mpr
  intro T
  have u := tendsto_natCast_atTop_atTop.const_mul_atTop cp
  have h := (Nat.frequently_atTop_iff_infinite.mpr e).and_eventually
    ((first_lower f cp cb).and ((u.eventually (eventually_ge_atTop ((1+exp (q-p))/ε))).and
      (u.eventually (eventually_ge_atTop (T:ℝ)))))
  obtain ⟨M,⟨A,hA,rfl⟩,l,b,t⟩ := h.exists
  have cu := (mul_le_mul_of_nonneg_left cb.le (exp_pos 1).le).trans du
  obtain ⟨v,w⟩ := peak hA hp pq hq cp cu ep (l A hA rfl) b
  exact ⟨_,by exact_mod_cast (lt_of_le_of_lt t v).le,w⟩

theorem peaks (f : Reach B) (bp : 0 < B) (du : exp 1*B ≤ 1)
    (e : {M : ℕ | ExceptionalMax M}.Infinite) (hp : 0 ≤ p) (pq : p ≤ q) (hq : q ≤ 1) :
    gain (exp 1*B) (exp (p-q)) ≤ upper (Hit p q) := by
  by_contra! t
  let ε := (gain (exp 1*B) (exp (p-q)) - upper (Hit p q))/3
  have ep : 0 < ε := by unfold ε; linarith
  let c := B-min (B/2) (ε/exp 1)
  have cp : 0 < c := by
    unfold c; linarith [min_le_left (B/2) (ε/exp 1)]
  have cb : c < B := sub_lt_self _ (by positivity)
  have cl : exp 1*(B-c) ≤ ε := by
    rw [mul_comm,← le_div_iff₀ (exp_pos 1)]
    unfold c; linarith [min_le_right (B/2) (ε/exp 1)]
  have w : gain (exp 1*c-ε) (exp (p-q)) ≤ upper (Hit p q) :=
    le_limsup_of_frequently_le (often f du e hp pq hq cp cb ep) (bounded_above _)
  have z := stable du (exp_pos (p-q)).le
    (show 0 ≤ exp 1*(B-c)+ε by have := sub_pos.mpr cb; positivity)
  rw [show exp 1*B-(exp 1*(B-c)+ε) = exp 1*c-ε by ring] at z
  have eq : 3*ε = gain (exp 1*B) (exp (p-q))-upper (Hit p q) := by unfold ε; ring
  linarith only [z,w,eq,ep,cl]

end
end Erdos287.Scheme13MassLimit
