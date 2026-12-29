import Erdos287.Scheme15BandConflict
import Erdos287.Scheme15BandThreshold

namespace Erdos287.Scheme16High
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Band Scheme15Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- A row for deleting only top-half even denominators, omitting the endpoint. -/
def row (V : ℝ) (t : ℕ) : Finset ℕ :=
  (range (⌊V⌋₊+1)).filter (fun j =>
    V < 2*(j:ℝ) ∧ (j:ℝ) < V ∧ Even (t*j) ∧ t.Coprime j)

variable {p t b : ℕ} {V : ℝ}

theorem row_iff {j : ℕ} :
    j ∈ row V t ↔ V < 2*(j:ℝ) ∧ (j:ℝ) < V ∧ Even (t*j) ∧ t.Coprime j := by
  rw [row,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.2.1.le)),h⟩⟩

theorem unit_iff (hp : p.Prime) (e : t=p^(b+1)) (j : ℕ) :
    t.Coprime j ↔ ¬p∣j := by
  rw [e,Nat.coprime_pow_left_iff (Nat.succ_pos _),hp.coprime_iff_not_dvd]

private theorem one_of_four (hp : p.Prime) (e : t=p^(b+1)) (n : ℕ) :
    ∃ j : ℕ, 2*n ≤ j ∧ j ≤ 2*n+2 ∧ Even (t*j) ∧ t.Coprime j := by
  by_cases h : p = 2
  · have et : Even t := by rw [even_iff_two_dvd,h.symm,e];exact dvd_pow_self _ (by omega)
    refine ⟨2*n+1,by omega,by omega,et.mul_right _,(unit_iff hp e _).mpr ?_⟩
    rw [h]
    omega
  by_cases dv : p ∣ 2*n
  · refine ⟨2*n+2,by omega,le_rfl,Even.mul_left (by rw [even_iff_two_dvd];omega) _,
      (unit_iff hp e _).mpr ?_⟩
    intro bad
    have dz : p ∣ 2 := (Nat.dvd_add_right dv).mp bad
    have := Nat.le_of_dvd (show 0 < 2 by decide) dz
    have := hp.two_le
    omega
  exact ⟨2*n,le_rfl,by omega,(even_two_mul _).mul_left _,(unit_iff hp e _).mpr dv⟩

theorem dense_count (hp : p.Prime) (e : t=p^(b+1)) (hv : 64 ≤ V) :
    ⌊V⌋₊ ≤ 16*(row V t).card := by
  let N := ⌊V⌋₊
  have hi : (N:ℝ) ≤ V := Nat.floor_le (by linarith)
  have lo : V < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have big : 64 ≤ N := Nat.le_floor (by norm_num;exact hv)
  choose f spec using one_of_four hp e
  let g := fun i => f (N/4+1+2*i)
  have cnt : (range (N/16+1)).card ≤ (row V t).card := by
    apply card_le_card_of_injOn g
    · intro i hi'
      simp only [mem_coe,mem_range] at hi'
      obtain ⟨hl,hu,s⟩ := spec (N/4+1+2*i)
      apply row_iff.mpr
      refine ⟨?_,?_,s⟩
      · have low : (N:ℝ)+1 ≤ 2*(g i:ℝ) := by exact_mod_cast
          (show N+1 ≤ 2*g i by unfold g; omega)
        exact lo.trans_le low
      · have lt : g i < N := by unfold g;omega
        exact (Nat.cast_lt.mpr lt).trans_le hi
    · intro i _ j _ eq
      obtain ⟨li,ui,_⟩ := spec (N/4+1+2*i)
      obtain ⟨lj,uj,_⟩ := spec (N/4+1+2*j)
      change f (N/4+1+2*i) = f (N/4+1+2*j) at eq
      omega
  rw [card_range] at cnt
  change N ≤ _
  omega

theorem dense_fill (hp : p.Prime) (e : t=p^(b+1)) (pv : (p:ℝ) ≤ V)
    (large : (4*16*(budget 16+1):ℕ) ≤ V) :
    Covers p (row V t) (budget 16) := by
  have big : 64 ≤ V := by
    refine le_trans ?_ large
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (budget 16)]
  apply inverse_coverage hp (Nat.le_floor pv) (by norm_num) (Nat.le_floor large)
    (dense_count hp e big)
  intro j hj
  obtain ⟨_,upper,_,cop⟩ := row_iff.mp hj
  exact ⟨Nat.le_floor upper.le,(unit_iff hp e j).mp cop⟩

end
end Erdos287.Scheme16High
