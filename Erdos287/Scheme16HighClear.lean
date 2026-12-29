import Erdos287.Scheme16HighLists
import Erdos287.Scheme16HighPrice

namespace Erdos287.Scheme16High
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Band Scheme15Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Above the square root the only exclusions beyond the initial
smoothness test are even sites strictly between M/2 and M.
The number removed is at most 6M/log M. -/
theorem high_clear : ∀ᶠ M : ℕ in atTop, ∀ a : ℕ, 1 ≤ a → 2 * a ≤ M →
    let A := (Icc a M).filter (fun n => n ∣ Nat.lcmUpto ⌊(M:ℝ)/(2*F₀ M)⌋₊)
    ∃ D ⊆ A, (∀ n∈D, Even n ∧ M<2*n ∧ n<M ∧ ¬ n ∣ Nat.lcmUpto (Nat.sqrt M)) ∧
      (D.card:ℝ) ≤ 6*M/log M ∧ (mass (A \ D)).den ∣ Nat.lcmUpto (Nat.sqrt M) := by
  filter_upwards [cover_top,high_price] with M cov cost a _ ha
  let T := ⌊(M:ℝ)/(2*F₀ M)⌋₊
  let A := (Icc a M).filter (fun n => n ∣ Nat.lcmUpto T)
  have h := high_lists (T:=T) ha
  have c : Coverage (Nat.sqrt M) T (topList M) (price M) := by
    intro t lo hi p b hp e
    rw [price,if_pos (show Active t from ⟨p,b,hp,e⟩)]
    exact cov t ((Nat.zero_le _).trans_lt lo) hi p b hp e
  obtain ⟨D,sub,used,sz,endgrid⟩ := descent (A:=A) h c
    (fun _ hn d => mem_filter.mpr ⟨hn,d⟩) (mass_grid (fun _ hn => (mem_filter.mp hn).2))
  refine ⟨D,sub,?_,(Nat.cast_le.mpr sz).trans cost,endgrid⟩
  intro n hn
  obtain ⟨⟨_,_,_,ev,l,r⟩,nd⟩ := selected_safe h (used n hn)
  exact ⟨ev,l,r,nd⟩

end
end Erdos287.Scheme16High
