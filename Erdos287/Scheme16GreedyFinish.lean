import Erdos287.Scheme16GreedyRates

namespace Erdos287.Scheme16Greedy
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Completion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {M N d : ℕ} {A P R D : Finset ℕ} {c : ℝ}

variable {Q X : Finset ℕ}

theorem finish_data (sub : X ⊆ A)
    (s : ∀ z ∈ A \ X, Safe M A z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M))
    (eq : mass X = 1) : Completed M A := by
  refine ⟨X,sub,eq,no_new (fun z h => (s z h).1),⟨fun h => sub h,?_⟩,s⟩
  intro h
  by_contra bad
  exact (Nat.lt_irrefl _) (s M (mem_sdiff.mpr ⟨h,bad⟩)).1.2.2.2.2.2

/-- The last greedy step changes only entries on the smaller grid.
It remains possible to correct the residual exactly on the reserved sites. -/
theorem finish (v : Economy M d N R c)
    (sub : X ⊆ A)
    (olds : ∀ z ∈ A \ X, Safe M A z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M))
    (qx : Q ⊆ X)
    (qs : ∀ z ∈ Q, Safe M A z ∧ z∉R ∧ z ∣ Nat.lcmUpto (cut N))
    (qsize : c ≤ (mass Q:ℝ))
    (rx : R \ D ⊆ X)
    (rs : ∀ z ∈ R, Safe M A z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M))
    (g : (mass X).den ∣ Nat.lcmUpto (cut N))
    (gridfill : ∀ q : ℚ, q.den ∣ Nat.lcmUpto (cut N) → κ N ≤ (d:ℝ)*q → (d:ℝ)*q ≤ 8*κ N →
      ∃ S ⊆ R \ D, mass S = q)
    (low : 1+1/2/log M ≤ (mass X:ℝ)) (up : (mass X:ℝ) ≤ 1+2/log M) :
    Completed M A := by
  have dp := Nat.cast_pos (α:=ℝ) |>.mpr v.dp
  have mp := Nat.cast_pos (α:=ℝ) |>.mpr v.mp
  have u := v.unit
  have kp : 0 ≤ κ N / d := (show (0:ℝ) ≤ 2/M by positivity).trans u
  obtain ⟨T,t,l,h⟩ := reduce v.mp (fun n hn => (qs n hn).1.2.2.2.2.1) qx
    (show 1+κ N/d ≤ (mass X:ℝ) by linarith only [low,v.step])
    (by linarith only [kp,qsize,up,v.small])
  let q := mass (X \ T) - 1
  have qd : q.den ∣ Nat.lcmUpto (cut N) :=
    (grid (Nat.lcmUpto_pos _)).mpr (excess_grid
      (keep_den (t.trans qx) (fun _ hn => (qs _ (t hn)).2.2) g))
  have eq : (q:ℝ) = (mass (X \ T):ℝ) - 1 := by simp only [q,Rat.cast_sub,Rat.cast_one]
  have ql : κ N ≤ (d:ℝ)*q := by
    rw [mul_comm,← div_le_iff₀ dp]
    linarith only [l,eq]
  have qu : (d:ℝ)*q ≤ 8*κ N := by
    rw [mul_comm,← le_div_iff₀ dp,mul_div_assoc]
    linarith only [h,u,eq,kp]
  obtain ⟨S,s,se⟩ := gridfill q qd ql qu
  have sr : S ⊆ R := s.trans sdiff_subset
  have st : S ⊆ X \ T := fun z hz => mem_sdiff.mpr
    ⟨rx (s hz),fun a => (qs z (t a)).2.1 (sr hz)⟩
  refine finish_data (X:=(X \ T) \ S) (sdiff_subset.trans (sdiff_subset.trans sub)) ?_ ?_
  · intro z hz
    by_cases hs : z ∈ S
    · exact rs _ (sr hs)
    by_cases ht : z ∈ T
    · have data := qs _ (t ht)
      exact ⟨data.1,data.2.2.trans (mono_lcm v.cap)⟩
    exact olds z (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun i =>
      (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨i,ht⟩,hs⟩)⟩)
  rw [show mass ((X \ T) \ S) = mass (X \ T) - mass S from sum_sdiff_eq_sub st,se]
  exact sub_sub_cancel _ _

end
end Erdos287.Scheme16Greedy
