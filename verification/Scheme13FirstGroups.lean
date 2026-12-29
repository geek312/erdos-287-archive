import verification.Scheme13CriticalDual

/-! The first five optimal group counts follow from adjacent Farey
fractions bracketing the allowable ratio. Centres may be nonuniform. -/
namespace Erdos287.Scheme13FirstGroups
open Real Scheme13CriticalDual
noncomputable section
set_option maxHeartbeats 1500000
variable {G d : ℕ} {θ : ℝ}

def Feasible (θ : ℝ) (G : ℕ) :=
  ∃ d : ℕ, ∃ c : Fin G → ℝ, StrictMono c ∧ Capacity (exp 1) c d ∧ 2*(d:ℝ) < G*θ

theorem attain (hd : 2*d ≤ G) (hi : (G:ℝ) < (1+exp 1)*d) (ht : 2*(d:ℝ) < G*θ) :
    Feasible θ G := by
  obtain ⟨c,cm,a⟩ := equally_spaced (exp_pos 1) hd hi
  exact ⟨d,c,cm,a,ht⟩

theorem gaps (h : Feasible θ G) :
    ∃ d : ℕ, 2*(d:ℝ) < G*θ ∧ (G:ℝ) < 3.71875*d := by
  obtain ⟨d,c,_,bound,ht⟩ := h
  have q := upper (exp_pos 1).le bound
  have dp : 0 < (d:ℝ) := by
    by_contra! bad
    have z := q.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad)
    have l : (G:ℝ) = 0 := le_antisymm z (Nat.cast_nonneg _)
    rw [l,zero_mul] at ht
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  exact ⟨d,ht,q.trans_lt (mul_lt_mul_of_pos_right (by linarith [exp_one_lt_d9]) dp)⟩

theorem three (lo : 2/3 < θ) (hi : θ ≤ 1) : IsLeast {G | Feasible θ G} 3 := by
  refine ⟨attain (d:=1) (by decide) (by norm_num; linarith [exp_one_gt_d9])
    (by norm_num; linarith),?_⟩
  intro G h
  obtain ⟨d,a,b⟩ := gaps h
  have p := a.trans_le (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg G))
  have l : 2*d < G := by exact_mod_cast (show 2*(d:ℝ) < G by linarith)
  have u : G < 4*d := by exact_mod_cast (show (G:ℝ) < 4*d by linarith [Nat.cast_nonneg (α:=ℝ) d])
  omega

/-- If a/b < G/d < u/v and bu-av=1, both integral coordinates
dominate the corresponding coordinates of the mediant. -/
theorem farey {a b u v : ℕ} (det : b*u = a*v+1) (left : a*d < b*G) (right : v*G < u*d) :
    a+u ≤ G ∧ b+v ≤ d := by
  constructor
  · have l := Nat.mul_le_mul_left u (Nat.succ_le_iff.mpr left)
    have r := Nat.mul_le_mul_left a (Nat.succ_le_iff.mpr right)
    simp only [Nat.succ_eq_add_one] at l r
    linarith only [l,r,congrArg (· * G) det]
  · have l := Nat.mul_le_mul_left v (Nat.succ_le_iff.mpr left)
    have r := Nat.mul_le_mul_left b (Nat.succ_le_iff.mpr right)
    simp only [Nat.succ_eq_add_one] at l r
    linarith only [l,r,congrArg (· * d) det]

theorem seven (lo : 4/7 < θ) (hi : θ ≤ 2/3) : IsLeast {G | Feasible θ G} 7 := by
  refine ⟨attain (d:=2) (by decide) (by norm_num; linarith [exp_one_gt_d9])
    (by norm_num; linarith),?_⟩
  intro G h
  obtain ⟨d,x,y⟩ := gaps h
  have p := x.trans_le (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg G))
  have l : 3*d < 1*G := by exact_mod_cast (show 3*(d:ℝ) < 1*G by linarith)
  have u : 1*G < 4*d := by
    exact_mod_cast (show 1*(G:ℝ) < 4*d by linarith [Nat.cast_nonneg (α:=ℝ) d])
  exact (farey (by decide) l u).1

theorem eleven (lo : 6/11 < θ) (hi : θ ≤ 4/7) : IsLeast {G | Feasible θ G} 11 := by
  refine ⟨attain (d:=3) (by decide) (by norm_num; linarith [exp_one_gt_d9])
    (by norm_num; linarith),?_⟩
  intro G h
  obtain ⟨d,x,y⟩ := gaps h
  have p := x.trans_le (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg G))
  have l : 7*d < 2*G := by exact_mod_cast (show 7*(d:ℝ) < 2*G by linarith)
  have u : 1*G < 4*d := by
    exact_mod_cast (show 1*(G:ℝ) < 4*d by linarith [Nat.cast_nonneg (α:=ℝ) d])
  exact (farey (by decide) l u).1

theorem twenty_six (lo : 14/26 < θ) (hi : θ ≤ 6/11) : IsLeast {G | Feasible θ G} 26 := by
  refine ⟨attain (d:=7) (by decide) (by norm_num; linarith [exp_one_gt_d9])
    (by norm_num; linarith),?_⟩
  intro G h
  obtain ⟨d,x,y⟩ := gaps h
  have p := x.trans_le (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg G))
  have l : 11*d < 3*G := by exact_mod_cast (show 11*(d:ℝ) < 3*G by linarith)
  have u : 4*G < 15*d := by
    exact_mod_cast (show 4*(G:ℝ) < 15*d by linarith [Nat.cast_nonneg (α:=ℝ) d])
  exact (farey (by decide) l u).1

theorem one_forty_five (lo : 78/145 < θ) (hi : θ ≤ 7/13) : IsLeast {G | Feasible θ G} 145 := by
  refine ⟨attain (d:=39) (by decide) (by norm_num; linarith [exp_one_gt_d9])
    (by norm_num; linarith),?_⟩
  intro G h
  obtain ⟨d,x,y⟩ := gaps h
  have p := x.trans_le (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg G))
  have l : 26*d < 7*G := by exact_mod_cast (show 26*(d:ℝ) < 7*G by linarith)
  have u : 32*G < 119*d := by
    exact_mod_cast (show 32*(G:ℝ) < 119*d by linarith [Nat.cast_nonneg (α:=ℝ) d])
  exact (farey (by decide) l u).1

end
end Erdos287.Scheme13FirstGroups
