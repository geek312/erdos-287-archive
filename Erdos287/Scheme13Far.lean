import Erdos287.Scheme13Near

/-! Five rows in two clusters. Finite bins make the onset uniform
throughout every prescribed compact interval of ratios. -/
namespace Erdos287.Scheme13Far
open Filter Real Finset Scheme13Spacing Scheme13Omission Scheme13Near
noncomputable section

def point (j : ℕ) (g : Fin 5) :=
  if g.val ≤ 2 then 101*g.val else j+101*g.val-99

def apart (g h : Fin 5) := g.val ≤ 2 ∧ 2 < h.val

theorem point_gap {j : ℕ} (hj : 200 ≤ j) {g h : Fin 5} (gh : g.val < h.val) :
    (apart g h ∧ j+2 ≤ point j h - point j g ∧ point j h - point j g ≤ j+305) ∨
    (¬apart g h ∧ 101 ≤ point j h - point j g ∧ point j h - point j g ≤ 202) := by
  unfold point apart; split_ifs <;> omega

theorem five_bin {j : ℕ} (hj : 200 ≤ j) :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, X ≤ Y → (j:ℝ)*X ≤ 100*Y → 100*(Y:ℝ) ≤ (j+1:ℝ)*X →
      ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  classical
  have jp : (200:ℝ) ≤ j := by exact_mod_cast hj
  have jpos : 0 < (j:ℝ) := by linarith
  have ep := exp_pos 1
  have bound : (j:ℝ)+305 < exp 1 * j := by
    linarith [mul_lt_mul_of_pos_right exp_one_gt_d9 jpos]
  let p : Plan 5 1 := {
    c := fun g => point j g / (100:ℝ)
    nn := fun _ => by positivity
    mono := by
      intro g h e
      have : point j g < point j h := by
        rcases point_gap hj (g:=g) (h:=h) e with s|s <;> omega
      exact div_lt_div_of_pos_right (by exact_mod_cast this) (by norm_num)
    lower := fun g h => if apart g h then 100/(exp 1*j) else 1/exp 1
    upper := fun g h => if apart g h then 100/(j+1:ℝ) else 1
    fits := by
      intro g h e
      rcases point_gap hj e.1 with ⟨a,b,c⟩|⟨a,b,c⟩
      · rw [if_pos a,if_pos a]
        have u : (point j h:ℝ) ≤ (point j g:ℝ)+((j:ℝ)+305) := by
          exact_mod_cast (show point j h ≤ point j g + (j+305) by omega)
        have l : (point j g:ℝ)+((j:ℝ)+2) ≤ point j h := by
          exact_mod_cast (show point j g+(j+2) ≤ point j h by omega)
        refine ⟨by positivity,by positivity,?_,?_⟩ <;> field_simp <;> linarith
      · rw [if_neg a,if_neg a]
        have u : (point j h:ℝ) ≤ (point j g:ℝ)+202 := by
          exact_mod_cast (show point j h ≤ point j g+202 by omega)
        have l : (point j g:ℝ)+101 ≤ point j h := by
          exact_mod_cast (show point j g+101 ≤ point j h by omega)
        refine ⟨by positivity,by positivity,?_,?_⟩ <;> field_simp <;> linarith [exp_one_gt_d9] }
  filter_upwards [force (by decide) (by decide) p] with Y hy X le lo hi ex
  obtain ⟨g,h,_,z,l,u,miss⟩ := hy
  dsimp only [p] at l u
  by_cases a : apart g h
  · rw [if_pos a] at l u
    refine rule_out miss le (le_trans ?_ l.le) (lt_of_lt_of_le u ?_) ex.1
    · field_simp
      linarith
    · field_simp
      linarith
  · rw [if_neg a] at l u
    rw [one_mul] at u
    exact rule_out miss le_rfl (le_trans (by rw [one_div,div_eq_mul_inv,mul_comm]) l.le) u ex.2

theorem far (R : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 2*(X:ℝ) ≤ Y → (Y:ℝ) ≤ R*X →
      ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  let J := ⌊100*R⌋₊
  have h : ∀ᶠ Y : ℕ in atTop, ∀ j : Fin (J+1), 200 ≤ j.val →
      ∀ X : ℕ, X ≤ Y → (j.val:ℝ)*X ≤ 100*Y → 100*(Y:ℝ) ≤ (j.val+1:ℝ)*X →
      ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : 200 ≤ j.val
    · exact (five_bin hj).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (hj h)
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop Z,eventually_gt_atTop 0] with X hx hx' Y lo hi
  have xp : 0 < (X:ℝ) := by positivity
  have le : X ≤ Y := by exact_mod_cast (show (X:ℝ) ≤ Y by linarith)
  let r := 100*(Y:ℝ)/X
  have r₀ : 200 ≤ r := (le_div_iff₀ xp).mpr (by linarith)
  have r₁ : r ≤ 100*R := (div_le_iff₀ xp).mpr (by linarith)
  let j : Fin (J+1) := ⟨⌊r⌋₊,Nat.lt_succ_of_le (Nat.floor_mono r₁)⟩
  have mj : 200 ≤ j.val := Nat.le_floor (by norm_num; exact r₀)
  exact hZ Y (hx.trans le) j mj X le ((le_div_iff₀ xp).mp
    (Nat.floor_le (by linarith : 0 ≤ r))) ((div_le_iff₀ xp).mp (Nat.lt_floor_add_one r).le)

end
end Erdos287.Scheme13Far
