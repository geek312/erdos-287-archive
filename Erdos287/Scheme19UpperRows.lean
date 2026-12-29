import Erdos287.Scheme19UpperHeight

namespace Erdos287.Scheme19Upper
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 900000
variable {m D i j k l : ℕ}


/-- A two-row family with independent control of the gap scale D and
translation x. The upper row starts at y=x+1+T(D+m), T=lcm(1,...,m²). -/
theorem ap_upper_explicit (hm : 0 < m) (d : D ≤ 2*m^2) :
    ∃ x : ℕ, 0 < x ∧ x ≤ gapProduct m D ∧
      let A := spacing m
      let B := m*A
      let y := secondStart m D x
      let Z := x+largestGap m D
      0 < A ∧ 0 < B ∧ x < y ∧ Z = y+B*(m-1) ∧
      log Z ≤ ceilingLog m ∧
      ∀ i < m, ∀ j < m, x+A*i < y+B*j ∧ y+B*j ≤ Z ∧
        y+B*j-(x+A*i) = blockGap m D i j ∧ y+B*j-(x+A*i) ∣ x+A*i := by
  obtain ⟨x,xp,ub,dv⟩ := ap_translate_bound m D
  refine ⟨x,xp,ub,?_⟩
  dsimp only
  have tp := ap_spacing_pos m
  refine ⟨tp,Nat.mul_pos hm tp,by unfold secondStart;omega,
    (ap_exact_maximum hm D x).symm,ap_log_site_bound hm d ub,?_⟩
  intro i hi j hj
  have g := ap_gap_formula hi D x j
  have p : 0 < blockGap m D i j := by unfold blockGap;omega
  have top : secondStart m D x + m * spacing m * j ≤ x + largestGap m D := by
    rw [←ap_exact_maximum hm D x]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have e : secondStart m D x + m * spacing m * j - (x+spacing m*i) = blockGap m D i j := by
    omega
  exact ⟨by omega,top,e,by rw [e]; exact dv i hi j hj⟩

/-- At offset 2m², every two cross gaps are within a strict factor 3/2. -/
theorem ap_upper_comparable (hm : 0 < m) :
    ∃ x y A B Z : ℕ, 0 < x ∧ x < y ∧ 0 < A ∧ 0 < B ∧
      Z = y+B*(m-1) ∧ log Z ≤ ceilingLog m ∧
      (∀ i < m, ∀ j < m, x+A*i < y+B*j ∧ y+B*j ≤ Z ∧ y+B*j-(x+A*i) ∣ x+A*i) ∧
      (∀ i < m, ∀ j < m, ∀ k < m, ∀ l < m,
       2*(y+B*j-(x+A*i)) < 3*(y+B*l-(x+A*k))) := by
  obtain ⟨x,xp,_,ap,bp,xy,top,height,h⟩ := ap_upper_explicit hm (D:=2*m^2) le_rfl
  refine ⟨x,_,_,_,_,xp,xy,ap,bp,top,height,?_,?_⟩
  · intro i hi j hj
    obtain ⟨a,b,_,c⟩ := h i hi j hj
    exact ⟨a,b,c⟩
  intro i hi j hj k hk l hl
  rw [(h i hi j hj).2.2.1,(h k hk l hl).2.2.1]
  exact lt_of_le_of_lt (Nat.le_add_right _ _) (ap_window_ratio hi hj hk hl)

theorem ap_upper_asymptotic {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ x y A B Z : ℕ, 0 < x ∧ x < y ∧ 0 < A ∧ 0 < B ∧
      Z = y+B*(m-1) ∧ log Z ≤ (log 4 + ε)*(m:ℝ)^4 ∧
      (∀ i < m, ∀ j < m, x+A*i < y+B*j ∧ y+B*j ≤ Z ∧ y+B*j-(x+A*i) ∣ x+A*i) ∧
      (∀ i < m, ∀ j < m, ∀ k < m, ∀ l < m,
       2*(y+B*j-(x+A*i)) < 3*(y+B*l-(x+A*k))) := by
  filter_upwards [eventually_gt_atTop 0,ap_quartic_limit ep] with m hm bound
  obtain ⟨x,y,A,B,Z,xp,xy,ap,bp,e,z,t⟩ := ap_upper_comparable hm
  exact ⟨x,y,A,B,Z,xp,xy,ap,bp,e,z.trans bound,t⟩

end
end Erdos287.Scheme19Upper
