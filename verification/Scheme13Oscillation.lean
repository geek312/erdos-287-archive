import verification.Scheme13LogDensity

/-! Ordinary upper and lower densities of the set of possible values.
We use the usual real liminf and limsup. -/
namespace Erdos287.Scheme13Oscillation
open Filter Real Finset Scheme13BandTransfer Scheme13JointDensity Scheme13Fusion
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {P Q : ℕ → Prop} {D ε : ℝ}

def fraction (P : ℕ → Prop) (X : ℕ) := ((occurs P X).card:ℝ)/X
def upper (P : ℕ → Prop) := limsup (fraction P) atTop
def lower (P : ℕ → Prop) := liminf (fraction P) atTop

theorem bounded_below (P : ℕ → Prop) : atTop.IsBoundedUnder (· ≥ ·) (fraction P) :=
  isBoundedUnder_of_eventually_ge (a := (0:ℝ)) (Eventually.of_forall fun n => by
    unfold fraction; positivity)

theorem bounded_above (P : ℕ → Prop) : atTop.IsBoundedUnder (· ≤ ·) (fraction P) := by
  apply isBoundedUnder_of_eventually_le (a := (1:ℝ))
  filter_upwards [eventually_gt_atTop 0] with X hx
  have v : (occurs P X).card ≤ X := by
    simpa [Nat.card_Icc] using (card_le_card (show occurs P X ⊆ Icc 1 X from filter_subset _ _))
  exact (div_le_one (by exact_mod_cast hx : 0 < (X:ℝ))).mpr (by exact_mod_cast v)

theorem from_excluded (p : Lower P D) : upper P ≤ 1-D := by
  by_contra! t
  obtain ⟨z,hz,zu⟩ := exists_between t
  have v : upper P ≤ z := by
    apply limsup_le_of_le (bounded_below P).isCoboundedUnder_le
    filter_upwards [p (z-(1-D)) (by linarith),eventually_gt_atTop 0] with X h hx
    have c : ((occurs P X).card:ℝ) + ((excluded P X).card:ℝ) = X := by
      unfold occurs excluded
      rw [← Nat.cast_add,card_filter_add_card_filter_not,Nat.card_Icc]
      simp
    have xp : 0 < (X:ℝ) := by exact_mod_cast hx
    unfold fraction
    rw [div_le_iff₀ xp]
    linarith only [c,(le_div_iff₀ xp).mp h]
  exact zu.not_ge v

theorem empty_intervals (p : Separate P D) (d : 0 < D) (he : 0 < ε) :
    ∃ᶠ X : ℕ in atTop, fraction P X ≤ ε := by
  obtain ⟨t,ht⟩ := exists_nat_gt (1+1/D)
  have tp : 1 ≤ t := by
    exact_mod_cast (show 1 ≤ (t:ℝ) by linarith [show 0 < 1/D by positivity])
  obtain ⟨L,hL⟩ := exists_nat_gt ((t:ℝ)+t/ε)
  have tl : (t:ℝ) < L := by linarith [show 0 ≤ (t:ℝ)/ε by positivity]
  have lp : 1 ≤ L := tp.trans (by exact_mod_cast tl.le)
  obtain ⟨Z,h⟩ := p t L (by linarith) tl
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,skip⟩ : ∃ n ≥ max (max Z N) 1, ∀ m ≤ L*n, P m → m ≤ t*n := by
    by_cases w : ∃ j ≥ max (max Z N) 1, P j
    · obtain ⟨j,hj,v⟩ := w
      refine ⟨j,hj,fun m hm u => ?_⟩
      by_contra! bad
      exact h j (by omega) m (by exact_mod_cast bad.le) (by exact_mod_cast hm) ⟨v,u⟩
    · refine ⟨max (max Z N) 1,le_rfl,fun m _ u => ?_⟩
      have a := Nat.le_mul_of_pos_left (max (max Z N) 1) tp
      by_contra! b
      exact w ⟨m,a.trans b.le,u⟩
  have a : (occurs P (L*n)).card ≤ t*n := by
    have b : occurs P (L*n) ⊆ Icc 1 (t*n) := by
      intro m hm
      obtain ⟨e,y⟩ := mem_filter.mp hm
      obtain ⟨l,u⟩ := mem_Icc.mp e
      exact mem_Icc.mpr ⟨l,skip _ u y⟩
    simpa [Nat.card_Icc] using card_le_card b
  have np : 0 < n := by omega
  have ll : 0 < L := lp
  refine ⟨L*n,(show N ≤ n by omega).trans (Nat.le_mul_of_pos_left n lp),?_⟩
  unfold fraction
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (by exact_mod_cast a : ((occurs P (L*n)).card:ℝ) ≤ (↑(t*n:ℕ):ℝ))
  push_cast
  have z : (t:ℝ)/ε < L := by linarith [Nat.cast_nonneg (α:=ℝ) t]
  linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp z).le
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem zero (p : Separate P D) (d : 0 < D) : lower P = 0 := by
  apply le_antisymm
  · by_contra! t
    obtain ⟨z,hz,zu⟩ := exists_between t
    exact zu.not_ge (liminf_le_of_frequently_le (empty_intervals p d hz) (bounded_below P))
  · exact le_liminf_of_le (bounded_above P).isCoboundedUnder_ge
      (Eventually.of_forall fun n => by unfold fraction; positivity)

end
end Erdos287.Scheme13Oscillation
