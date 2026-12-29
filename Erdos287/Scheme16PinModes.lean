import Erdos287.Scheme16PinSides

/-! High-frequency separation on the *short* grid, discarding indices
whose dilates have an inadmissible neighbour at the original scale. -/
namespace Erdos287.Scheme16Pin
open Finset Filter Real Scheme15Completion Scheme15Pool
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

def terminal (M₀ d M : ℕ) :=
  (range M).filter fun n => 3*M < 5*n ∧ n ∣ Nat.lcmUpto (cut M) ∧ Quiet M₀ (d*n)

theorem lower_product {M q : ℕ} {c : ℝ} {A B : Finset ℕ} {z : Quad}
    (base : SupplyBox M q c A B) (hz : z ∈ box A B) (ap : 0<M) :
    3*M < 5*prod4 z q := by
  obtain ⟨a,b,c',d⟩ := (show z.1 ∈ A ∧ z.2.1 ∈ B ∧ z.2.2.1 ∈ B ∧ z.2.2.2 ∈ B by
    unfold Scheme15Pool.box at hz; simpa only [mem_product] using hz)
  let X := (M:ℝ)^((1:ℝ)/4)
  have pos : 0<X := by unfold X; positivity
  have v := base.2.2.2.2.1
  have l := (base.2.2.2.1 _ a).1.le
  have b₁ := (v _ b).1.le
  have c₁ := (v _ c').1.le
  have d₁ := (v _ d).1.le
  have h : 3*(M:ℝ) < 5*((q:ℝ)*z.1*z.2.1*z.2.2.1*z.2.2.2) := by
    calc
      _ < 5*(9/10*X*(9/10*X)*(9/10*X)*(9/10*X)) := by
        have e : X^4 = M := four_quarters M
        rw [← e]
        linarith only [show 0<X^4 by positivity]
      _ ≤ _ := by gcongr
  unfold prod4
  exact_mod_cast h

theorem term_reject {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M₀ : ℕ in atTop, ∀ (d₀ M : ℕ), Scale M₀ d₀ M → ∀ (h : ℤ),
    ((badModes M (terminal M₀ d₀ M) h).card:ℝ) ≤ (M:ℝ)^((17:ℝ)/20) →
    ∀ (A B : Finset ℕ) (q : ℕ) (c : ℝ), 0 < q → q ≤ cut M → SupplyBox M q c A B →
      ((rejects A B (fits M h q)).card:ℝ) ≤ ε*M/q := by
  filter_upwards [scale_failures he] with M₀ loss
  intro d₀ M sc h thin A B q c qp limit boxdata
  have mp := sc.pos
  let P := terminal M₀ d₀ M
  have bound : (q:ℝ) ≤ (M:ℝ)^((1:ℝ)/10) :=
    (Nat.cast_le.mpr limit).trans (Nat.floor_le (by positivity))
  have pos : 0 < 9/10*(M:ℝ)^((1:ℝ)/4) := by positivity
  have a (j : ℕ) (hj : j ∈ A) :
      0 < j ∧ (j:ℝ) < (M:ℝ)^((1:ℝ)/4) / q ∧ Even (q*j) := by
    obtain ⟨l,u,e⟩ := boxdata.2.2.2.1 j hj
    exact ⟨Nat.cast_pos.mp (pos_of_mul_pos_right (pos.trans l) (Nat.cast_nonneg _)),u,e⟩
  have b (j : ℕ) (hj : j ∈ B) :
      0 < j ∧ (j:ℝ) < (M:ℝ)^((1:ℝ)/4) := by
    obtain ⟨l,u⟩ := boxdata.2.2.2.2.1 j hj
    exact ⟨Nat.cast_pos.mp (pos.trans l),u⟩
  refine loss d₀ M sc (badModes M P h) q A B thin qp bound a b _ (filter_subset _ _) ?_
  intro z hz
  obtain ⟨mem,fail⟩ := mem_filter.mp hz
  obtain ⟨l,u,d⟩ := boxdata.2.2.2.2.2 z mem
  refine ⟨l,u,?_⟩
  by_cases left : Scheme15Neighbor.huge M₀ (d₀*prod4 z q - 1)
  · exact Or.inl left
  by_cases right : Scheme15Neighbor.huge M₀ (d₀*prod4 z q + 1)
  · exact Or.inr (Or.inl right)
  have member : prod4 z q ∈ P :=
    mem_filter.mpr ⟨mem_range.mpr u,lower_product boxdata mem mp,d,left,right⟩
  exact Or.inr (Or.inr (mem_filter.mpr ⟨member,le_of_not_gt fail⟩))

theorem term_sep :
    ∀ᶠ M₀ : ℕ in atTop, ∀ (d₀ M : ℕ), Scale M₀ d₀ M →
    Separated M (terminal M₀ d₀ M) := by
  obtain ⟨c,hc,sets⟩ := boxes
  obtain ⟨ε,he,small,cheap⟩ := tolerances hc
  filter_upwards [on_scales sets,term_reject he,on_scales (eventually_ge_atTop 1000000000000)]
    with M₀ supply cost size
  intro d₀ M sc h lo hi large
  have ub := supply d₀ M sc
  have mp := size d₀ M sc
  apply quadratic_bound sc.pos
  by_contra! thin
  have hm := sc.pos
  obtain ⟨A,B,base,special⟩ := ub
  have loss := cost d₀ M sc h thin
  have one : 1 ≤ cut M :=
    Nat.le_floor (by
      rw [Nat.cast_one]
      exact one_le_rpow (by exact_mod_cast hm) (by norm_num))
  have initial : ((rejects A B (fits M h 1)).card:ℝ) ≤ ε*M := by
    simpa only [Nat.cast_one,div_one] using loss _ _ _ _ (by decide) one base
  obtain ⟨x,hx,good,paths⟩ := typical hm hc small base initial
  obtain ⟨np,nm⟩ := product_range base hx
  apply impossible np nm good lo hi large
  intro p k prime lim
  obtain ⟨E,T,sub,cond⟩ := special p k prime lim
  have qp := pow_pos prime.pos (k+1)
  obtain ⟨z,hz,hg,a,ha,route⟩ :=
    replacement hm qp hc cheap base paths sub cond (loss _ _ _ _ qp lim cond)
  exact common_dvd mp base hx sub cond hz hg ha route

end
end Erdos287.Scheme16Pin
