import verification.Scheme13PaddedSupply
import verification.Scheme13AtThreshold

/-! No multiple-of-G restriction and no constant auxiliary level.
We need large values of α log K as the main level approaches the
target from below. None of these parameters can vary with x. -/
namespace Erdos287.Scheme13VariableLevel
open Filter Real Finset Scheme13Product Scheme13EndpointAssumption
open Scheme13RootControl Scheme13FlexibleSupply Scheme13ParameterLimit
open Scheme13FamilyLimits
noncomputable section
set_option maxHeartbeats 1650000
variable {G d m a K : ℕ} {θ α b c H : ℝ}

def Available (θ : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < θ → ∀ H : ℝ,
    ∃ (K : ℕ) (u α : ℝ), b < u ∧ u ≤ 1 ∧ 0 < α ∧ α ≤ 1 ∧
      H < α*log K ∧ Distribution K u α

theorem of_family (hu : θ ≤ 1) (hp : 0 < α) (ha : α ≤ 1)
    (f : Family θ α) : Available θ := by
  intro b _ hb H
  have t := (Scheme13Supply.growing (show 0 < 2 by decide) 0).const_mul_atTop hp
  obtain ⟨m,v,w⟩ := ((f 2 le_rfl).and_eventually (t.eventually (eventually_gt_atTop H))).exists
  exact ⟨2*m,θ,α,hb,hu,hp,ha,by simpa [breadth] using w,v⟩

def shiftCost (a : ℕ) := log (2*((a:ℝ)+1))

theorem shift_nonneg (a : ℕ) : 0 ≤ shiftCost a :=
  log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) a])

theorem dimension (hg : 0 < G) (hp : 0 < α) (ha : α ≤ 1)
    (hH : 2 ≤ H) (hl : log G + shiftCost a + H < α * log K) :
    ∃ m : ℕ, 0 < m ∧ G*m ≤ K ∧ H < α * log (breadth (G*m) a) := by
  have g : 1 ≤ (G:ℝ) := by exact_mod_cast hg
  have lg := log_nonneg g
  have h0 := shift_nonneg a
  have kp : 0 < K := by
    by_contra! bad
    have eq : K = 0 := by omega
    simp only [eq,Nat.cast_zero,log_zero,mul_zero] at hl
    linarith
  have nk := log_nonneg (show 1 ≤ (K:ℝ) by exact_mod_cast kp)
  have low : log G < log K := by nlinarith
  have kg : G < K := by exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp low
  let m := K/G
  have p : 0 < m := Nat.div_pos kg.le hg
  have ku : K ≤ 2*(G*m) := by
    have u : K < (m+1)*G := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self _)
    nlinarith [Nat.le_mul_of_pos_right G p]
  have l : log K ≤ log (breadth (G*m) a) + shiftCost a := by
    unfold shiftCost
    rw [← log_mul (by unfold breadth; positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    unfold breadth
    rw [show ((↑(G*m) : ℝ) / ((a:ℝ)+1)) * (2*((a:ℝ)+1)) = 2*(↑(G*m) : ℝ) by
      field_simp]
    exact_mod_cast ku
  refine ⟨m,p,Nat.mul_div_le K G,?_⟩
  linarith only [hl,lg,mul_le_mul_of_nonneg_left l hp.le,
    mul_le_of_le_one_left h0 ha]

theorem supply (hd : 0 < d) (hg : 2*d ≤ G) (ht : 2*(d:ℝ) < G*θ)
    (f : Available θ) : ∃ m : ℕ, 0 < m ∧ Supply G d m := by
  obtain ⟨b,δ,μ,β,a,_,bp,dp,db,du,bt,_,da,hm,hβ,gap,ap,pair⟩ :=
    Scheme13FlexibleSupply.choose hd hg ht (show 0 < (1:ℝ) from one_pos) le_rfl
  have hr := retained_pos ap
  let H := μ/(retained a*δ)+2
  have hl : 2 ≤ H := le_add_of_nonneg_left (by positivity)
  obtain ⟨K,u,α,bu,hu,hp,ha,wide,h⟩ := f b bp bt (log G+shiftCost a+H)
  obtain ⟨m,mp,km,good⟩ := dimension (show 0 < G by omega) hp ha hl wide
  obtain ⟨J,hJ⟩ := exists_nat_gt (b/(u-b))
  have j : b ≤ (u-b)*J := by linarith only [(div_lt_iff₀ (sub_pos.mpr bu)).mp hJ]
  have bound : 2 ≤ log (breadth (G*m) a) := by
    by_contra! lt
    linarith only [good,hl,ha,mul_lt_mul_of_pos_left lt hp]
  have hK : 2 ≤ G*m := (show 2 ≤ G by omega).trans (Nat.le_mul_of_pos_right _ mp)
  have hw : 1 < breadth (G*m) a :=
    (log_pos_iff (by unfold breadth; positivity : 0 ≤ breadth (G*m) a)).mp (by linarith)
  have dx := mul_le_of_le_one_right dp.le ha
  have dx0 := mul_pos dp hp
  have dx1 : 2*(δ*α) ≤ α := by nlinarith
  have first : μ < retained a * (δ*α * (log (breadth (G*m) a)-11/10)) := by
    have u₁ : μ/(retained a*δ) < α * (log (breadth (G*m) a)-11/10) := by
      dsimp [H] at good
      linarith
    linarith only [(div_lt_iff₀ (mul_pos hr dp)).mp u₁]
  exact ⟨m,mp,Scheme13PaddedSupply.supply hd hg bp dx0 (dx.trans db) (by linarith)
    bu hu j dx1 ha hm hβ.le gap hK hw
    (product_pass ap hK bound dx0 bp hm hβ first pair) km h⟩

theorem finite (ht : Critical < θ) (hu : θ ≤ 1) (f : Available θ) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨G,d,hd,hg,lo,hi,_⟩ := threshold ht hu one_pos le_rfl
  obtain ⟨m,mp,v⟩ := supply hd hg lo f
  exact Scheme13FlexibleGeometry.finite (by omega) hi mp v

theorem reach_of_available (ht : 0 < θ) (hu : θ ≤ 1) (f : Available θ) :
    Reach (reach θ) := by
  intro c hc cb
  have h : 2/θ < 1+1/c := by
    rw [div_lt_iff₀ ht, add_mul, one_mul, div_mul_eq_mul_div]
    have v := (lt_div_iff₀ (by linarith : 0 < 2-θ)).mp cb
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ hc]
    linarith
  obtain ⟨G,d,hd,hg,lo,hi⟩ := counts ht hu h
  have hl : c*((G-d:ℕ):ℝ) < d := by
    rw [Nat.cast_sub (by omega : d ≤ G)]
    rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_lt_iff_lt_add',lt_div_iff₀ hc] at hi
    linarith
  obtain ⟨m,mp,v⟩ := supply hd hg lo f
  exact Scheme13FlexibleGeometry.equal_at hc hl mp v


end
end Erdos287.Scheme13VariableLevel
