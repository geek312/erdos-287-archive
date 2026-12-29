import Erdos287.Scheme8
import Erdos287.Scheme7Variance

/-!
# Single-class dispersion, a critical four-factor box, and finite reduction

The elementary obstruction concerns the proposed monomials, not all
dispersion arguments. The feasible column explicitly retains 7/32. Neither
column infers a spectral theorem or a numerical onset from GRH.
-/
namespace Erdos287.Scheme9Eleven
open Finset Scheme7 Scheme8
noncomputable section

/-- The common outer residue disappears from the determinant. -/
theorem cancel_auxiliary {d χ h₁ h₂ r₁ r₂ y₁ y₂ : ℤ}
    (a : h₁ = χ*r₁ + d*y₁) (b : h₂ = χ*r₂ + d*y₂) :
    h₁*r₂ - h₂*r₁ = d*(y₁*r₂ - y₂*r₁) := by
  rw [a,b]; ring

/-- If z is inverse to d*b, then d*z is inverse to b, and the outer
phase is independent of the chosen r after clearing denominators. -/
theorem separate_phase {d b z c r h χ y A : ℤ}
    (inv : c*r ∣ d*b*z - 1) (cls : h = χ*r + d*y) :
    (c ∣ d*b*z - 1) ∧ (c*r ∣ b*(d*z)-1) ∧
    A*h*z = A*χ*z*r + A*y*(d*z) := by
  refine ⟨dvd_trans (dvd_mul_right _ _) inv,?_,?_⟩
  · rwa [show b*(d*z)-1=d*b*z-1 by ring]
  · rw [cls]; ring

/-- The first four (Möbius) indices have exponent zero. -/
def criticalWeight (i : Fin 8) : ℝ :=
  if i.val < 4 then 0 else if i.val = 7 then 1/11 else 10/33

theorem critical_simplex :
    (∑ i, criticalWeight i) = 1 ∧ (∀ i : Fin 8, 0 ≤ criticalWeight i) ∧
    (∀ i : Fin 8, i.val < 4 → criticalWeight i ≤ 26/100) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Fin.sum_univ_succ, criticalWeight]
  · intro i; unfold criticalWeight; split_ifs <;> norm_num
  · intro i hi; norm_num [criticalWeight,hi]

theorem subproduct_gap (T : Finset (Fin 8)) :
    (∑ i ∈ T, criticalWeight i) ≤ 1/11 ∨ 10/33 ≤ ∑ i ∈ T, criticalWeight i := by
  by_cases h : ∃ i ∈ T, 10/33 ≤ criticalWeight i
  · obtain ⟨i,hi,he⟩ := h
    exact Or.inr (he.trans (single_le_sum (f := criticalWeight)
      (fun j _ => critical_simplex.2.1 j) hi))
  left
  push Not at h
  calc
    _ ≤ ∑ i ∈ T, if i = (7 : Fin 8) then (1:ℝ)/11 else 0 := by
      refine sum_le_sum fun i hi => ?_
      have hc := h i hi
      by_cases he : i = (7 : Fin 8)
      · subst i; norm_num [criticalWeight]
      have hn : i.val ≠ 7 := fun e => he (Fin.ext e)
      simp only [if_neg he, criticalWeight, if_neg hn] at hc ⊢
      split_ifs at hc ⊢ <;> linarith
    _ ≤ _ := by
      rw [sum_ite_eq']
      split <;> norm_num

/-- Even the hypothetical exponent 1/4 cannot make this Type I range
negative. The first inequality is the third monomial of Note III. -/
theorem critical_long {ξ ρ s : ℝ} (level : 6/11 < ξ) (rs : ρ+s=ξ)
    (i : Fin 8) (diag : s ≤ criticalWeight i) :
    0 < 3*ρ+2*s-1-criticalWeight i ∧
    0 < 4*ρ+s-1-criticalWeight i+(1/4)*(2*s-2*ρ) := by
  have hi : criticalWeight i ≤ 10/33 := by
    unfold criticalWeight; split_ifs <;> norm_num
  constructor <;> linarith

/-- The unconditional two-smooth completion test of Scheme 7 cannot
treat the same box either, even at auxiliary exponent zero. -/
theorem critical_completion {ξ : ℝ} (level : 6/11 < ξ) (i j : Fin 8) :
    0 < 3*ξ/2 - (criticalWeight i + criticalWeight j) := by
  have bound (k : Fin 8) : criticalWeight k ≤ 10/33 := by
    unfold criticalWeight; split_ifs <;> norm_num
  linarith [bound i, bound j]

/-- For any allocation with s≤ν, the natural Type II diagonal or the
first spectral term fails. No choice of the upper strip edge is needed. -/
theorem critical_short {ξ ρ s h ν : ℝ} (level : 6/11 < ξ) (rs : ρ+s=ξ)
    (T : Finset (Fin 8)) (prod : ν = ∑ i ∈ T, criticalWeight i)
    (split : s ≤ ν) (cut : 2*ρ+s-1+ν ≤ h) :
    0 < 2*(ν-s)+h-ν ∨ 0 < (ν-s)+ν/2+h-ρ := by
  rcases subproduct_gap T with small | large
  · left; linarith
  · right; linarith

/-- Dual certificate for the two endpoint tests at q-exponent zero. -/
theorem no_quarter_strip {B σ i j : ℝ} (level : 6/11 < B) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    ¬ ((7/2)*B-3*σ-1+2*i < 0 ∧ 2*B+3*σ-2+3*j < 0) := by
  rintro ⟨a,b⟩; linarith

def capacity : ℝ := 5455/10000
def alpha : ℝ := 261/1000000
def delta : ℝ := 1304/10000000
def gapI : ℝ := 523/1000000
def gapII : ℝ := 262/1000000
def threshold (ξ : ℝ) : ℝ := 3024766/10000000 + (ξ-capacity)/3

theorem parameter_slack :
    6/11 < (54549:ℝ)/100000 ∧ (54549:ℝ)/100000 < capacity ∧
    2*delta < alpha ∧ 2*alpha < gapI ∧ alpha < gapII := by
  norm_num [capacity,alpha,delta,gapI,gapII]

/-- LP upper bound for the refined column at the fixed dyadic capacity. -/
theorem refined_supremum_bound {A d i j p : ℝ}
    (aux : 2*d < A) (small : 2*A < i) (var : A < j)
    (long : 48*A+57*capacity-50*p-16+34*i < 0)
    (short : 3*A+2*capacity-2+3*p+3*j < 0) :
    d < 113/864000 := by
  unfold capacity at *
  linarith

theorem regroup {ι : Type*} {s : Finset ι} {w : ι → ℝ} {smooth : ι → Prop}
    {ξ : ℝ} (lo : 1/2-gapI ≤ ξ) (hi : ξ ≤ capacity)
    (nn : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (mu : ∀ i ∈ s, ¬smooth i → w i ≤ 26/100) :
    BoxI s w smooth (threshold ξ) ∨ BoxII s w (1-3*threshold ξ) (29/100) := by
  have ht : 26/100 < threshold ξ ∧ threshold ξ < 1/3 ∧
      2*(1-3*threshold ξ) ≤ 29/100 := by
    unfold threshold capacity gapI at *
    refine ⟨?_,?_,?_⟩ <;> linarith
  exact hb4_partition_strictMu (by linarith [ht.1]) ht.2.1 (by norm_num) ht.2.2
    nn total (fun i hi hn => (mu i hi hn).trans_lt ht.1)

/-- Both coefficient-norm branches. The refined spectral term explicitly
uses 7/32. The other hypotheses are ideal logarithmic length inequalities. -/
theorem refined_long {θ ξ ρ s m γ : ℝ}
    (Q : θ ≤ alpha) (lo : 1/2-gapI ≤ ξ) (hi : ξ ≤ capacity)
    (a : ξ-threshold ξ+gapI ≤ ρ) (b : ρ ≤ capacity-threshold ξ+gapI)
    (rs : s=ξ-ρ) (long : threshold ξ ≤ m) (cut : m ≤ θ+ξ)
    (branch : γ = 3 ∨ (γ = 4 ∧ ξ ≤ m)) :
    1/5 < ρ ∧ 1/5 < s ∧ θ+s-m ≤ -1/1000000 ∧ 2*θ+s-m ≤ -1/1000000 ∧
    s+m-1 ≤ -1/1000000 ∧ γ*θ+4*ρ+2*s-2 ≤ -1/1000000 ∧
    γ*θ+4*ρ+s-1-m ≤ -1/1000000 ∧
    γ*θ+4*ρ+s-1-m+(7/32)*(2*s-2*ρ) ≤ -1/1000000 ∧
    γ*θ+2*ρ+s-3*m ≤ -1/1000000 := by
  unfold threshold capacity gapI alpha at *
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try linarith
  rcases branch with rfl | ⟨rfl,h⟩ <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem refined_short {θ ξ ρ s ν h : ℝ}
    (Q : θ ≤ alpha) (lo : 1/2-gapI ≤ ξ) (hi : ξ ≤ capacity)
    (v : 1-3*threshold ξ ≤ ν) (V : ν ≤ 29/100)
    (a : ξ-ν+gapII ≤ ρ) (b : ρ ≤ capacity-ν+gapII)
    (rs : s=ξ-ρ) (cut : h ≤ max 0 (θ+2*ρ+s-1+ν)) :
    1/5 < ρ ∧ 9/100 < s ∧ θ+s-ν ≤ -1/1000000 ∧
    θ+ξ+ν-1 ≤ -1/1000000 ∧ θ+2*s+ν-1 ≤ -1/1000000 ∧
    2*(θ+ξ)+ν-2 ≤ -1/1000000 ∧ 1/128-ν/8 ≤ -1/1000000 ∧
    h-s ≤ -1/1000000 ∧ 2*θ+2*(ν-s)+h-ν ≤ -1/1000000 ∧
    5*θ+(ν-s)+ν/2+h-ρ ≤ -1/1000000 ∧
    9*θ/2+(ν-s)+h-ρ/2 ≤ -1/1000000 := by
  unfold threshold capacity gapI gapII alpha at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try linarith
  rcases le_max_iff.mp cut with cut | cut <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- The input fixes the actual family of rows. In particular one cannot
witness a bound by supplying an empty collection of twists. -/
structure VarianceRows where
  S : Finset ℕ
  q : ℕ → ℕ
  f : ∀ i, (ZMod (q i + 1))ˣ → ℂ
  g : ∀ i, (ZMod (q i + 1))ˣ → ℂ
  w : ℕ → ℝ
  T : ℝ
  V : ℝ
  B : ℝ
  saving : 1 < T
  weight : ∀ i ∈ S, 0 ≤ w i
  mass_pos : 0 < ∑ i ∈ S, w i
  mass : (∑ i ∈ S, w i)*T^2 ≤ V
  size : B^2 ≤ V*T

def VarianceRows.Twists (r : VarianceRows) : Prop :=
  ∀ i ∈ r.S, ShortTwistBounds (r.f i) (r.g i) r.B

def VarianceRows.cost (r : VarianceRows) : ℝ :=
  ∑ i ∈ r.S, r.w i * ‖centeredVariance (r.f i) (r.g i)‖

theorem variance_cost_le (r : VarianceRows) (tw : r.Twists) :
    r.cost ≤ r.V^2/r.T := by
  have hv := (mul_nonneg r.mass_pos.le (sq_nonneg r.T)).trans r.mass
  exact weighted_variance_le r.S (fun i => r.q i + 1) r.f r.g r.w
    (zero_lt_one.trans r.saving) hv r.weight r.mass tw r.size

variable {m : ℕ}

/-- The mass and first moment, as well as the savings on all other error
terms, still have to be supplied for an actual prime weight. -/
def ChargedSites (F : ElevenArray m) (N₀ : ℕ)
    (rows : ℕ → Fin 11 → Fin m → Fin m → VarianceRows) : Prop :=
  ∀ N ≥ N₀, ∃ (w : ℕ → ℝ) (H p : ℝ),
    let T := elevenWindow N
    (∀ n ∈ T, 0 ≤ w n) ∧ 0 < H ∧ 0 < p ∧ 76000 ≤ 11*(m:ℝ)*p ∧
    999999/1000000 * H ≤ ∑ n ∈ T, w n ∧ (∑ n ∈ T, w n) ≤ 1000001/1000000 * H ∧
    (∀ g i, 999999/1000000*p*H ≤ ∑ n ∈ T, w n * (hit F n g i : ℝ)) ∧
    (∀ g i j, i ≠ j →
      let r := rows N g i j
      (∑ n ∈ T, w n * (hit F n g i : ℝ) * (hit F n g j : ℝ)) ≤
       1000001/1000000*(366644/100000)*p^2*H - r.V^2/r.T + r.cost)

variable {rows : ℕ → Fin 11 → Fin m → Fin m → VarianceRows}

theorem supply_of_charged {F : ElevenArray m} {N₀ : ℕ}
    (h : ChargedSites F N₀ rows)
    (tw : ∀ N ≥ N₀, ∀ g i j, i ≠ j → (rows N g i j).Twists) :
    SieveSupply F N₀ := by
  intro N hn
  obtain ⟨w,H,p,hw,hH,hp,size,lo,hi,single,pair⟩ := h N hn
  refine ⟨w,H,p,hw,hH,hp,size,lo,hi,single,?_⟩
  intro g i j ne
  have a := pair g i j ne
  dsimp only at a
  linarith only [a, variance_cost_le _ (tw N hn g i j ne)]

/-- The implication from GRH to the particular twists, the remaining
site estimates and the integer onset are separate required inputs. -/
theorem decision_of_charged {F : ElevenArray m} {N₀ : ℕ}
    (grh : DirichletGRH) (h : ChargedSites F N₀ rows)
    (bridge : DirichletGRH → ∀ N ≥ N₀, ∀ g i j, i ≠ j → (rows N g i j).Twists) :
    noExceptionalBelow (M11 F N₀) = true ↔ ∀ M, ¬ ExceptionalMax M :=
  decide_below_cutoff F (supply_of_charged h (bridge grh))

end
end Erdos287.Scheme9Eleven

