import Erdos287.Scheme7Construction
import Erdos287.GroupedMoments
import Erdos287.Scheme11GroupedSieve

/-!
# A 26-group array from the edge-only construction

Every joined length is between 7 and 19. The absolute site tolerance
Δ/10000 implies the relative error required by the integer window
lemma. This uses only divisibility on joined edges.
-/

namespace Erdos287.Scheme11TwentySix
open Scheme5 Scheme7 Erdos287GapTheory.AffineSieve
noncomputable section

private theorem spacing_bound {a Δ q : ℕ} (ha : 1 ≤ a)
    (h : |(q:ℝ)-(a:ℝ)*Δ| < 1/10000*Δ) :
    9999*(a*Δ) ≤ 10000*q ∧ 10000*q ≤ 10001*(a*Δ) := by
  have dh : Δ ≤ a*Δ := Nat.le_mul_of_pos_left _ ha
  have x : (Δ:ℝ) ≤ a*Δ := by exact_mod_cast dh
  have e := abs_lt.mp h
  constructor
  · exact_mod_cast (show 9999*((a:ℝ)*Δ) ≤ 10000*q by linarith)
  · exact_mod_cast (show 10000*(q:ℝ) ≤ 10001*((a:ℝ)*Δ) by linarith)

theorem exists_array (m : ℕ) :
    ∃ F : GroupedConstellation 26 7 m,
      (∀ g, StrictMono (F.site g)) ∧
      (∀ g h : Fin 26, g.val < h.val → ∀ i j, F.site g i < F.site h j) ∧
      F.U ≤ siteBound 26 m (profileHeight 26) 10000 ^ (26*m) := by
  obtain ⟨x,Δ,U,geo,sb,up,ub,dvd⟩ := exists_edge_only 26 7 m 10000
    (ε:=1/10000) (by norm_num) (by norm_num)
  let D := siteBound 26 m (profileHeight 26) 10000 + 1
  have step (g h : Fin 26) (gh : g.val < h.val) (e : ValidDiff 26 7 g h)
      (i j : Fin m) :
      let q := x h j - x g i
      q ∣ x g i ∧ 9999*((h.val-g.val)*Δ) ≤ 10000*q ∧ 10000*q ≤ 10001*((h.val-g.val)*Δ) := by
    obtain ⟨div,est⟩ := geo.edge g h gh e i j
    exact ⟨div,spacing_bound (by omega) est⟩
  exact ⟨⟨x,Δ,U,D,geo.step_pos,up,Nat.succ_pos _,
      fun g i => ⟨geo.site_pos g i,(sb g i).trans (Nat.le_succ _)⟩,dvd,step⟩,
    geo.within,geo.between,ub⟩

def array (m : ℕ) : GroupedConstellation 26 7 m := (exists_array m).choose

def slopes (m : ℕ) (z : Fin 26 × Fin m) := (array m).slope z.1 z.2

theorem scale_bound (m : ℕ) :
    (array m).U ≤ siteBound 26 m (profileHeight 26) 10000 ^ (26*m) :=
  (exists_array m).choose_spec.2.2

theorem slopes_pos (m : ℕ) (z : Fin 26 × Fin m) : 0 < slopes m z :=
  Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (array m).scale_pos
    (Nat.mul_pos (by decide) (array m).step_pos)) ((array m).site_dvd z.1 z.2))
    ((array m).site_bound z.1 z.2).1

theorem slopes_injective (m : ℕ) : Function.Injective (slopes m) := by
  let F := array m
  have within : ∀ g, StrictMono (F.site g) := (exists_array m).choose_spec.1
  have between : ∀ g h : Fin 26, g.val < h.val → ∀ i j, F.site g i < F.site h j :=
    (exists_array m).choose_spec.2.1
  rintro ⟨g,i⟩ ⟨h,j⟩ eq
  have left : F.site g i * slopes m (g,i) = F.U * (7 * F.Δ) :=
    Nat.mul_div_cancel' (F.site_dvd g i)
  have right : F.site h j * slopes m (h,j) = F.U * (7 * F.Δ) :=
    Nat.mul_div_cancel' (F.site_dvd h j)
  rw [eq] at left
  have E := Nat.eq_of_mul_eq_mul_right (slopes_pos m (h,j)) (left.trans right.symm)
  rcases lt_trichotomy g.val h.val with lt | same | gt
  · exact (ne_of_lt (between g h lt i j) E).elim
  · cases Fin.ext same
    rw [(within g).injective E]
  · exact (ne_of_lt (between h g gt j i) E.symm).elim

def presieveBase (m : ℕ) := Nat.factorial ((array m).U * (7 * (array m).Δ))

theorem system (m d : ℕ) :
    Scheme11Grouped.System (slopes m) (preMod (presieveBase m) d) := by
  have hi (x) : slopes m x ≤ (array m).U * (7 * (array m).Δ) := Nat.div_le_self _ _
  apply Scheme11Grouped.from_preMod (Nat.factorial_pos _) (slopes_pos m) (slopes_injective m)
  · intro x
    exact Nat.dvd_factorial (slopes_pos m x) (hi x)
  · intro x y h
    exact Nat.dvd_factorial (Nat.sub_pos_of_lt h) ((Nat.sub_le ..).trans (hi x))

variable {m N₀ : ℕ} {μ β : ℝ}

def Supply (F : GroupedConstellation 26 7 m) (N₀ : ℕ) (μ β : ℝ) : Prop :=
  ∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ sampleWindow N, 0 ≤ w n) ∧
    ControlledMoments μ β (sampleWindow N) w (primeCounts F)

theorem surplus (hμ : 0 < μ) (margin : 7*26+7*β*μ < 26*μ)
    (s : Supply (array m) N₀ μ β) : GroupedMomentSupply (array m) N₀ := by
  intro N hn
  obtain ⟨w,hw,hc⟩ := s N hn
  exact ⟨w,hw,moment_surplus_of_controlled (by decide) hμ (by push_cast; exact margin) hc⟩

theorem exclude_large (hμ : 0 < μ) (margin : 7*26+7*β*μ < 26*μ)
    (s : Supply (array m) N₀ μ β) {M : ℕ} (large : groupedCutoff (array m) N₀ ≤ M) :
    ¬ ExceptionalMax M :=
  not_exceptionalMax_ge_of_grouped_supply _ (by decide) (by decide) (by decide)
    (surplus hμ margin s) large

theorem finite_of_moments (hμ : 0 < μ) (margin : 7*26+7*β*μ < 26*μ)
    (s : Supply (array m) N₀ μ β) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite_of_grouped_moments_26 _ (surplus hμ margin s)

end
end Erdos287.Scheme11TwentySix
