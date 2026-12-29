import Erdos287.Scheme13TrialAssembly
import Erdos287.Scheme18SparseDegree

namespace Erdos287.Scheme19Sparse
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer
open Scheme11Grouped Scheme11Box Scheme12AuxRows Scheme12PairCost Scheme12DoubleBox
open Scheme13System Scheme13BasicRows Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments
open Scheme13Pair Scheme12Transfer Scheme11GroupLimits
open Scheme13TrialAssembly Scheme18Sparse Scheme11Product
open scoped Classical
noncomputable section

variable {G m k W : ℕ} {I J C b δ ε : ℝ} {A : Fin G × Fin m → ℕ}
  {f : V (k+2) → ℝ} {s : Span}


set_option maxHeartbeats 2000000

theorem cross_hits (A : Fin G × Fin m → ℕ) (T : Finset ℕ) (w : ℕ → ℝ)
    (u v : Fin G × Fin m) :
    score A T w (u,v) = ∑ n ∈ T, w n * (hit A n u.1 u.2:ℝ) * (hit A n v.1 v.2:ℝ) := by
  rw [score,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h : Nat.Prime (A u*n+1) <;> by_cases h' : Nat.Prime (A v*n+1) <;>
    simp [hit,primePair,h,h']

/-- The auxiliary square controls every pair of distinct sites on the
same weights. The older Trial predicate alone only records within-row pairs. -/
theorem actual_cross_stage (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hu : b+2*δ < 1/2)
    (hI : mean (squareTest f) = I) (hi : 0 < I)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (hC : mean (paired f) = C) (s : Span) (he : 0 < ε) :
    ∀ᶠ x in stages, ∃ w H, Trial A (win s x.2) b I J C ε w H ∧
      ∀ u v, u ≠ v → score A (win s x.2) w (u,v)/H ≤ 2/b*C/I+ε := by
  obtain ⟨W,hw,sys⟩ := presieve_data (A:=A ∘ e) (fun z => hpos (e z)) (hinj.comp e.injective)
  let w := wgt W δ (A ∘ e) f
  let H := fun x => base (k+2) W x * (frac s * I)
  have fr := frac_pos s
  have ma : ∀ᶠ x in stages, |(∑ n ∈ win s x.2, w x n)/H x - 1| ≤ ε := by
    have h := mass_convergence hw sys t hd (by linarith) s
    rw [hI] at h
    have r := normalize fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2, w x n) h he
    rw [div_self hi.ne'] at r
    exact r
  have si : ∀ᶠ x in stages, ∀ g i,
      |(∑ n ∈ win s x.2, w x n * (hit A n g i:ℝ))/H x - J/I| ≤ ε := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => ?_
    simp_rw [hit_eq A e]
    have h := single_convergence hw sys t hd (by linarith) s (e.symm (g,i))
    rw [hJ] at h
    exact normalize fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2,
      w x n * prime (form (A ∘ e) (e.symm (g,i)) n)) h he

  have pa : ∀ᶠ x in stages, ∀ u v, u ≠ v →
      score A (win s x.2) (w x) (u,v)/H x ≤ 2/b*C/I+ε := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases ne : u ≠ v
    · simp_rw [cross_hits,hit_eq A e,Prod.mk.eta]
      have h := pair_upper hw sys t hd hb hu s (e.symm.injective.ne ne)
      rw [hC] at h
      have hh := normalize_upper fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2,
        w x n * prime (form (A ∘ e) (e.symm u) n) *
          prime (form (A ∘ e) (e.symm v) n)) h he
      exact hh.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => False.elim (ne h)
  filter_upwards [ma,si,pa,base_pos (k+2) W] with x mass sing pair hp
  refine ⟨w x,H x,⟨⟨mul_pos hp (mul_pos fr hi),fun n _ => common_nonneg _ _ _ _ _⟩,
    mass,sing,?_⟩,pair⟩
  intro g i j ne
  have h := pair (g,i) (g,j) (by simp [ne])
  rw [cross_hits] at h
  exact h

variable {D μ β : ℝ}

theorem cap_normalize {T : Finset ℕ} {w : ℕ → ℝ} {H : ℝ}
    (dn : 0 ≤ D) (trial : Trial A T b I J C ε w H)
    (pair : ∀ u v, u ≠ v → score A T w (u,v)/H ≤ 2/b*C/I+ε)
    (small : ε*(1+D/(m:ℝ)^2) ≤ D/(m:ℝ)^2-2/b*C/I) :
    ∀ d E, CorrCap d E A T w D := by
  intro d E z hz
  have h := (mem_filter.mp (Finset.mem_sdiff.mp hz).1).2.1
  have ne : z.1 ≠ z.2 := fun a => h.ne (congrArg (fun v : Fin G × Fin m => v.1.val) a)
  have eq := pair z.1 z.2 ne
  have h1 := (abs_le.mp trial.2.1).1
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D/(m:ℝ)^2 by positivity)
  have r : score A T w z/H ≤ D/(m:ℝ)^2*((∑ n ∈ T, w n)/H) := by
    change score A T w z/H ≤ _ at eq
    linarith only [eq,h2,small]
  rw [←mul_div_assoc,div_le_div_iff_of_pos_right trial.1.1] at r
  rwa [div_mul_eq_mul_div] at r

end
end Erdos287.Scheme19Sparse
