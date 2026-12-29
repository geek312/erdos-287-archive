import Erdos287.Scheme13Pair

/-! Simultaneous trials. The same presieve and normalization work
for all ordered pairs at every sufficiently large sample size. -/
namespace Erdos287.Scheme13TrialAssembly
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer
open Scheme11Grouped Scheme11Box Scheme12AuxRows Scheme12PairCost Scheme12DoubleBox
open Scheme13System Scheme13BasicRows Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments
open Scheme13Pair Scheme12Transfer Scheme11GroupLimits
open scoped Classical
noncomputable section

variable {G m k W : ℕ} {I J C b δ ε : ℝ} {A : Fin G × Fin m → ℕ}
  {f : V (k+2) → ℝ} {s : Span}

theorem select (h : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in stages, ∃ w H, Trial A (win s x.2) b I J C ε w H) :
    Approximation A (win s) b I J C := by
  apply Scheme12Presieve.choose_presieve (B:=1)
  filter_upwards [eventually_gt_atTop 0] with d hd
  refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
  simp only [add_zero]
  obtain ⟨d',h'⟩ := (eventually_curry_iff.mp (h (1/d) (by positivity))).exists
  exact h'

theorem hit_eq (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m) (n : ℕ)
    (g : Fin G) (i : Fin m) :
    (hit A n g i:ℝ) = prime (form (A ∘ e) (e.symm (g,i)) n) := by
  simp [hit,prime,form]

theorem normalize {u : Stage → ℝ} {r I : ℝ} (hr : 0 < r) (_hi : 0 < I)
    (v : Stage → ℝ) (h : Tendsto (fun x => u x/v x) stages (𝓝 (r*J))) (he : 0 < ε) :
    ∀ᶠ x in stages, |u x/(v x*(r*I)) - J/I| ≤ ε := by
  have a := h.div_const (r*I)
  rw [mul_div_mul_left _ _ hr.ne'] at a
  filter_upwards [Metric.tendsto_nhds.mp a ε he] with x hx
  simpa only [Real.dist_eq,div_div] using hx.le

theorem normalize_upper {u : Stage → ℝ} {r I : ℝ} (hr : 0 < r) (hi : 0 < I)
    (v : Stage → ℝ) (h : Upper (fun x => u x/v x) (r*J)) (he : 0 < ε) :
    ∀ᶠ x in stages, u x/(v x*(r*I)) ≤ J/I + ε := by
  obtain ⟨g,lim,bnd⟩ := h
  have a := lim.div_const (r*I)
  rw [mul_div_mul_left _ _ hr.ne'] at a
  filter_upwards [bnd,a.eventually_le_const (lt_add_of_pos_right _ he)] with x hx hx'
  rw [← div_div]
  exact (div_le_div_of_nonneg_right hx (by positivity)).trans hx'

set_option maxHeartbeats 1800000 in
theorem of_positive (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hu : b+2*δ < 1/2)
    (hI : mean (squareTest f) = I) (hi : 0 < I)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (hC : mean (paired f) = C) (s : Span) : Approximation A (win s) b I J C := by
  obtain ⟨W,hw,sys⟩ := presieve_data (A:=A ∘ e) (fun z => hpos (e z)) (hinj.comp e.injective)
  let w := wgt W δ (A ∘ e) f
  let H := fun x => base (k+2) W x * (frac s * I)
  have fr := frac_pos s
  apply select
  intro ε he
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
  have pa : ∀ᶠ x in stages, ∀ g i j, i ≠ j →
      (∑ n ∈ win s x.2, w x n * (hit A n g i:ℝ)*(hit A n g j:ℝ))/H x ≤ 2/b*C/I + ε := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i ≠ j
    · simp_rw [hit_eq A e]
      have h := pair_upper hw sys t hd hb hu s
        (e.symm.injective.ne (show (g,i) ≠ (g,j) by simp [ne]))
      rw [hC] at h
      have hh := normalize_upper fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2,
        w x n * prime (form (A ∘ e) (e.symm (g,i)) n) *
          prime (form (A ∘ e) (e.symm (g,j)) n)) h he
      exact hh.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => False.elim (ne h)
  filter_upwards [ma,si,pa,base_pos (k+2) W] with x mass sing pair hp
  exact ⟨w x,H x,⟨mul_pos hp (mul_pos fr hi),fun n _ => common_nonneg _ _ _ _ _⟩,
    mass,sing,pair⟩

end
end Erdos287.Scheme13TrialAssembly
