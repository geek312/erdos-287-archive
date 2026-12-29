import Erdos287.Scheme13Remainders

/-! The unmarked and one-marked main forms use the very same array of coefficients. -/
namespace Erdos287.Scheme13Models
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer
open Scheme11Grouped Scheme11Box Scheme12AuxRows Scheme12PairCost Scheme12DoubleBox
open Scheme13System Scheme13BasicRows Scheme13Window Scheme13Limits Scheme13Remainders
open scoped Classical
noncomputable section

variable {K W : ℕ} {δ : ℝ} {A : Fin K → ℕ} {f : V K → ℝ}

structure Test (f : V K → ℝ) (δ : ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  symm : ∀ x (e : Equiv.Perm (Fin K)), f (x ∘ e) = f x
  vanishes : ∀ x, δ ≤ ∑ i, x i → f x = 0

theorem Test.simplex (t : Test f δ) (hu : δ ≤ 1) : simplexSupport f :=
  fun x _ hx => t.vanishes x (hu.trans hx.le)

theorem Test.abs (t : Test f δ) (x : V K) : |f x| ≤ 1 :=
  (abs_of_nonneg (t.bounds x).1).trans_le (t.bounds x).2

def valAt (f : V K → ℝ) (x : Stage) (r : Fin K → ℕ) := f (logPoint x.2 r)
def wgt (W : ℕ) (δ : ℝ) (A : Fin K → ℕ) (f : V K → ℝ) (x : Stage) :=
  common A (cut δ x.2) (sieve W x) (valAt f x)
def alg (W : ℕ) (δ : ℝ) (f : V K → ℝ) (D : (Fin K → ℕ) → (Fin K → ℕ) → ℝ)
    (x : Stage) := algebraic (coefficients (cut δ x.2) (sieve W x) (valAt f x)) D
      (cut δ x.2) (sieve W x)

theorem near_zero {u e : Stage → ℝ} (he : Tendsto e stages (𝓝 0))
    (h : ∀ᶠ x in stages, |u x| ≤ e x) : Tendsto u stages (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => abs_nonneg _) h

theorem near_limit {u v e : Stage → ℝ} {a : ℝ} (hv : Tendsto v stages (𝓝 a))
    (he : Tendsto e stages (𝓝 0)) (h : ∀ᶠ x in stages, |u x-v x| ≤ e x) :
    Tendsto u stages (𝓝 a) := by
  have hh := (near_zero (u:=fun x => u x-v x) he h).add hv
  simpa only [sub_add_cancel, zero_add] using hh

theorem ordinary_limit (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) :
    Tendsto (fun x => alg W δ f ordinaryKernel x/(mainLog W x)^K) stages
      (𝓝 (mean (squareTest f))) := by
  obtain ⟨C,_,h⟩ := Scheme11Box.ordinary_model_to_I t.smooth (t.simplex hu)
    zero_le_one (fun x _ => t.abs x)
  refine near_limit tendsto_const_nhds (box_error_limit W K
    (2*(K:ℝ)^2+((K*(K-1)/2:ℕ):ℝ)) C) ?_
  filter_upwards [big_log,large_d ((K:ℝ)^2),dTop.eventually (eventually_gt_atTop 0)]
    with x hn hk hx
  have ht := (cut_bounds hd.le hu hn.le).2
  obtain ⟨r,law,inj⟩ := roots_exist (sys (x.1+1)) x.2
  have hz : ∀ u ∈ support x.2 (sieve W x), u ∉ support (cut δ x.2) (sieve W x) →
      valAt f x u = 0 := fun _ hr hn' => log_support t.vanishes hn hr hn'
  rw [alg,mass_model ht hz r law inj]
  have b := h hw.ne' hx hk hn
  rw [Nat.floor_natCast] at b
  simp only [one_pow,one_mul] at b
  exact b r inj

theorem marked_limit (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (i : Fin K) :
    Tendsto (fun x => alg W δ f (primeKernel i) x/(mainLog W x)^(K+1)) stages
      (𝓝 (mean (fun z => f z * integrate i f z))) := by
  obtain ⟨C,_,h⟩ := Scheme11Box.prime_model_to_J t.smooth (t.simplex hu)
    zero_le_one (fun x _ => t.abs x) i
  refine near_limit tendsto_const_nhds (box_error_limit W (K+1)
    (4*(K:ℝ)*(K-1:ℝ)+(K+1:ℝ)^2) C) ?_
  filter_upwards [big_log,large_d (2*(K:ℝ)*(K-1:ℝ)),dTop.eventually (eventually_gt_atTop 0)]
    with x hn hk hx
  have ht := (cut_bounds hd.le hu hn.le).2
  obtain ⟨r,law,inj⟩ := roots_exist (sys (x.1+1)) x.2
  have hz : ∀ u ∈ support x.2 (sieve W x), u ∉ support (cut δ x.2) (sieve W x) →
      valAt f x u = 0 := fun _ hr hn' => log_support t.vanishes hn hr hn'
  rw [alg,single_model ht hz r law inj]
  have b := h hw.ne' hx hk hn
  rw [Nat.floor_natCast] at b
  simp only [one_pow,one_mul] at b
  exact b r inj

end
end Erdos287.Scheme13Models
