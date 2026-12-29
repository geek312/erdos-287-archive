import Erdos287.Scheme13Bill

/-! A single test and the actual three arithmetic principal forms.
A pair is put first by permuting the very same polynomial. -/
namespace Erdos287.Scheme13SiteBounds
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme9Isolation Scheme11Grouped Scheme12AuxRows Scheme12Relative
open Scheme13Frame Scheme13Growth Scheme13BoxLaw Scheme13Normalizers Scheme13BasicRows
open Scheme13Bill Scheme13Truncation Scheme13FarPresieve Scheme13Double Scheme13System
open Scheme13RelativeBoxes Scheme12FarCDF
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → ℕ} {k J N P x₀ : ℕ} {C h W : ℝ}

def coeffs (ι : Type*) [Fintype ι] [DecidableEq ι] (P N : ℕ) (h W : ℝ) :=
  coefficients (ι:=ι) (bound N) P (tensor (value N h W))

def wgt (A : ι → ℕ) (P N : ℕ) (h W : ℝ) :=
  common A (bound N) P (tensor (value N h W))

def d₀ (ι : Type*) [Fintype ι] [DecidableEq ι] (P N : ℕ) (h W : ℝ) :=
  algebraic (coeffs ι P N h W) ordinaryKernel (bound N) P

def d₁ (P N : ℕ) (h W : ℝ) (i : ι) :=
  algebraic (coeffs ι P N h W) (primeKernel i) (bound N) P

def d₂ (k P N : ℕ) (h W : ℝ) :=
  mainForm (coeffs (Sites (Fin k)) P N h W) none (some none) P (bound N) (radius N)

def modRad (J K : ℕ) := preMod J (precut K+1)

theorem easy_forms (hw : J ≠ 0)
    (f : Frame (Fintype.card ι) (modRad J (Fintype.card ι)) N h W)
    (s : System A (modRad J (Fintype.card ι))) :
    let P := modRad J (Fintype.card ι)
    let a := first P N h W
    let b := second P N h W
    ((1-ε)*b^Fintype.card ι ≤ d₀ ι P N h W ∧ d₀ ι P N h W ≤ (1+ε)*b^Fintype.card ι) ∧
    ∀ i : ι, (1-ε)*(b^(Fintype.card ι-1)*a^2) ≤ d₁ P N h W i := by
  intro P a b
  obtain ⟨r,law,inj⟩ := roots_exist s (bound N)
  obtain ⟨l,u⟩ := models hw f r inj
  have e : ∀ v ∈ support (ι:=ι) (bound N) P, v ∉ support (bound N) P →
      tensor (value N h W) v = 0 := fun _ a b => (b a).elim
  constructor
  · unfold d₀ coeffs
    rw [mass_model le_rfl e r law inj]
    exact l
  intro i
  unfold d₁ coeffs
  rw [single_model le_rfl e r law inj]
  exact u i

omit [DecidableEq ι] in
theorem order_pair (hk : Fintype.card ι = k+2) {i j : ι} (ne : i ≠ j) :
    ∃ e : Sites (Fin k) ≃ ι, e none = i ∧ e (some none) = j := by
  let a : ι ≃ Fin (k+2) := Fintype.equivFinOfCardEq hk
  obtain ⟨e,hi,hj⟩ := Scheme13PairModel.mark (a.injective.ne ne)
  exact ⟨e.trans a.symm,by simp [hi],by simp [hj]⟩

theorem common_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (n : ℕ) :
    wgt A P N h W n = wgt (A ∘ e) P N h W n := by
  unfold wgt common
  congr 1
  apply weight_comp e
  intro r
  exact Equiv.prod_comp e (fun i => value N h W (r i))

omit [DecidableEq ι] in
theorem hard_form (hw : J ≠ 0) (hk : Fintype.card ι = k+2)
    (f : Frame (Fintype.card ι) (modRad J (Fintype.card ι)) N h W)
    (s : System A (modRad J (Fintype.card ι))) :
    let P := modRad J (Fintype.card ι)
    d₂ k P N h W ≤ (1+ε)*(second P N h W ^ k * first P N h W ^ 4 / sieveMass P (radius N)) := by
  rw [hk] at f s ⊢
  let a : ι ≃ Fin (k+2) := Fintype.equivFinOfCardEq hk
  let e := (Scheme13PairModel.canon k).symm.trans a.symm
  have r : radius N ≤ (N:ℝ) := by
    simpa only [radius,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le f.hn.le
      (by norm_num : (9:ℝ)/40 ≤ 1)
  exact pair_limit hw f (system_comp s e) (cuts f.hn).2.2.1 r

theorem mass_sum (f : Frame (Fintype.card ι) P N h W) (s : System A P)
    (g : GRHPrimeDiscrepancyBound C x₀) (hm : log (C+1) ≤ log N/1000) :
    |(∑ n ∈ Scheme5.sampleWindow N, wgt A P N h W n) -
        spanLen N (lengthEnd N) * d₀ ι P N h W / P| ≤
      τ * unitMass (Fintype.card ι) P N h W := by
  rw [mul_div_right_comm]
  exact (mass_error s (coeffs ι P N h W) (bound N) (length_props N).1).trans
    (no_fee f g.1 hm)

theorem single_sum (f : Frame (Fintype.card ι) P N h W) (s : System A P)
    (g : GRHPrimeDiscrepancyBound C x₀) (hm : log (C+1) ≤ log N/1000) (ho : x₀ ≤ N)
    (i : ι) (hs : log (A i) ≤ dy 5263) :
    spanLen N (lengthEnd N) * d₁ P N h W i / P.totient ≤
      (1+τ) * log N * (∑ n ∈ Scheme5.sampleWindow N, wgt A P N h W n * prime (form A i n)) +
      τ * unitMass (Fintype.card ι) P N h W := by
  rw [mul_div_right_comm]
  exact (Scheme13ThetaSum.theta_lower s (priced f g ho (s.slope i) hs)
    (coeffs ι P N h W) (cuts f.hn).2.1 (endpoints f.onset (s.slope i) hs)).trans
      (add_le_add le_rfl (actual_pay f g.1 hm (s.slope i) hs))

theorem pair_sum (hk : Fintype.card ι = k+2) (f : Frame (Fintype.card ι) P N h W) (s : System A P)
    (g : GRHPrimeDiscrepancyBound C x₀) (hm : log (C+1) ≤ log N/1000) (ho : x₀ ≤ N)
    {i j : ι} (ne : i ≠ j) (hs : log (A i) ≤ dy 5263) :
    log N * (∑ n ∈ Scheme5.sampleWindow N, wgt A P N h W n * prime (form A i n) *
        prime (form A j n)) ≤
      spanLen N (lengthEnd N) * d₂ k P N h W / P.totient +
      τ * unitMass (Fintype.card ι) P N h W := by
  obtain ⟨e,hi,hj⟩ := order_pair hk ne
  have hc : Fintype.card (Sites (Fin k)) = Fintype.card ι := Fintype.card_congr e
  have ff : Frame (Fintype.card (Sites (Fin k))) P N h W := hc.symm ▸ f
  have t := system_comp s e
  have a := t.slope none
  have b : log ((A ∘ e) none) ≤ dy 5263 := by simpa only [Function.comp_apply,hi] using hs
  obtain ⟨_,bt,_,br⟩ := cuts f.hn
  have u := (Scheme13ThetaSum.theta_upper t (priced ff g ho a b)
    (coeffs (Sites (Fin k)) P N h W) (by simp : (none : Sites (Fin k)) ≠ some none)
    bt br (Nat.cast_pos.mp (zero_lt_one.trans f.hn))).trans
    (add_le_add le_rfl (actual_pay ff g.1 hm a b))
  rw [hc,← mul_div_right_comm] at u
  refine le_trans (le_of_eq ?_) u
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [common_eq e]
  simp only [wgt,common,coeffs,form,Function.comp_apply,hi,hj]

end
end Erdos287.Scheme13SiteBounds
