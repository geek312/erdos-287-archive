import Erdos287.Scheme13Moments

/-! Any two ordered distinct sites can be placed first. The common weight is
unchanged, including its truncation and its logarithmic base. -/
namespace Erdos287.Scheme13PairModel
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer
open Scheme11Grouped Scheme11Box Scheme12AuxRows Scheme12PairCost Scheme12DoubleBox
open Scheme13System Scheme13BasicRows Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section

variable {k W : ℕ} {δ b : ℝ} {f : V (k+2) → ℝ}

def canon (k : ℕ) : Fin (k+2) ≃ Sites (Fin k) :=
  (finSuccEquiv _).trans (Equiv.optionCongr (finSuccEquiv _))

theorem canon_unpack (r : Sites (Fin k) → ℕ) : unpack r = r ∘ canon k := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;>
    simp only [unpack,front,canon,Fin.cons_zero,Fin.cons_succ,Function.comp_apply,
      Equiv.trans_apply,finSuccEquiv_succ,finSuccEquiv_zero] <;> rfl

theorem mark {i j : Fin (k+2)} (hne : i ≠ j) :
    ∃ e : Sites (Fin k) ≃ Fin (k+2), e none = i ∧ e (some none) = j := by
  let u := (canon k).symm
  let v := u.trans (Equiv.swap (u none) i)
  have hv : v none = i := by simp [v]
  have ne : i ≠ v (some none) := hv ▸ v.injective.ne (by simp)
  exact ⟨v.trans (Equiv.swap (v (some none)) j),
    by simp only [Equiv.trans_apply,hv,Equiv.swap_apply_of_ne_of_ne ne hne],
    Equiv.swap_apply_left _ _⟩

def valPair (f : V (k+2) → ℝ) (x : Stage) (r : Sites (Fin k) → ℕ) :=
  f (logPoint x.2 (unpack r))

theorem pair_weight (A : Fin (k+2) → ℕ) (e : Sites (Fin k) ≃ Fin (k+2))
    (t : Test f δ) (W : ℕ) (x : Stage) (n : ℕ) :
    wgt W δ A f x n = common (A ∘ e) (cut δ x.2) (sieve W x) (valPair f x) n := by
  unfold wgt common
  congr 1
  apply weight_comp e
  intro r
  unfold valPair valAt
  rw [canon_unpack]
  exact t.symm (logPoint x.2 r) ((canon k).trans e)

def principalBound (W k : ℕ) (b m C : ℝ) (x : Stage) :=
  (m+abelError (k+4) (sieve W x) x.2 C +
    (2*(12*((k:ℝ)+2)^2)/x.1)*(sieveMass (sieve W x) x.2 / mainLog W x)^(k+4)) /
    (sieveMass (sieve W x) (radius b x.2)/mainLog W x)

theorem bound_limit (W k : ℕ) (hb : 0 < b) (m C : ℝ) :
    Tendsto (principalBound W k b m C) stages (𝓝 (2/b*m)) := by
  have h := (((tendsto_const_nhds (x:=m)).add (abel_limit W (k+4) C)).add
    ((coeff_small (2*(12*((k:ℝ)+2)^2))).mul ((ratio_limit W).pow (k+4)))).div
      (ratio_radius W hb.le) (by positivity)
  rw [zero_mul,add_zero,add_zero,show m/(b/2)=2/b*m by ring] at h
  exact h

private theorem scale_identity (k : ℕ) (L G m u r : ℝ) (hl : 0 < L) :
    (L^(k+4)*m + u*(1*G*G)^2*G^k) / r =
      L^(k+3) * ((m+u*(G/L)^(k+4))/(r/L)) := by
  rw [div_div_eq_mul_div,div_pow]
  field_simp
  ring

def pairedForm (W : ℕ) (δ b : ℝ) (f : V (k+2) → ℝ) (x : Stage) :=
  mainForm (coefficients (cut δ x.2) (sieve W x) (valPair f x)) none (some none)
    (sieve W x) (cut δ x.2) (radius b x.2)

set_option maxHeartbeats 1500000 in
theorem principal_limit {A : Sites (Fin k) → ℕ} (hw : 0 < W)
    (sys : ∀ D, System A (preMod W D)) (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 2) :
    ∃ C, ∀ᶠ x in stages, pairedForm W δ b f x ≤
      mainLog W x ^ (k+3) * principalBound W k b (mean (paired f)) C x := by
  obtain ⟨C,_,h⟩ := Scheme12Abel.main_to_C t.smooth zero_le_one t.bounds
  refine ⟨C,?_⟩
  filter_upwards [big_log,large_d (12*((k:ℝ)+2)^2),dTop.eventually (eventually_gt_atTop 0),
    (mainLogTop W).eventually (eventually_gt_atTop 0)] with x hn hcut hx hl
  have hh := h (T:=cut δ x.2) (R:=radius b x.2) hw.ne' hx hn
  rw [Nat.floor_natCast] at hh
  obtain ⟨r,law,inj⟩ := roots_exist (sys (x.1+1)) x.2
  obtain ⟨hR,hRN⟩ := radius_bounds hb.le hb' hn.le
  have hdg := hh (sieve_pos W x) hl hcut (cut_bounds hd.le hu hn.le).2 hR hRN A r law inj
  exact hdg.trans_eq (scale_identity k _ _ _ _ _ hl)

end
end Erdos287.Scheme13PairModel
