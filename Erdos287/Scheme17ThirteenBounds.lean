import Erdos287.Scheme17ThirteenModels

/-! Pointwise costs for pairs. The exponent budget is 2(9799/1000000) + 4804/10000 = 249999/500000. -/
namespace Erdos287.Scheme17ThirteenGrowth
open Real Scheme17ThirteenFarCDF Scheme12Relative Scheme17ThirteenFarPresieve Scheme17ThirteenDimensions
open Scheme13Price Scheme13BasicRows Scheme17ThirteenTruncation
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {X C : ℝ} {K N P a U y : ℕ}

theorem tiny (hx : dy 299999 ≤ X) : 1000000000 * dy 82000 ≤ X := by
  have h := mul_le_mul_of_nonneg_right (by norm_num [dy] : (1000000000:ℝ) ≤ dy 30) (dy_pos 82000).le
  rw [dy_add] at h
  exact h.trans ((dy_mono (by decide)).trans hx)

theorem million (hx : dy 299999 ≤ X) : 10000000 ≤ X := by
  refine (show 10000000 ≤ dy 24 by norm_num [dy]).trans ((dy_mono (by decide)).trans hx)

theorem logs (hx : dy 299999 ≤ X) (hk : (K:ℝ) ≤ dy 11504) :
    10*(K:ℝ)*log (1+X) + 2*log X ≤ X/10000000 := by
  have p : 0 < X := (dy_pos _).trans_le hx
  have h1 : 1 ≤ X := by linarith only [million hx]
  have s : 1 ≤ sqrt X := Real.one_le_sqrt.mpr h1
  have b := log_le_sub_one_of_pos (Real.sqrt_pos.mpr p)
  rw [log_sqrt p.le] at b
  have a := log_le_log (by positivity : 0 < 1+X) (show 1+X ≤ 2*X by linarith only [h1])
  rw [log_mul two_ne_zero p.ne'] at a
  have t : log (1+X) ≤ 3*sqrt X := by linarith only [s,a,b,log_two_lt_d9]
  have u : 300000000*(K:ℝ)+40000000 ≤ sqrt X := by
    have q : dy 11534 ≤ sqrt X := by
      rw [le_sqrt' (dy_pos _),sq,dy_add]
      exact (dy_mono (by decide)).trans hx
    have k := mul_le_mul (show (300000000:ℝ) ≤ dy 29 by norm_num [dy]) hk
      (Nat.cast_nonneg _) (dy_pos _).le
    rw [dy_add] at k
    have l : 40000000 ≤ dy (29+11504) :=
      (show 40000000 ≤ dy 26 by norm_num [dy]).trans (dy_mono (by decide))
    exact ((add_le_add k l).trans_eq (dy_double _)).trans q
  have d := mul_le_mul_of_nonneg_right u (sqrt_nonneg X)
  rw [← sq,sq_sqrt p.le] at d
  linarith only [b,d,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg K)]

def radius (N : ℕ) := (N:ℝ)^((4804:ℝ)/20000)
def lengthEnd (N : ℕ) := 10001*N/10000
def volumeCap (K N : ℕ) :=
  (N:ℝ)^((9799:ℝ)/1000000) * (1+log N)^(5*K)

theorem length_props (N : ℕ) :
    N ≤ lengthEnd N ∧ lengthEnd N ≤ 2*N ∧ (N:ℝ)/10000 ≤ spanLen N (lengthEnd N) := by
  unfold lengthEnd spanLen
  refine ⟨by omega,by omega,?_⟩
  have a : (10001:ℝ)*N ≤ (((10001*N/10000:ℕ):ℝ)+1)*10000 := by
    exact_mod_cast (by omega : 10001*N ≤ (10001*N/10000+1)*10000)
  linarith only [a]

theorem endpoints (hx : dy 299999 ≤ log N) (ha : 0 < a) (hs : log a ≤ dy 58001) :
    log (a*lengthEnd N+1:ℕ) ≤ (1+τ)*log N := by
  have h := (Real.log_pos_iff (Nat.cast_nonneg N)).mp ((dy_pos _).trans_le hx)
  have p : (0:ℝ) < N := zero_lt_one.trans h
  have aa : (1:ℝ) ≤ a := by exact_mod_cast ha
  have q := (length_props N).2.1
  have u : ((a*lengthEnd N+1:ℕ):ℝ) ≤ 3*(a:ℝ)*N := by
    have b : (lengthEnd N:ℝ) ≤ 2*N := by exact_mod_cast q
    push_cast
    linarith only [one_le_mul_of_one_le_of_one_le aa h.le,mul_le_mul_of_nonneg_left b
      (Nat.cast_nonneg a)]
  have z := log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) u
  rw [log_mul (by positivity) p.ne',log_mul (by norm_num) (by positivity)] at z
  unfold τ
  linarith only [z,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),tiny hx,
    hs.trans (dy_mono (by decide : 58001 ≤ 82000)),dy_one 82000]

theorem cuts (hn : 1 < (N:ℝ)) :
    1 ≤ bound N ∧ bound N ≤ N ∧ 1 ≤ radius N ∧ ⌊radius N⌋₊ ≤ N := by
  have a := Real.one_le_rpow hn.le (by norm_num : (0:ℝ) ≤ 9799/1000000)
  have b := Real.one_le_rpow hn.le (by norm_num : (0:ℝ) ≤ 4804/20000)
  have h : radius N ≤ (N:ℝ) := by
    simpa only [radius,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn.le
      (by norm_num : (4804:ℝ)/20000 ≤ 1)
  exact ⟨(Nat.one_le_floor_iff _).mpr a,by simpa using cut_le hn,b,
    by simpa using Nat.floor_mono h⟩

theorem modulus_log (hx : dy 299999 ≤ log N) (ha : 0 < a) (hs : log a ≤ dy 58001)
    (hp : 0 < P) (hl : log P ≤ dy 82000) :
    log (((a * (P * ((bound N)^2 * ⌊radius N⌋₊^2)):ℕ):ℝ)*(a*lengthEnd N+1:ℕ)) ≤ 8*log N := by
  have hn := (Real.log_pos_iff (Nat.cast_nonneg N)).mp ((dy_pos _).trans_le hx)
  have p := zero_lt_one.trans hn
  have u : (a:ℝ) ≤ N := (log_le_log_iff (by positivity) p).mp
    (hs.trans ((dy_mono (by decide)).trans hx))
  have z : (P:ℝ) ≤ N := (log_le_log_iff (by positivity) p).mp
    (hl.trans ((dy_mono (by decide)).trans hx))
  obtain ⟨t,bt,r,br⟩ := cuts hn
  have ru := (Nat.one_le_floor_iff _).mpr r
  have b : ((a * (P * ((bound N)^2 * ⌊radius N⌋₊^2)):ℕ):ℝ) ≤ (N:ℝ)^6 := by
    rw [show (N:ℝ)^6 = N*(N*((N:ℝ)^2*N^2)) by ring]
    push_cast
    gcongr
  rw [log_mul (by positivity) (by positivity)]
  have v := log_le_log (by positivity) b
  rw [log_pow,Nat.cast_ofNat] at v
  have e := endpoints hx ha hs
  unfold τ at e
  linarith only [v,e,log_pos hn]

end
end Erdos287.Scheme17ThirteenGrowth

namespace Erdos287.Scheme17ThirteenBill
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme17ThirteenFarCDF Scheme12Relative Scheme17ThirteenFarPresieve Scheme17ThirteenDimensions
open Scheme13Price Scheme13BasicRows Scheme17ThirteenTruncation Scheme17ThirteenGrowth
open Scheme13ThetaSum Scheme17ThirteenBoxLaw Scheme17ThirteenFrame Scheme17ThirteenNormalizers
open Scheme13ThetaRows Scheme9Isolation
open scoped Classical
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {C : ℝ} {K N P a y x₀ : ℕ} {h W : ℝ}

def bill (K P N y : ℕ) (C : ℝ) :=
  100000000000 * (P:ℝ) * (volumeCap K N ^ 2 * radius N ^ 2 * fee C (log N) y)

theorem log_bill (hp : 0 < P) (hc : 0 < C) (hn : 1 < (N:ℝ)) (hy : 0 < y) (K : ℕ) :
    log (bill K P N y C) =
      log 100000000000 + log P +
      2*((9799/1000000)*log N + (5*(K:ℝ))*log (1+log N)) + 2*(4804/20000)*log N +
      log 256 + log (C+1) + log y/2 + 2*log (log N) := by
  have p := log_pos hn
  have n := zero_lt_one.trans hn
  unfold bill volumeCap radius fee
  simp (disch := positivity) only [log_mul,log_pow,log_sqrt (Nat.cast_nonneg y),
    log_rpow n,Nat.cast_ofNat,Nat.cast_mul]
  ring

theorem closes (hx : dy 299999 ≤ log N) (hk : (K:ℝ) ≤ dy 11504)
    (hp : 0 < P) (hl : log P ≤ dy 82000)
    (hc : 0 < C) (hm : log (C+1) ≤ log N/10000000)
    (hy : 0 < y) (hz : log y ≤ (1+τ)*log N) : bill K P N y C ≤ N := by
  have hn := (Real.log_pos_iff (Nat.cast_nonneg N)).mp ((dy_pos _).trans_le hx)
  have n := zero_lt_one.trans hn
  have x := log_pos hn
  have pos : 0 < bill K P N y C := by unfold bill fee volumeCap radius; positivity
  rw [← log_le_log_iff pos n,log_bill hp hc hn hy]
  have u : log 100000000000 ≤ 40 := by
    have v := log_le_log (by norm_num) (by norm_num [dy] : 100000000000 ≤ dy 40)
    rw [dy,log_pow,Nat.cast_ofNat] at v
    linarith only [v,log_two_lt_d9]
  have r : log 256 ≤ 255 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<256)]
  unfold τ at hz
  linarith only [u,r,hm,hz,tiny hx,dy_one 82000,hl,logs hx hk]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem variation_le (f : Frame (Fintype.card ι) P N h W) :
    variation (ι:=ι) (coefficients (bound N) P (tensor (value N h W))) (bound N) P ≤
      volumeCap (Fintype.card ι) N := by
  have p := zero_lt_one.trans f.hn
  obtain ⟨a,b,_⟩ := cuts f.hn
  have z : ∀ r ∈ support (ι:=ι) (bound N) P, |tensor (value N h W) r| ≤ 1 :=
    fun r _ => (abs_of_nonneg (f.tensor_nn _)).le.trans (f.tensor_le r)
  refine (Scheme11ClosedGRHFar.coefficient_variation zero_le_one z).trans ?_
  rw [mul_one]
  unfold volumeCap
  have t := log_le_log (Nat.cast_pos.mpr a) (Nat.cast_le.mpr b)
  have u : 0 ≤ 1 + log (bound N) := add_nonneg zero_le_one (log_natCast_nonneg _)
  exact mul_le_mul (Nat.floor_le (by positivity))
    (pow_le_pow_left₀ u (by linarith only [t]) _) (pow_nonneg u _) (by positivity)

def unitMass (K P N : ℕ) (h W : ℝ) :=
  spanLen N (lengthEnd N) * second P N h W ^ K / P

theorem pay (f : Frame K P N h W) (hc : 0 < C) (hm : log (C+1) ≤ log N/10000000)
    (hy : 0 < y) (hz : log y ≤ (1+τ)*log N) :
    volumeCap K N ^ 2 * radius N ^ 2 * fee C (log N) y ≤
      τ * unitMass K P N h W := by
  have m := (length_props N).2.2
  have p := f.pos
  have n := zero_lt_one.trans f.hn
  have e := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=K) f.heavy)
    (show 0 ≤ spanLen N (lengthEnd N) by linarith only [m,n])
  have b := closes f.onset f.shape.ku p f.pre hc hm hy hz
  unfold bill at b
  unfold τ unitMass
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [m,e,b]

theorem actual_pay (f : Frame (Fintype.card ι) P N h W) (hc : 0 < C)
    (hm : log (C+1) ≤ log N/10000000) (ha : 0 < a) (hs : log a ≤ dy 58001) :
    variation (ι:=ι) (coefficients (bound N) P (tensor (value N h W))) (bound N) P ^ 2 *
      radius N ^ 2 * fee C (log N) (a*lengthEnd N+1) ≤
      τ * unitMass (Fintype.card ι) P N h W := by
  refine le_trans ?_ (pay f hc hm (Nat.succ_pos _) (endpoints f.onset ha hs))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (variation_le f) _) (sq_nonneg _))
    (by unfold fee; positivity)

theorem no_fee (f : Frame (Fintype.card ι) P N h W) (hc : 0 < C)
    (hm : log (C+1) ≤ log N/10000000) :
    variation (ι:=ι) (coefficients (bound N) P (tensor (value N h W))) (bound N) P ^ 2 ≤
      τ * unitMass (Fintype.card ι) P N h W := by
  have s := actual_pay (a:=1) f hc hm Nat.one_pos (by simpa using (dy_pos 58001).le)
  have l := (cuts f.hn).2.2.1
  exact le_trans ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ l)).trans
    (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fee_ge hc (by linarith only [million f.onset]) (Nat.succ_pos _)))) s

theorem priced (f : Frame K P N h W) (g : GRHPrimeDiscrepancyBound C x₀)
    (hg : x₀ ≤ N) (ha : 0 < a) (hs : log a ≤ dy 58001) :
    Context a P (bound N) N (lengthEnd N) x₀ C (log N) (radius N) :=
  ⟨g,hg.trans (Nat.le_mul_of_pos_left _ ha),
    Nat.mul_pos ha (Nat.cast_pos.mp (zero_lt_one.trans f.hn)),(length_props N).1,
    by linarith only [million f.onset],(cuts f.hn).2.2.1,modulus_log f.onset ha hs f.pos f.pre⟩

end
end Erdos287.Scheme17ThirteenBill

namespace Erdos287.Scheme17ThirteenSiteBounds
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme9Isolation Scheme11Grouped Scheme12AuxRows Scheme12Relative
open Scheme17ThirteenFrame Scheme17ThirteenGrowth Scheme17ThirteenBoxLaw Scheme17ThirteenNormalizers Scheme13BasicRows
open Scheme17ThirteenBill Scheme17ThirteenTruncation Scheme17ThirteenFarPresieve Scheme17ThirteenDouble Scheme13System
open Scheme17ThirteenRelativeBoxes Scheme17ThirteenFarCDF
open Scheme12AuxModel (Sites)
open scoped Classical
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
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
      (by norm_num : (4804:ℝ)/20000 ≤ 1)
  exact pair_limit hw f (system_comp s e) (cuts f.hn).2.2.1 r

theorem mass_sum (f : Frame (Fintype.card ι) P N h W) (s : System A P)
    (g : GRHPrimeDiscrepancyBound C x₀) (hm : log (C+1) ≤ log N/10000000) :
    |(∑ n ∈ Scheme5.sampleWindow N, wgt A P N h W n) -
        spanLen N (lengthEnd N) * d₀ ι P N h W / P| ≤
      τ * unitMass (Fintype.card ι) P N h W := by
  rw [mul_div_right_comm]
  exact (mass_error s (coeffs ι P N h W) (bound N) (length_props N).1).trans
    (no_fee f g.1 hm)

theorem single_sum (f : Frame (Fintype.card ι) P N h W) (s : System A P)
    (g : GRHPrimeDiscrepancyBound C x₀) (hm : log (C+1) ≤ log N/10000000) (ho : x₀ ≤ N)
    (i : ι) (hs : log (A i) ≤ dy 58001) :
    spanLen N (lengthEnd N) * d₁ P N h W i / P.totient ≤
      (1+τ) * log N * (∑ n ∈ Scheme5.sampleWindow N, wgt A P N h W n * prime (form A i n)) +
      τ * unitMass (Fintype.card ι) P N h W := by
  rw [mul_div_right_comm]
  exact (Scheme13ThetaSum.theta_lower s (priced f g ho (s.slope i) hs)
    (coeffs ι P N h W) (cuts f.hn).2.1 (endpoints f.onset (s.slope i) hs)).trans
      (add_le_add le_rfl (actual_pay f g.1 hm (s.slope i) hs))

theorem pair_sum (hk : Fintype.card ι = k+2) (f : Frame (Fintype.card ι) P N h W) (s : System A P)
    (g : GRHPrimeDiscrepancyBound C x₀) (hm : log (C+1) ≤ log N/10000000) (ho : x₀ ≤ N)
    {i j : ι} (ne : i ≠ j) (hs : log (A i) ≤ dy 58001) :
    log N * (∑ n ∈ Scheme5.sampleWindow N, wgt A P N h W n * prime (form A i n) *
        prime (form A j n)) ≤
      spanLen N (lengthEnd N) * d₂ k P N h W / P.totient +
      τ * unitMass (Fintype.card ι) P N h W := by
  obtain ⟨e,hi,hj⟩ := order_pair hk ne
  have hc : Fintype.card (Sites (Fin k)) = Fintype.card ι := Fintype.card_congr e
  have ff : Frame (Fintype.card (Sites (Fin k))) P N h W := hc.symm ▸ f
  have t := system_comp s e
  have a := t.slope none
  have b : log ((A ∘ e) none) ≤ dy 58001 := by simpa only [Function.comp_apply,hi] using hs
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
end Erdos287.Scheme17ThirteenSiteBounds
