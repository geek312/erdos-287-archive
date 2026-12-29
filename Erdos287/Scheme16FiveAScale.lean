import Erdos287.Scheme14NineAScale

/-! The tuned five-row square uses the previous presieve and CDF estimates.
Only the aspect ratio, total dimension and normalized moments change. -/
namespace Erdos287.Scheme16FiveADimensions
open Real Scheme14NineAFarCDF Scheme14NineAFarPresieve
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

def span (K : ℕ) : ℝ := (K:ℝ)/20
def scale (K : ℕ) : ℝ := 1/(13706*(K:ℝ))

structure Shape (K : ℕ) (h W : ℝ) : Prop where
  kp : 0 < K
  ku : (K:ℝ) ≤ dy 4504
  lower : 1000000 ≤ W
  relation : (K:ℝ) = 20*W
  norm : (K:ℝ)*h = 1/13706
  small : 1/dy 4522 ≤ h
  cap : h*(W-1) ≤ 1
  logs : 3625159/10000 ≤ log W ∧ log W ≤ 362516/1000

theorem span_log {W : ℝ} (hw : W = dy 523) :
    3625159/10000 ≤ log W ∧ log W ≤ 362516/1000 := by
  rw [hw,dy,log_pow,Nat.cast_ofNat]
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

theorem shape {K : ℕ} (hk : (K:ℝ) = 5*dy 525) : Shape K (scale K) (span K) := by
  have e : span K = dy 523 := by
    unfold span
    rw [hk,show dy 525 = dy 2 * dy 523 from (dy_add 2 523).symm,
      show dy 2 = 4 by norm_num [dy]]
    ring
  have ku : (K:ℝ) ≤ dy 4504 := by
    refine le_trans ?_ (dy_mono (show 3+525 ≤ 4504 by decide))
    rw [hk,← dy_add]
    exact mul_le_mul_of_nonneg_right (by norm_num [dy]) (dy_pos _).le
  have k : 0 < (K:ℝ) := (mul_pos (by norm_num : (0:ℝ)<5) (dy_pos _)).trans_eq hk.symm
  have s : 0 < scale K := by unfold scale; positivity
  have n : (K:ℝ)*scale K = 1/13706 := by unfold scale; field_simp
  refine ⟨Nat.cast_pos.mp k,ku,?_,by unfold span; ring,n,?_,?_,span_log e⟩
  · rw [e]
    exact (by norm_num [dy] : 1000000 ≤ dy 20).trans (dy_mono (by decide))
  · apply one_div_le_one_div_of_le (by positivity)
    refine le_trans (mul_le_mul (show (13706:ℝ) ≤ dy 18 by norm_num [dy]) ku
      k.le (dy_pos _).le) ?_
    rw [dy_add]
  · unfold span
    linarith only [n,s]

variable {K : ℕ} {h W : ℝ}

theorem Shape.hpos (c : Shape K h W) : 0 < h := (one_div_pos.mpr (dy_pos _)).trans_le c.small
theorem Shape.wpos (c : Shape K h W) : 1 < W := by linarith only [c.lower]
theorem Shape.kpos (c : Shape K h W) : (0:ℝ) < K := Nat.cast_pos.mpr c.kp

theorem dy_tiny : 1/dy 5000 ≤ 1/1000000 :=
  one_div_le_one_div_of_le (by norm_num)
    ((show 1000000 ≤ dy 20 by norm_num [dy]).trans (dy_mono (by decide)))

theorem Shape.second_mass (c : Shape K h W) :
    999999/1000000 ≤ 1 - 1/W ∧ 1 - 1/W ≤ 1 := by
  have u := one_div_le_one_div_of_le (by norm_num) c.lower
  constructor <;> linarith only [u,one_div_pos.mpr (zero_lt_one.trans c.wpos)]

end
end Erdos287.Scheme16FiveADimensions

namespace Erdos287.Scheme16FiveANormalizers
open Real Finset Erdos287GapTheory.AffineSieve
open Scheme14NineAFarCDF Scheme12Relative Scheme14NineAFarPresieve Scheme16FiveADimensions
open Scheme14NineABoxLaw Scheme14NineATilt
open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment tilt_factor)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section

variable {K P : ℕ} {N h W A B L : ℝ}

theorem bulk (hp : 0 < P) (hl : log P ≤ dy 46000) (hx : dy 239999 ≤ log N)
    (c : Shape K h W) : 2 ≤ residueDensity P * log N * h := by
  have p : 0 < residueDensity P :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)) (Nat.cast_pos.mpr hp)
  have b := mul_le_mul_of_nonneg_left (constant_bounds hp hl).1 (by norm_num : (0:ℝ) ≤ 2)
  have z : 2 * (residueDensity P)⁻¹ ≤ log N * h := by
    refine b.trans (le_trans ?_ (mul_le_mul hx c.small (one_div_pos.mpr (dy_pos _)).le
      ((dy_pos _).trans_le hx).le))
    rw [show (2:ℝ) = dy 1 by simp [dy],dy_add,← mul_div_assoc,mul_one,
      le_div_iff₀ (dy_pos _),dy_add]
    exact dy_mono (by decide)
  rwa [mul_assoc,← div_le_iff₀' p,div_eq_mul_inv]

theorem scalar (c : Shape K h W) (t : Moments P N h W) :
    36251589/100000 ≤ first P N h W / (residueDensity P*log N*h) ∧
    99/100 ≤ second P N h W / (residueDensity P*log N*h) ∧
    second P N h W / (residueDensity P*log N*h) ≤ 1000001/1000000 := by
  unfold first second
  obtain ⟨a,b⟩ := abs_le.mp t.second
  obtain ⟨l,u⟩ := c.second_mass
  refine ⟨?_,?_,?_⟩ <;> linarith only [t.first,c.logs.1,a,b,l,u,dy_tiny]

theorem efficiency (c : Shape K h W) (hl : 0 < L)
    (ha : 36251589/100000 ≤ A/(L*h)) (hb : 0 < B)
    (ub : B/(L*h) ≤ 1000001/1000000) :
    95875/10000 ≤ (K:ℝ) * (A^2/(B*L)) := by
  have p := mul_pos hl c.hpos
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 36251589/100000) ha 2
  have r : 95875/10000 * (B/(L*h)) ≤ (K:ℝ)*h * (A/(L*h))^2 := by
    rw [c.norm]
    linarith only [ub,l]
  have k := c.hpos
  field_simp at r ⊢
  linarith only [r]

theorem xp_bounds {X p : ℝ} (c : Shape K h W) (hx : dy 239999 ≤ X)
    (he : 95875/10000 ≤ (K:ℝ) * p) : 1 ≤ X*p ∧ 1 ≤ X*p^2 ∧
    95875/10000 ≤ (K:ℝ) * p := by
  have k := c.kpos
  have hp : 0 < p := pos_of_mul_pos_right (by linarith only [he] : 0 < (K:ℝ)*p) k.le
  have kl : (K:ℝ) ≤ X := c.ku.trans ((dy_mono (by decide)).trans hx)
  have k2 : (K:ℝ)^2 ≤ X := by
    rw [sq]
    have b := mul_self_le_mul_self k.le c.ku
    rw [dy_add] at b
    exact b.trans ((dy_mono (by decide)).trans hx)
  have q : 1 ≤ (K:ℝ)*p := by linarith only [he]
  refine ⟨q.trans (mul_le_mul_of_nonneg_right kl hp.le),?_,?_⟩
  · have l := one_le_pow₀ (n:=2) q
    rw [mul_pow] at l
    exact l.trans (mul_le_mul_of_nonneg_right k2 (sq_nonneg _))
  · exact he

theorem drift_range (c : Shape K h W) :
    0 ≤ drift W ∧ (K:ℝ) * drift W ≤ 20*(362517/1000-1+3/5) := by
  have w := zero_lt_one.trans c.wpos
  have p : 0 < 1-1/W := by linarith only [c.second_mass.1]
  have l : 1 ≤ log W/(1-1/W) := by
    rw [le_div_iff₀ p]
    linarith only [c.second_mass.2,c.logs.1]
  have u : log W/(1-1/W) ≤ 362517/1000 := by
    rw [div_le_iff₀ p]
    linarith only [c.second_mass.1,c.logs.2]
  unfold drift
  refine ⟨div_nonneg (by linarith only [l]) w.le,?_⟩
  rw [c.relation,mul_assoc,mul_div_cancel₀ _ w.ne']
  linarith only [u]


theorem tilt_ratio (c : Shape K h W) (t : Moments P N h W)
    (hL : 0 < residueDensity P * log N * h) :
    moment P N h W ≤ second P N h W * exp (drift W + 8*(1/dy 5000)) := by
  have a := tilt_factor (scalar c t).2.1 t.second t.tilted (drift_range c).1
    (one_div_pos.mpr (dy_pos _)).le
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hL] at a
  exact a

end
end Erdos287.Scheme16FiveANormalizers
