import Erdos287.Scheme13Tilt
import Erdos287.Scheme13Dimensions

/-! Uniform scalar estimates for the truncated product. -/
namespace Erdos287.Scheme13Normalizers
open Real Finset Erdos287GapTheory.AffineSieve
open Scheme12FarCDF Scheme12Relative Scheme13FarPresieve Scheme13Dimensions
open Scheme13BoxLaw Scheme13Tilt
noncomputable section

variable {K P : ℕ} {N h W A B L : ℝ}

def first (P : ℕ) (N h W : ℝ) := total P N (value N h W)
def second (P : ℕ) (N h W : ℝ) := total P N (fun r => value N h W r ^ 2)
def moment (P : ℕ) (N h W : ℝ) :=
  total P N (fun r => tilted N h W r * value N h W r ^ 2)

theorem bulk (hp : 0 < P) (hl : log P ≤ dy 7100) (hx : dy 39999 ≤ log N)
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
    60194/100 ≤ first P N h W / (residueDensity P*log N*h) ∧
    99/100 ≤ second P N h W / (residueDensity P*log N*h) ∧
    second P N h W / (residueDensity P*log N*h) ≤ 1000001/1000000 := by
  unfold first second
  obtain ⟨a,b⟩ := abs_le.mp t.second
  obtain ⟨l,u⟩ := c.second_mass
  refine ⟨?_,?_,?_⟩ <;> linarith only [t.first,c.logs.1,a,b,l,u,dy_tiny]

theorem efficiency (c : Shape K h W) (hl : 0 < L)
    (ha : 60194/100 ≤ A/(L*h)) (hb : 0 < B)
    (ub : B/(L*h) ≤ 1000001/1000000) :
    12012/1000 ≤ (K:ℝ) * (A^2/(B*L)) := by
  have p := mul_pos hl c.hpos
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 60194/100) ha 2
  have r : 12012/1000 * (B/(L*h)) ≤ (K:ℝ)*h * (A/(L*h))^2 := by
    rw [c.norm]
    linarith only [ub,l]
  have k := c.hpos
  field_simp at r ⊢
  linarith only [r]

theorem xp_bounds {X p : ℝ} (c : Shape K h W) (hx : dy 39999 ≤ X)
    (he : 12012/1000 ≤ (K:ℝ) * p) : 1 ≤ X*p ∧ 1 ≤ X*p^2 ∧
    (1-τ)*(1/50)*(868*log 2-11/10) ≤ (K:ℝ) * p := by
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
  · unfold τ
    linarith only [he,log_two_lt_d9]

theorem drift_range (c : Shape K h W) :
    0 ≤ drift W ∧ (K:ℝ) * drift W ≤ 14*(6021/10-1+3/5) := by
  have w := zero_lt_one.trans c.wpos
  have p : 0 < 1-1/W := by linarith only [c.second_mass.1]
  have l : 1 ≤ log W/(1-1/W) := by
    rw [le_div_iff₀ p]
    linarith only [c.second_mass.2,c.logs.1]
  have u : log W/(1-1/W) ≤ 6021/10 := by
    rw [div_le_iff₀ p]
    linarith only [c.second_mass.1,c.logs.2]
  unfold drift
  refine ⟨div_nonneg (by linarith only [l]) w.le,?_⟩
  rw [c.relation,mul_assoc,mul_div_cancel₀ _ w.ne']
  linarith only [u]

theorem tilt_factor {a b q u E : ℝ}
    (hb : 99/100 ≤ b) (h : |b-q| ≤ E)
    (ha : a ≤ q * exp u + E) (hu : 0 ≤ u) (hE : 0 ≤ E) :
    a ≤ b * exp (u + 8*E) := by
  have p := (Real.one_le_exp hu)
  have hq : q ≤ b + E := by linarith only [(abs_le.mp h).1]
  have hp := mul_le_mul_of_nonneg_right hq (exp_pos u).le
  have l : 2*E ≤ b * (8*E) := by nlinarith only [mul_nonneg (show 0 ≤ b-99/100 by linarith only [hb]) hE,hE]
  rw [exp_add,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (8*E))
    (mul_nonneg (by linarith only [hb] : 0 ≤ b) (exp_pos u).le))
  linarith only [ha,hp,mul_le_mul_of_nonneg_left l (exp_pos u).le,
    mul_le_mul_of_nonneg_left p hE]

theorem tilt_ratio (c : Shape K h W) (t : Moments P N h W)
    (hL : 0 < residueDensity P * log N * h) :
    moment P N h W ≤ second P N h W * exp (drift W + 8*(1/dy 5000)) := by
  have a := tilt_factor (scalar c t).2.1 t.second t.tilted (drift_range c).1
    (one_div_pos.mpr (dy_pos _)).le
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hL] at a
  exact a

end
end Erdos287.Scheme13Normalizers
