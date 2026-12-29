import Erdos287.Scheme7Boxes
import Erdos287.Scheme7ElevenMoments

/-! Affine tests only. A proof that an exponent is negative does not by
itself prove an estimate for a character sum or a distribution theorem. -/

namespace Erdos287.Scheme7

/-- All six Type I tests on the indicated closed region. -/
theorem typeI_margin {t x r m : ℝ} (ht : t ≤ 7/1000)
    (hx : 492/1000 ≤ x) (hx' : x ≤ 5601/10000) (hm : 38/100 ≤ m)
    (hr : x-358/1000 ≤ r) (hr' : r ≤ 5601/10000-358/1000) :
    let s := x-r
    0 < r ∧ 0 < s ∧ t+s-m ≤ -1/1000 ∧ 3*t+s-m ≤ -1/1000 ∧
    7*t+4*r+2*s-2 ≤ -1/1000 ∧ 8*t+4*r+s-1-m ≤ -1/1000 ∧
    7*t+3*r+2*s-1-m ≤ -1/1000 ∧ 8*t+2*r+s-3*m ≤ -1/1000 := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Two-variable completion with a trivial sum over the moduli. -/
theorem completion_margin {t x w : ℝ} (ht : t ≤ 7/1000)
    (hx : x ≤ 5601/10000) (hw : 86/100 ≤ w) :
    3*(x+t)/2-w ≤ -187/20000 ∧ x+t-w ≤ -2929/10000 := by
  constructor <;> linarith

/-- Both branches of the Poisson cutoff are included. -/
theorem typeII_margin {t x r v h : ℝ} (ht : t ≤ 7/1000)
    (hx : 559/1000 ≤ x) (_hx' : x ≤ 5601/10000)
    (hv : 18/100 ≤ v) (hv' : v ≤ 21/100)
    (hr : x-v+75/10000 ≤ r) (hr' : r ≤ 5601/10000-v+75/10000)
    (hh : h ≤ max 0 (t+r+x-1+v)) :
    let s := x-r
    let k := v-s
    0 < r ∧ 0 < s ∧ t-k ≤ -1/2000 ∧ h-s ≤ -1/2000 ∧
    4*t+2*k+h-v ≤ -1/2000 ∧ 5*t+k+v/2+h-r ≤ -1/2000 ∧
    9*t/2+k+h-r/2 ≤ -1/2000 := by
  dsimp
  rcases le_max_iff.mp hh with hh | hh <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Necessary conditions, irrespective of how the modulus is split. -/
theorem necessary_strip {t x : ℝ} :
    (∀ m s : ℝ, 3*t+s-m < 0 → 7*t+3*(x-s)+2*s-1-m < 0 →
      (10*t+3*x-1)/2 < m) ∧
    (∀ v s h : ℝ, t+s-v < 0 → t+2*(x-s)+s-1+v ≤ h →
       4*t+2*(v-s)+h-v < 0 → 9*t/2+(v-s)+h-(x-s)/2 < 0 →
       8*t+2*x-1 < v ∧ v < 2-3*x-14*t) := by
  constructor
  · intros; linarith
  · intros; constructor <;> linarith

/-- In a j=4 box the four truncated Möbius exponents are 41/250
and the only smooth factor of positive exponent has length x^(43/125).
The mass of a subproduct is indexed by the two multiplicities a and b. -/
theorem hb4_obstruction :
    let t : ℝ := 29/5000
    let x : ℝ := 14/25
    4*(41/250 : ℝ)+43/125 = 1 ∧ (41/250 : ℝ) ≤ 1/5 ∧
    43/125 < (10*t+3*x-1)/2 ∧
    ∀ a b : ℕ, let v : ℝ := a*(41/250 : ℝ)+b*(43/125 : ℝ)
               v ≤ 8*t+2*x-1 ∨ 2-3*x-14*t ≤ v := by
  dsimp
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro a b
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · rcases le_or_gt a 1 with ha|ha
    · left
      have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
      push_cast; linarith
    · right
      have ha' : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
      push_cast; linarith
  · right
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith [Nat.cast_nonneg (α := ℝ) a]

end Erdos287.Scheme7
