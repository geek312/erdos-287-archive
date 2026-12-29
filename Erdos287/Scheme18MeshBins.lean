import Erdos287.Scheme18HBWeights
import Erdos287.Scheme15PolySharp
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

def ratio (J : ℕ) := (1:ℝ) + 1/J

def key (J : ℕ) (v : Tuple) : Tuple := fun i => ⌊log (v i)/log (ratio J)⌋₊

def endpoint (J : ℕ) (b : Tuple) (i : Fin 8) : ℝ := (ratio J)^(b i)

def size (J : ℕ) (b : Tuple) := ∑ i, log (endpoint J b i)

def coeff (J : ℕ) (b : Tuple) (i : Fin 8) := log (endpoint J b i) / size J b

theorem ratio_pos {J : ℕ} (h : 1 ≤ J) : 1 < ratio J := by
  unfold ratio; exact lt_add_of_pos_right _ (by positivity)

theorem endpoint_log {J : ℕ} (h : 1 ≤ J) {v : Tuple} {i : Fin 8} (u : 0 < v i) :
    log (endpoint J (key J v) i) ≤ log (v i) ∧
    log (v i) < log (endpoint J (key J v) i) + log (ratio J) := by
  have p := log_pos (ratio_pos h)
  have y := log_nonneg (show (1:ℝ) ≤ v i by exact_mod_cast u)
  rw [endpoint,log_pow]
  exact ⟨(le_div_iff₀ p).mp (Nat.floor_le (div_nonneg y p.le)),
    by simpa only [add_mul,one_mul,key] using (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (log (v i)/log (ratio J)))⟩

theorem box_interval {J : ℕ} (h : 1 ≤ J) {v : Tuple} {i : Fin 8} (u : 0 < v i) :
    endpoint J (key J v) i ≤ (v i:ℝ) ∧
    (v i:ℝ) < endpoint J (key J v) i * ratio J := by
  have p := zero_lt_one.trans (ratio_pos h)
  have e : 0 < endpoint J (key J v) i := by unfold endpoint; positivity
  have z : 0 < (v i:ℝ) := by positivity
  obtain ⟨l,r⟩ := endpoint_log h u
  exact ⟨(Real.log_le_log_iff e z).mp l,(Real.log_lt_log_iff z (mul_pos e p)).mp
    (by rw [log_mul e.ne' p.ne'];exact r)⟩

def wide (X J : ℕ) : Prop := 26*(log J + 8 * log (ratio J)) ≤ log X

theorem eventual_width (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 < X ∧ 1 ≤ meshCut X j ∧ wide X (meshCut X j) := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have a := (isLittleO_log_rpow_rpow_atTop (↑j:ℝ)
    (by norm_num : (0:ℝ) < 1/26)).bound (by norm_num : (0:ℝ)<1/512)
  filter_upwards [eventually_gt_atTop 1,(tendsto_log_atTop.comp t).eventually_ge_atTop 1,
    t.eventually a] with X xp lp h
  change 1 ≤ log X at lp
  have l := one_le_pow₀ lp (n:=j)
  have xx : 0 < (X:ℝ) := by positivity
  let J := meshCut X j
  have jr : 1 ≤ (J:ℝ) := l.trans (Nat.le_ceil _)
  have jp : 1 ≤ J := by exact_mod_cast jr
  refine ⟨xp,jp,?_⟩
  have rr : ratio J ≤ 2 := by
    have r := (div_le_one (zero_lt_one.trans_le jr)).mpr jr
    unfold ratio;linarith
  have p := zero_lt_one.trans (ratio_pos jp)
  have top := Nat.ceil_lt_add_one (show 0 ≤ (log X)^j by linarith)
  change (J:ℝ) < _ at top
  have bound : 256*(J:ℝ) ≤ (X:ℝ)^((1:ℝ)/26) := by
    simp only [rpow_natCast,Real.norm_eq_abs,abs_of_pos (pow_pos
      (zero_lt_one.trans_le lp) j),abs_of_pos (Real.rpow_pos_of_pos xx (1/26))] at h
    linarith
  have q : (J:ℝ)*ratio J^8 ≤ (X:ℝ)^((1:ℝ)/26) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le rr 8) (Nat.cast_nonneg J)
      ).trans (by linarith)
  have r := log_le_log (by positivity) q
  rw [log_mul (by positivity) (by positivity),log_pow,log_rpow xx] at r
  change 26*(log J+8*log (ratio J)) ≤ log X
  push_cast at r;linarith

end
end Erdos287.Scheme18Witness

