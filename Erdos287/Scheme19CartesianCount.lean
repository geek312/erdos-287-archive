import Erdos287.Scheme19CartesianCenter
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X j : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}


def boxPower (j : ℕ) := (j+1)*8

theorem strict_count (hl : 1 ≤ log X) (j : ℕ) :
    ((strictInteriorBoxes X j).card:ℝ) ≤ 4^8 * log X ^ boxPower j := by
  let J := meshCut X j
  have a : 1 ≤ (J:ℝ) := (one_le_pow₀ hl (n:=j)).trans (Nat.le_ceil _)
  have jp := Nat.one_le_cast.mp a
  have jx : (J:ℝ) < log X^j+1 := Nat.ceil_lt_add_one (by positivity)
  have lj := log_pos (ratio_pos jp)
  have lp : 1/(J+1:ℝ) ≤ log (ratio J) := by
    have p := zero_lt_one.trans (ratio_pos jp)
    apply le_trans _ (one_sub_inv_le_log_of_pos p)
    have h : ratio J = ((J:ℝ)+1)/J := by unfold ratio;rw [add_div,div_self (by positivity)]
    rw [h,inv_div]
    exact le_of_eq (by field_simp;ring)
  let L := log X/log (ratio J)
  have sub : strictInteriorBoxes X j ⊆ Fintype.piFinset (fun _ : Fin 8 => range (⌊L⌋₊+1)) := by
    intro b hb
    obtain ⟨i,hi,k⟩ := mem_biUnion.mp (mem_filter.mp hb).1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp k
    have h := cartesian_of_live hi hv rfl
    apply Fintype.mem_piFinset.mpr
    intro a
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (cartesian_slice h a).1)
        (Nat.cast_le.mpr (cartesian_slice h a).2.1)) lj.le
  have c : (strictInteriorBoxes X j).card ≤ (⌊L⌋₊+1)^8 := by
    simpa using card_le_card sub
  have u : L ≤ log X*((J:ℝ)+1) := by
    apply (div_le_iff₀ lj).mpr
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by linarith) (by
      rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp lp)
  have h : (⌊L⌋₊:ℝ)+1 ≤ 4*log X^(j+1) := by
    have hn : 0 ≤ L := div_nonneg (by linarith) lj.le
    have e : log X * ((J:ℝ)+1) ≤ log X*(3*log X^j) :=
      mul_le_mul_of_nonneg_left (by linarith [one_le_pow₀ hl (n:=j)]) (by linarith)
    rw [pow_succ]
    linarith [Nat.floor_le hn,one_le_pow₀ hl (n:=j+1),show 1 ≤ log X^j * log X by
      rw [←pow_succ];exact one_le_pow₀ hl]
  apply (Nat.cast_le.mpr c).trans
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,boxPower,pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

theorem mode_mass_cap (xp : 1 ≤ X) (hl : 1 ≤ log X) (p : Strip β α t) :
    4*(1 + log (2*⌊level β X⌋₊+1 : ℕ)) ≤ 16*log X := by
  have x : (1:ℝ) ≤ X := by exact_mod_cast xp
  have h : (⌊level β X⌋₊:ℝ) ≤ X := (Nat.floor_le (by unfold level;positivity)).trans
    ((Real.rpow_le_rpow_of_exponent_le x (show β ≤ 1 by linarith [p.bh])).trans_eq
     (Real.rpow_one _))
  have u := Real.log_le_log (show (0:ℝ) < (2*⌊level β X⌋₊+1:ℕ) by positivity)
    (show ((2*⌊level β X⌋₊+1:ℕ):ℝ) ≤ 3*X by push_cast;linarith)
  rw [log_mul (by norm_num) (by positivity)] at u
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

end
end Erdos287.Scheme19Rect
