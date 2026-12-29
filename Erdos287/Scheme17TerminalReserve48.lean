import Erdos287.Scheme16GreedyRates
import Erdos287.Scheme17TerminalGrid
import Erdos287.Scheme17TerminalMiddle

/-! An O(M^(12/25)) terminal part in the prescribed open interval, disjoint from the intermediate lists. -/
namespace Erdos287.Scheme17Terminal
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


open Scheme16Pin (Core middle middle_card middle_core)

theorem localized {M d N : ℕ} (sc : Scale M d N) (big : 3500 ≤ N) :
    ∀ z ∈ sites d (terminal M d N), 700*M < 1000*z ∧ 1000*z < 701*M := by
  intro z hz
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
  obtain ⟨l,u⟩ := (mem_filter.mp hn).2.1
  have dp : 0<d := (Nat.zero_le _).trans_lt sc.low
  have a : M < (N+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (by rw [sc.eq];omega)
  have b : N*d ≤ M := (Nat.le_div_iff_mul_le dp).mp sc.eq.ge
  have lo := Nat.mul_lt_mul_of_pos_right (show 700*(N+1) < 1000*n by omega) dp
  have hi := Nat.mul_lt_mul_of_pos_right (show 1000*n < 701*N by omega) dp
  rw [mul_assoc,mul_assoc,mul_comm n d] at lo hi
  omega

theorem adjustment :
    ∀ᶠ M : ℕ in atTop, ∀ d N, Scale M d N →
      2/(M:ℝ) ≤ κ N/d ∧ κ N/d ≤ 1/2/log M := by
  have mt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [on_scales base,eventually_ge_atTop 2,
    mt.eventually (Scheme15Band.log_powers_small 1 2 (1/2) (by norm_num) (by norm_num))]
    with M b m r d N sc
  have hN := b d N sc
  have mp : 1 < (M:ℝ) := by exact_mod_cast m
  have l := log_pos mp
  have p : 0 < (M:ℝ) := by linarith
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt sc.low)
  have f : (N:ℝ)*d ≤ M := by
    exact_mod_cast (show N*d ≤ M from (Nat.le_div_iff_mul_le
      (Nat.cast_pos.mp dp)).mp sc.eq.ge)
  change 2*(log M)^1 ≤ (M:ℝ)^((1:ℝ)/2) at r
  rw [pow_one] at r
  have sd := r.trans ((Real.rpow_le_rpow_of_exponent_le mp.le
    (by norm_num : (1:ℝ)/2 ≤ 13/25)).trans sc.above.le)
  rw [div_le_div_iff₀ p dp,div_le_div_iff₀ dp l]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hN.2.2.2.2.1 dp.le,
      mul_le_mul_of_nonneg_left f hN.2.1.le]
  · linarith only [sd,l,mul_le_mul_of_nonneg_right hN.2.2.1 l.le]

/-- Both parts are chosen before A. The terminal component W lies in
(.700 M,.701 M) and realizes every admissible correction on the short grid. -/
theorem terminal_reserve_48 :
    ∃ C : ℕ, ∀ᶠ M : ℕ in atTop, ∃ (d N : ℕ) (V W : Finset ℕ),
      Scale M d N ∧ V.card ≤ C*Nat.sqrt M ∧ (W.card:ℝ) ≤ (M:ℝ)^((12:ℝ)/25) ∧
      Disjoint V W ∧ (∀ z ∈ V ∪ W, Core M z) ∧
      (∀ z ∈ W, 700*M < 1000*z ∧ 1000*z < 701*M) ∧
      (2/(M:ℝ) ≤ κ N/d ∧ κ N/d ≤ 1/2/log M) ∧
      (∀ A : Finset ℕ, (∀ z ∈ V ∪ W, Safe M A z) →
        (mass A).den ∣ Nat.lcmUpto (Nat.sqrt M) →
        ∃ D ⊆ V, (mass (A \ D)).den ∣ Nat.lcmUpto (cut N)) ∧
      (∀ q : ℚ, q.den ∣ Nat.lcmUpto (cut N) → κ N ≤ (d:ℝ)*q → (d:ℝ)*q ≤ 8*κ N →
        ∃ S ⊆ W, mass S = q) := by
  obtain ⟨C,rows⟩ := middle_supply
  refine ⟨28*budget (2*C),?_⟩
  filter_upwards [scales,rows,scaled_exact,on_scales (eventually_ge_atTop 3500),adjustment]
    with M haveScale ready exactGrid size adj
  obtain ⟨d,N,sc⟩ := haveScale
  obtain ⟨U,h⟩ := ready d N sc
  let W := sites d (terminal M d N)
  let V := middle M N U \ W
  have wc : W.card ≤ N := by
    have r : terminal M d N ⊆ range N := filter_subset _ _
    exact card_image_le.trans ((card_le_card r).trans_eq (card_range _))
  refine ⟨d,N,V,W,sc,(card_le_card sdiff_subset).trans (middle_card h),
    (Nat.cast_le.mpr wc).trans sc.upper,sdiff_disjoint,?_,
    localized sc (size d N sc),adj d N sc,?_,exactGrid d N sc⟩
  · intro z hz
    rcases mem_union.mp hz with v|w
    · exact middle_core h z (mem_sdiff.mp v).1
    · exact terminal_core sc (le_trans (by decide) (size d N sc)) z w
  intro A safe den
  have good : ∀ z ∈ middle M N U, Safe M A z := by
    intro z hz
    by_cases a : z ∈ W
    · exact safe z (mem_union_right _ a)
    · exact safe z (mem_union_left _ (mem_sdiff.mpr ⟨hz,a⟩))
  obtain ⟨D,sub,dv,avoid⟩ := middle_clear sc h good den
  refine ⟨D,?_,dv⟩
  intro z hz
  refine mem_sdiff.mpr ⟨sub hz,?_⟩
  intro zW
  obtain ⟨j,_,rfl⟩ := mem_image.mp zW
  exact avoid _ hz (dvd_mul_right d j)

end
end Erdos287.Scheme17Terminal

