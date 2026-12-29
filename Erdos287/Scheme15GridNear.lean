import Erdos287.Scheme15Consecutive

/-! Quantitative transfer from an explicit single-target bound to a pair
of nearby scales. One half of the retained starts lies on a single side
of the smaller maximum. -/
namespace Erdos287.Scheme15Grid
open Finset Real Scheme14 Scheme15
noncomputable section
set_option maxHeartbeats 1200000

def localFactor (K : ℕ) : ℝ := factor K / 2 / ((1:ℕ)*2^(17*K))

theorem local_pos (K : ℕ) : 0 < localFactor K := by
  have := factor_pos K
  unfold localFactor
  positivity

theorem local_half (K : ℕ) : localFactor K ≤ factor K / 2 := by
  unfold localFactor
  rw [Nat.cast_one,one_mul]
  exact div_le_self (div_pos (factor_pos K) (by norm_num)).le
    (one_le_pow₀ (by norm_num))

theorem local_le (K : ℕ) : localFactor K ≤ factor K :=
  (local_half K).trans (div_le_self (factor_pos K).le (by norm_num))

theorem near_count {K X Y : ℕ} {a r : ℝ}
    (w : Many K a Y) (ha : 0 < a) (hr : 1 ≤ r) (hprod : 1 < a*r*exp 1)
    (h2 : 2 ≤ X) (hxy : r*X ≤ Y) (hy : (Y:ℝ) ≤ 2*X) :
    Either K (localFactor K) X Y := by
  have ep := exp_pos 1
  have le : X ≤ Y := Nat.cast_le.mp
    ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) X) hr).trans hxy)
  obtain ⟨D,b,hb,Z,sz,u⟩ := w
  let T := Z.filter (· < X)
  have hsub : T ⊆ Z := filter_subset _ _
  by_cases big : Z.card ≤ 2*T.card
  · left
    have hsq : Y ≤ X^2 := by
      have hh : Y ≤ 2*X := by exact_mod_cast hy
      rw [pow_two]
      exact hh.trans (Nat.mul_le_mul_right X h2)
    have ss := (sz.half big).move (div_pos (factor_pos K) (by norm_num))
      (by omega) (by omega) (D:=1) (by decide) (by simpa using le) hsq
    refine sub_pack (D:=D) (Y:=Y) hb ss le ?_
    intro z hz
    obtain ⟨hz',lt⟩ := mem_filter.mp hz
    obtain ⟨lo,_,pr⟩ := u z hz'
    refine ⟨lt_of_lt_of_le ?_ lo,lt,pr⟩
    rw [div_lt_iff₀ ep]
    calc
      (X:ℝ) < (a*r*exp 1)*X :=
        lt_mul_of_one_lt_left (Nat.cast_pos.mpr (by omega)) hprod
      _ = a*(r*X)*exp 1 := by ring
      _ ≤ _ := by gcongr
  · right
    have zbig : Z.card ≤ 2*(Z \ T).card := by rw [card_sdiff_of_subset hsub];omega
    refine sub_pack (D:=D) (Y:=Y) hb ((sz.half zbig).weaken le_rfl (local_half K)) le_rfl ?_
    intro z hz
    obtain ⟨hz',nt⟩ := mem_sdiff.mp hz
    have ge : X ≤ z := le_of_not_gt (fun he => nt (mem_filter.mpr ⟨hz',he⟩))
    refine ⟨?_,(u z hz').2⟩
    rw [div_lt_iff₀ ep]
    exact hy.trans_lt (by
      rw [mul_comm (z:ℝ)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by linarith [exp_one_gt_d9])
        (Nat.cast_le.mpr ge) (by positivity) (by exact_mod_cast (show 0 < z by omega)))

theorem near_far {K J X Y : ℕ} {a r c : ℝ}
    (w : Many K a Y) (ha : 0 < a) (hr : 1 ≤ r) (hprod : 1 < a*r*exp 1)
    (h2 : 2 ≤ X) (hxy : r*X ≤ Y) (far : 2*X ≤ Y → Either J c X Y) :
    Either (max K J) (min (localFactor K) c) X Y := by
  rcases le_total Y (2*X) with lo|hi
  · exact (near_count w ha hr hprod h2 hxy (by exact_mod_cast lo)).mono
      (le_max_left _ _) (min_le_left _ _)
  · exact (far hi).mono (le_max_right _ _) (min_le_right _ _)

theorem factor_antitone {J K : ℕ} (le : J ≤ K) : factor K ≤ factor J := by
  have hp : 0 < (Scheme12ExplicitFar.tower 240000:ℝ) :=
    Nat.cast_pos.mpr (tower_pos 240000)
  have den := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
    (Nat.mul_le_mul_left 17 le)
  exact div_le_div_of_nonneg_left Scheme15Trial.c_pos.le (mul_pos hp (pow_pos (by norm_num : (0:ℝ)<2) _))
    (mul_le_mul_of_nonneg_left den hp.le)

theorem combine {K J X Y : ℕ} {a r : ℝ}
    (w : Many K a Y) (ha : 0 < a) (hr : 1 ≤ r) (hprod : 1 < a*r*exp 1)
    (h2 : 2 ≤ X) (hxy : r*X ≤ Y) (le : J ≤ K)
    (far : 2*X ≤ Y → Either J (factor J) X Y) :
    Either K (localFactor K) X Y := by
  rcases le_total Y (2*X) with lo|hi
  · exact near_count w ha hr hprod h2 hxy (by exact_mod_cast lo)
  · exact (far hi).mono le ((local_le K).trans (factor_antitone le))

private theorem dim_mono {a b : ℕ} (h : a ≤ b) : 5*2^a ≤ 9*2^b :=
  Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem dim_comparison : 5*Scheme12SparseGrid.m ≤ 9*Scheme14NineGrid.m := by
  unfold Scheme12SparseGrid.m Scheme14NineGrid.m
  exact dim_mono (by decide : 870 ≤ 4500)

end
end Erdos287.Scheme15Grid
