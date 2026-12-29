import Erdos287GapTheory.Constellation

namespace Erdos287GapTheory.Constellation
open Finset

theorem lcm_bound {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x) {U : ℝ}
    (hU : ∀ x ∈ S, (x:ℝ) ≤ U) : (lcmSet S : ℝ) ≤ U^S.card := by
  have hd : lcmSet S ∣ ∏ x ∈ S, x :=
    Finset.lcm_dvd (fun x hx => Finset.dvd_prod_of_mem _ hx)
  have hp : 0 < ∏ x ∈ S, x := Finset.prod_pos hpos
  calc
    _ ≤ ((∏ x ∈ S, x : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd hp hd
    _ = ∏ x ∈ S, (x:ℝ) := by push_cast; rfl
    _ ≤ ∏ _x ∈ S, U := Finset.prod_le_prod (fun _ _ => by positivity) hU
    _ = _ := by simp

noncomputable def multiplier (U : ℝ) (S : Finset ℕ) : ℕ :=
  max 100 ⌈U / lcmSet S⌉₊

theorem round_to_layer {U : ℝ} {S : Finset ℕ} (hpos : ∀ x ∈ S,0<x)
    (hU : 100*(lcmSet S:ℝ) ≤ U) {x : ℕ}
    (hx : x ∈ step S (multiplier U S*lcmSet S)) :
    U ≤ (x:ℝ) ∧ (x:ℝ) ≤ (51/50:ℝ)*U := by
  have hL : (0:ℝ)<lcmSet S := by exact_mod_cast lcm_pos hpos
  have hdiv : (100:ℝ) ≤ U/lcmSet S := (le_div_iff₀ hL).mpr hU
  have hceil := Nat.le_ceil (U/lcmSet S)
  have hc : 100 ≤ ⌈U/lcmSet S⌉₊ := by exact_mod_cast hdiv.trans hceil
  have hq : multiplier U S = ⌈U/lcmSet S⌉₊ := max_eq_right hc
  have hlow := (div_le_iff₀ hL).mp hceil
  have hup := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by linarith : 0 ≤ U/lcmSet S)) hL
  rw [add_mul,div_mul_cancel₀ _ hL.ne',one_mul] at hup
  rcases mem_step.mp hx with rfl | ⟨u,hu,rfl⟩
  · push_cast; rw [hq]; constructor <;> linarith
  · have hule : (u:ℝ) ≤ lcmSet S := by exact_mod_cast Nat.le_of_dvd (lcm_pos hpos) (member_dvd hu)
    push_cast; rw [hq]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) u]

noncomputable def guided (U : ℕ → ℝ) : ℕ → Finset ℕ
  | 0 => {1}
  | r+1 => let S := guided U r; step S (multiplier (U (r+1)) S*lcmSet S)
noncomputable def guidedQ (U : ℕ → ℝ) (r : ℕ) := multiplier (U (r+1)) (guided U r)
lemma guidedQ_ge (U : ℕ → ℝ) (r : ℕ) : 100 ≤ guidedQ U r := le_max_left _ _
lemma as_tree (U : ℕ → ℝ) (r : ℕ) : D (guidedQ U) r = guided U r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [D,guided,guidedQ,ih]

theorem prescribed_layers (U : ℕ → ℝ) (h₀ : U 0 = 1) (k : ℕ)
    (h : ∀ r < k, 100*((51/50:ℝ)*U r)^(r+1) ≤ U (r+1)) :
    ∀ x ∈ D (guidedQ U) k, U k ≤ (x:ℝ) ∧ (x:ℝ) ≤ 51/50*U k := by
  induction k with
  | zero => simp [D,h₀]; norm_num
  | succ k ih =>
    intro x hx
    have hprev := ih (fun r hr => h r (by omega))
    have hpos := positive (guidedQ_ge U) k
    have hL := lcm_bound hpos (fun x hx => (hprev x hx).2)
    rw [card_D (guidedQ_ge U)] at hL
    apply round_to_layer hpos ((mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 100)).trans (h k (by omega)))
    simpa only [D,guidedQ,← as_tree U k] using hx

end Erdos287GapTheory.Constellation
