import Erdos287.Scheme18APHeight

namespace Erdos287.Scheme18AP
open Finset Real Filter
noncomputable section

theorem ap_multiplier_height :
    ∀ᶠ m : ℕ in atTop, ∀ x y A B L : ℕ, x < y → 0 < A → 0 < B → 0 < L →
    (∀ i < m, ∀ j < m, x + A*i < y + B*j ∧ y+B*j-(x+A*i) ∣ x+A*i) →
    (∀ i < m, x + A*i ∣ L) → ∀ C U : ℝ, 0 < C → 0 < U →
    (L:ℝ) ≤ ((y-x:ℕ):ℝ)*C*U → (m:ℝ)^3/10 ≤ log C + log U := by
  filter_upwards [ap_common_height] with m h
  intro x y A B L xy a b l edges left C U cp up u
  have t := (h x y A B L xy a b l edges left).trans (Real.log_le_log (by positivity) u)
  have pos : 0 < y-x := by omega
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at t
  linarith

theorem ap_site_height :
    ∀ᶠ m : ℕ in atTop, ∀ x y A B Z : ℕ, 0 < x → x < y → 0 < A → 0 < B →
    (∀ i < m, ∀ j < m, x + A*i < y + B*j ∧ y+B*j-(x+A*i) ∣ x+A*i) →
    (∀ i < m, x + A*i ≤ Z) → (m:ℝ)^2/10 ≤ log Z := by
  filter_upwards [ap_common_height,eventually_gt_atTop 0] with m h mp
  intro x y A B Z xp xy a b edges z
  let L := ∏ i ∈ range m, (x+A*i)
  have lp : 0 < L := prod_pos (fun i _ => by positivity)
  have u : L ≤ Z^m := by
    calc
      _ ≤ ∏ _i ∈ range m, Z := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => z i (mem_range.mp hi))
      _ = _ := by simp
  have hh := h x y A B L xy a b lp edges (fun i hi => dvd_prod_of_mem _ (mem_range.mpr hi))
  have ll := Real.log_le_log (show (0:ℝ) < L by positivity)
    (show (L:ℝ) ≤ (Z:ℝ)^m by exact_mod_cast u)
  rw [log_pow] at ll
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  have hn := log_nonneg (show 1 ≤ ((y-x:ℕ):ℝ) by exact_mod_cast Nat.sub_pos_of_lt xy)
  linarith

end
end Erdos287.Scheme18AP
