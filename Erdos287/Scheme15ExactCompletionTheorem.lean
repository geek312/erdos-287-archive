import Erdos287.Scheme15Frequency
import Erdos287.Scheme15PoolSeparation

/-! A criterion for a prescribed set of omissions. No separation,
list-density, coverage, or distribution assumption remains. -/
namespace Erdos287.Scheme15Pool
open Finset Filter Scheme15Completion
noncomputable section
set_option maxHeartbeats 1400000

theorem separation :
    ∀ᶠ M : ℕ in atTop, ∀ F : Finset ℕ, Allowed M F → Separated M (pool M F) := by
  filter_upwards [base,Scheme15Pool.count] with M b supply F a h lo hi large
  apply quadratic_bound (by have := b.1;omega)
  exact supply F (pool M F) a.2.2 (fun _ => pool_full b a) h lo hi large

theorem symmetric_separation_count :
    ∀ᶠ M : ℕ in atTop, ∀ F : Finset ℕ, Allowed M F → ∀ h : ℤ,
      (M:ℝ)^((2:ℝ)/3) < |(h:ℝ)| → 2*|h| ≤ Nat.lcmUpto (cut M) →
      (M:ℝ)^((17:ℝ)/20) < ((Remote M (pool M F) h).card:ℝ) := by
  filter_upwards [base,Scheme15Pool.count] with M b supply F a h large high
  have s := supply F (pool M F) a.2.2 (fun _ => pool_full b a)
  have pos : 0 < (Nat.lcmUpto (cut M):ℤ) := by exact_mod_cast Nat.lcmUpto_pos _
  rw [abs_eq_max_neg] at high
  rcases le_total 0 h with p|p
  · rw [max_eq_left (by omega)] at high
    exact s h (by omega) high large
  · rw [max_eq_right (by omega)] at high
    rw [← remote_neg]
    exact s (-h) (by omega) high (by simpa using large)

end
end Erdos287.Scheme15Pool

namespace Erdos287.Scheme15
open Finset Filter Scheme14 Scheme15Completion

/-- Note III, Theorem 7. The equivalence applies even when the prescribed
omissions already contain consecutive integers or the original endpoints. -/
theorem unconditional_note3_exact_completion_iff :
    ∀ᶠ M : ℕ in atTop, ∀ F : Finset ℕ, Allowed M F →
      ((mass (J M \ F)).den ∣ Nat.lcmUpto (Nat.sqrt M) ↔ Completed M (J M \ F)) := by
  obtain ⟨C,r⟩ := Scheme15Completion.remainder
  filter_upwards [base,r,Scheme15Pool.separation] with M b rem s F a
  exact ⟨fun d => finish b (s F a) (rem F a d),necessary⟩

end Erdos287.Scheme15
