import Erdos287_Prime_Certificate

/-! A second, independently verified chain. The first witness overlaps part27. -/
namespace Erdos287Certificate

def extensionRows : List Row := [
  .big 20715291 639 5 5,
  .big 20659473 640 5 5,
  .big 20637909 641 5 5,
  .big 20379267 642 5 5,
  .big 20311785 643 7 7,
  .big 20135409 644 13 5,
  .big 19816155 645 7 11]

set_option maxRecDepth 24000 in
theorem extension_coverage : ∀ N : ℕ, 10^200 ≤ N → N ≤ 10^202 → Window N :=
  check_sound extensionRows (10^200) (10^202) (by decide +kernel)

theorem finite_coverage_202 : ∀ N : ℕ, 79 ≤ N → N ≤ 10^202 → Window N := by
  intro N lo hi
  by_cases h : N ≤ 10^200
  · exact finite_coverage N lo h
  · exact extension_coverage N (le_of_not_ge h) hi

end Erdos287Certificate
