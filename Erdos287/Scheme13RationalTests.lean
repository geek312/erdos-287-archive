import Erdos287.Scheme11MidpointApplication

/-! The decimal levels in the question are separate rational tests.
They are not substituted into the midpoint polytope identities. -/
namespace Erdos287.Scheme13RationalTests
open Scheme8 Scheme11Product Scheme11Applications
noncomputable section

theorem eleven_test :
    ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 3*11+3*β*μ < 11*μ ∧
      Pass (11*2^100388495) (5457899014/10000000000) (70167224/1000000000000) μ β := by
  refine ⟨4882516058643233/1000000000000,1832206864921/500000000000,
    by norm_num,by norm_num,by norm_num,?_⟩
  apply dyadic_pass <;> norm_num [dyadicFloor,retention]

theorem twenty_six_test :
    ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 7*26+7*β*μ < 26*μ ∧
      Pass (26*2^1783596) (5422799621/10000000000) (804112866/1000000000000) μ β := by
  refine ⟨994118010337799/1000000000000,3688131865603/1000000000000,
    by norm_num,by norm_num,by norm_num,?_⟩
  apply dyadic_pass <;> norm_num [dyadicFloor,retention]

end
end Erdos287.Scheme13RationalTests
