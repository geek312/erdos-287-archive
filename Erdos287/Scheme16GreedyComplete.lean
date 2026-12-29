import Erdos287.Scheme16GreedyResult
import Erdos287.Scheme16PinReserve

namespace Erdos287.Scheme16Greedy

/-- Completion for sufficiently sparse prescribed omissions, uniformly
in the endpoints. The reserve depends only on the maximum. -/
theorem greedy_complete (C : ℝ) (hC : 1 ≤ C) : Complete C :=
  from_reserve C hC Scheme16Pin.reserve_safe

end Erdos287.Scheme16Greedy
