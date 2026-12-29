/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib

/-! Selected declarations adapted for the pinned Lean toolchain. See the accompanying NOTICE. -/

namespace Real

theorem log_natCast_le_log_natCast {m n : ℕ} (h : m ≤ n) : log m ≤ log n := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using log_natCast_nonneg n
  · exact log_le_log (Nat.cast_pos.2 hm) (Nat.cast_le.2 h)

end Real
