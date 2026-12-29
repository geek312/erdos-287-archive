/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib
namespace Nat

/-- $\pi(x; q, a)$: the number of primes $p \le x$ satisfying $p \equiv a \pmod q$. -/
def primeCountingMod (x q : ℕ) (a : ZMod q) : ℕ :=
  ((Finset.range (x + 1)).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = a).card

end Nat
namespace ElliottHalberstamConjecture
noncomputable def E (x q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |(x.primeCountingMod q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)|
end ElliottHalberstamConjecture
