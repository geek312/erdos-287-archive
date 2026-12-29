import Erdos287.Scheme14FiveCRT

/-! Five consecutive abscissae. The common ordinate offset is 81,
and all ten secants have distinct slopes. The row separation parameter is
even so the universal layout with doubled abscissae uses half the scale. -/
namespace Erdos287.Scheme14FiveProfile
open Finset Scheme14FiveCRT Scheme12ExplicitFar
open Scheme12SparseGrid (m)
noncomputable section

def x (i : Fin 5) : ℕ := i.val
def b : Fin 5 → ℕ := ![0,1,3,9,81]

theorem profile :
    (∀ i, x i ≤ 4) ∧ (∀ i, b i ≤ 81) ∧
    (∀ i h : Fin 5, i < h → b i < b h) ∧
    (∀ i h : Fin 5, i < h → b h - b i ∣ b 4 - b i) := by
  decide +kernel

theorem secants :
    ∀ i h : Fin 5, i < h → ∀ j l : Fin 5, j < l →
      (b h - b i) * (x l - x j) = (b l - b j) * (x h - x i) → i = j ∧ h = l := by
  decide +kernel

def J := 2*5*m^2+1
def R := (81+5001)*(J+1)
def Y := 4*(2*R)+J

theorem height :
    5*m*(1+10*m^2*(2*(81*Y+1)+Nat.clog 2 (Y+1))) < 2^4382 := by
  have lg : Nat.clog 2 (Y+1) = 1759 := by
    apply le_antisymm (Nat.clog_le_of_le_pow (by decide +kernel))
    have h : ¬ Nat.clog 2 (Y+1) ≤ 1758 := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      decide +kernel
    exact Nat.lt_of_not_ge h
  rw [lg]
  decide +kernel

theorem five_array :
    ∃ Δ L : ℕ, 4 ≤ Δ ∧ ∃ A : ArrayData x m (2*Δ) L,
      (∏ z : Fin 5 × Fin m, A.site z.1 z.2) ≤ tower 4382 :=
  @make_array 5 m 81 4 J R Y 10 4382 x b 4 (by decide +kernel)
    (fun _ _ h => h) (fun i h ih => profile.2.2.1 i h ih) profile.1 profile.2.1
    profile.2.2.2 secants (by decide +kernel) (by decide) (by decide +kernel)
    rfl rfl rfl (by decide +kernel) height

end
end Erdos287.Scheme14FiveProfile
