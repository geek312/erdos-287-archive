import Erdos287.Scheme11SingleCells
import Erdos287.Scheme10Signed

/-!
# The eleven-group Selberg data and their exact marked weights

All three expressions use the same coefficients and presieving modulus.
The marks restrict divisor tuples, without any primality hypotheses.
-/
namespace Erdos287.Scheme11ElevenData
open Finset Scheme7 Scheme10Sieve Erdos287GapTheory.AffineSieve
open Scheme11Grouped (presieve marked)
open scoped Classical
noncomputable section

variable {m N P T n : ℕ}

def slope (F : ElevenArray m) (i : Site m) := F.slope i.1 i.2

def data (P T : ℕ) (l : (Site m → ℕ) → ℝ) (hp : 0 < P) (ht : T ≤ N) :
    Selberg m N where
  W := P
  positive := hp
  support := support T P
  coeff := l
  small := fun _ hd x =>
    (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hd).1 x)).2.trans ht

def presieveBase (F : ElevenArray m) := Nat.factorial (F.U * (3 * F.Δ))

theorem system (F : ElevenArray m) (d : ℕ) :
    Scheme11Grouped.System (slope F) (preMod (presieveBase F) d) := by
  have hi (x) : slope F x ≤ F.U * (3 * F.Δ) := Nat.div_le_self _ _
  have pos (x : Site m) : 0 < slope F x := F.slope_pos x.1 x.2
  apply Scheme11Grouped.from_preMod (Nat.factorial_pos _) pos F.slope_injective
  · intro x
    exact Nat.dvd_factorial (pos x) (hi x)
  · intro x y h
    exact Nat.dvd_factorial (Nat.sub_pos_of_lt h) ((Nat.sub_le ..).trans (hi x))

variable {F : ElevenArray m} {l : (Site m → ℕ) → ℝ} {hp : 0 < P} {ht : T ≤ N} {i j : Site m}

theorem square_restrict {S : Finset (Site m)} :
    square F (data P T l hp ht) S n =
      presieve P n * weight (slope F)
        ((support T P).filter fun d => ∀ x ∈ S, d x = 1) l n := by
  by_cases h : P ∣ n
  · simp only [square,data,presieve,h,if_true,one_mul,weight,sum_filter]
    congr 1
    apply sum_congr rfl
    intro d _
    unfold line form slope
    split_ifs <;> grind
  · simp [square,data,presieve,h]

theorem sq_zero :
    square F (data P T l hp ht) ∅ n =
      presieve P n * weight (slope F) (support T P) l n := by
  rw [square_restrict]
  simp

theorem sq_one :
    square F (data P T l hp ht) {i} n =
      presieve P n * weight (slope F) (marked T P i i) l n := by
  rw [square_restrict]
  simp [marked]

theorem sq_two :
    square F (data P T l hp ht) {i,j} n =
      presieve P n * weight (slope F) (marked T P i j) l n := by
  rw [square_restrict]
  simp [marked]

end
end Erdos287.Scheme11ElevenData
