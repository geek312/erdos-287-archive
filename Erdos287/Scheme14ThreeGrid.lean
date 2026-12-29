import Erdos287.Scheme14ThreeGridProfile
import Erdos287.Scheme14NineLock
import Erdos287.Scheme14GeneralGroups

/-! Grouped primes on the three-row array force a forbidden pair at
height at least 0.4998 times the largest denominator. -/
namespace Erdos287.Scheme14ThreeGrid
open Finset Real Scheme5 Scheme14
open Scheme12ExplicitFar (tower)
open Scheme14FiveCRT (ArrayData)
open Scheme14GeneralGroups (Pair)
noncomputable section

def Supply (n B N₀ : ℕ) : Prop :=
  ∀ A : Fin 3 × Fin n → ℕ, (∀ z, 0 < A z) → Function.Injective A →
    (∀ z, A z ≤ B) → ∀ N ≥ N₀, Pair 1 A (sampleWindow N)

variable {n δ L : ℕ} (x : ArrayData position n (2*δ) L)

def U := ∏ z : Fin 3 × Fin n, x.site z.1 z.2
def slopes (z : Fin 3 × Fin n) := U x * δ / x.site z.1 z.2

theorem up : 0 < U x := prod_pos fun _ _ => (x.bounds _ _).1

theorem dvd (g : Fin 3) (i : Fin n) : x.site g i ∣ U x :=
  dvd_prod_of_mem (fun z : Fin 3 × Fin n => x.site z.1 z.2) (mem_univ (g,i))

theorem bound (g : Fin 3) (i : Fin n) : x.site g i ≤ U x :=
  Nat.le_of_dvd (up x) (dvd x g i)

theorem unit (np : 0 < n) : δ ≤ U x := by
  let i : Fin n := ⟨0,np⟩
  have h := (x.spec 0 1 (by decide) i i).2.1
  rw [show position 1-position 0 = 1 by decide,one_mul] at h
  have b := bound x 1 i
  omega

theorem positive (dp : 0 < δ) (z : Fin 3 × Fin n) : 0 < slopes x z :=
  Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (up x) dp)
    (dvd_mul_of_dvd_left (dvd x z.1 z.2) _)) (x.bounds z.1 z.2).1

theorem injective (dp : 0 < δ) : Function.Injective (slopes x) := by
  have id (g : Fin 3) (i : Fin n) : x.site g i * slopes x (g,i) = U x * δ :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_left (dvd x g i) _)
  rintro ⟨g,i⟩ ⟨h,j⟩ e
  have same : x.site g i = x.site h j := by
    apply Nat.eq_of_mul_eq_mul_right (positive x dp (g,i))
    rw [id,e,id]
  have gh : g = h := le_antisymm (le_of_not_gt fun t =>
    (x.acrossRows _ _ t j i).ne same.symm)
    (le_of_not_gt fun t => (x.acrossRows _ _ t i j).ne same)
  subst h
  rw [(x.withinRow _).injective same]

theorem cap {h k : ℕ} (np : 0 < n) (lim : U x ≤ tower h) (gap : h+1 ≤ k)
    (z : Fin 3 × Fin n) : slopes x z ≤ tower k :=
  (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_left _ (unit x np)).trans
    (Scheme14NineGrid.tower_of_square lim gap))

theorem lock {N₀ M : ℕ} (dp : 0 < δ) (big : 1000000 ≤ N₀)
    (hd : U x * (N₀ + BThreshold (U x) + 1) ≤ M)
    (supply : ∀ N ≥ N₀, Pair 1 (slopes x) (sampleWindow N)) :
    Locked (4998/10000) M := by
  have hm : 1000000*U x ≤ M := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega)).trans hd
  obtain ⟨t,mt,g,h,gh,_,⟨i,pg⟩,j,ph⟩ := supply _ (trial_bounds (up x) hm hd).1
  let p := 2*(h.val-g.val)
  have lb : 2 ≤ p := by unfold p; omega
  have ub : p ≤ 4 := by unfold p; omega
  have sp := x.spec g h gh i j
  dsimp only [position] at sp
  rw [show (h.val-g.val)*(2*δ) = p*δ by unfold p; ring] at sp
  have hit := common_hit (up x) dp hm hd mt lb (by omega)
    (x.bounds g i).1 (x.bounds h j).1 (bound x g i)
    (dvd_mul_of_dvd_left (dvd x g i) _) (dvd_mul_of_dvd_left (dvd x h j) _) sp pg ph
  apply locked_hit (by norm_num) _ (by omega) hit
  have : (p:ℝ) ≤ 4 := by exact_mod_cast ub
  linarith only [this]

end
end Erdos287.Scheme14ThreeGrid
