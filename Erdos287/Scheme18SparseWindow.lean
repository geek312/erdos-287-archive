import Erdos287.Scheme18SparseCRT
import Erdos287.Scheme7EdgeOnlyConstellation

namespace Erdos287.Scheme18Sparse
open Finset Scheme5 Scheme11GroupLimits Scheme14Retention
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
variable {G m d : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    {A : Fin G × Fin m → ℕ} {μ β a C : ℝ}

variable {E : Finset (Edge G m)} {Δ : ℕ}

open Scheme7
open private window_bounds exclude_prime from Erdos287.Scheme7EdgeOnlyConstellation
variable {v : Fin G × Fin m → ℕ} {N U M n D : ℕ}

def Spaced (E : Finset (Edge G m)) (v : Fin G × Fin m → ℕ) (Δ : ℕ) :=
  ∀ e ∈ E, 2999 * Δ ≤ 1000 * gap v e ∧ 1000 * gap v e ≤ 8001 * Δ

theorem slope_positive (geom : geometric E v) (dp : 0 < D)
    (multiple : ∀ i, v i ∣ D) (i : Fin G × Fin m) : 0 < slopes v D i :=
  Nat.div_pos (Nat.le_of_dvd dp (multiple i)) (geom.1 i)

theorem adjacent_data (geom : geometric E v) (dp : 0 < D)
    (multiple : ∀ i, v i ∣ D) {e : Edge G m} (he : e ∈ E) :
    ∃ k s : ℕ, 0 < k ∧ k < s ∧ k * slopes v D e.1 = s ∧
      (k+1) * slopes v D e.2 = s ∧ gap v e * s = D := by
  obtain ⟨lt,k,hk⟩ := geom.2 e he
  have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ geom.1 e.1)
  have hk' : v e.2 = gap v e * (k+1) := by
    rw [Nat.mul_succ,←hk]
    unfold gap
    omega
  let s := k * slopes v D e.1
  have ds : gap v e * s = D := by
    unfold s slopes
    rw [←Nat.mul_assoc,←hk,Nat.mul_div_cancel' (multiple _)]
  have eq : (k+1)*slopes v D e.2 = s := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < gap v e from Nat.sub_pos_of_lt lt)
    rw [ds,←Nat.mul_assoc,←hk']
    exact Nat.mul_div_cancel' (multiple _)
  refine ⟨k,s,kp,?_,rfl,eq,ds⟩
  have h := Nat.mul_le_mul_left (k+1) (slope_positive geom dp multiple e.2)
  rw [Nat.mul_one,eq] at h
  exact h

theorem scale_bounds {s q : ℕ} (hp : 0 < Δ)
    (lo : 2999*Δ ≤ 1000*q) (hi : 1000*q ≤ 8001*Δ)
    (eq : q*s = U*(3*Δ)) :
    3000*U ≤ 8001*s ∧ 2999*s ≤ 3000*U := by
  have l := Nat.mul_le_mul_right s lo
  have h := Nat.mul_le_mul_right s hi
  rw [Nat.mul_assoc,Nat.mul_assoc 1000,eq,Nat.mul_left_comm U,Nat.mul_comm U Δ] at l
  rw [Nat.mul_assoc,eq,Nat.mul_left_comm U,Nat.mul_comm U Δ,Nat.mul_assoc 8001] at h
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_left_comm,Nat.mul_left_comm Δ 8001]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_left_comm,Nat.mul_left_comm Δ 3000]
    omega

/-- The exclusion window uses geometry only at the retained edges.
No global ordered array, or spacing at any other pair, is required. -/
theorem sparse_excludes_max (geom : geometric E v) (up : 0 < U)
    (multiple : ∀ i, v i ∣ U*(3*Δ)) (step : 0 < Δ) (space : Spaced E v Δ)
    (ht : BThreshold (3*U) < N) (hn : n ∈ elevenWindow N)
    {e : Edge G m} (he : e ∈ E) (pair : primePair (slopes v (U*(3*Δ))) e n)
    (hlo : 101 * (U*N) ≤ 100 * M) (hhi : 1000 * M ≤ 1014 * (U*N)) :
    ¬ ExceptionalMax M := by
  rintro ⟨B,hB,rfl⟩
  have dp : 0 < U*(3*Δ) := by positivity
  obtain ⟨k,s,_,hk,hka,hkb,ds⟩ := adjacent_data geom dp multiple he
  obtain ⟨lo,hi⟩ := space e he
  obtain ⟨hs,hs'⟩ := scale_bounds step lo hi ds
  obtain ⟨hN,hshort⟩ := mem_Ioc.mp hn
  obtain ⟨low,high⟩ := window_bounds up hk ht hs hs' hN (by omega) hlo hhi
  have small := min_bound_36790 hB
  rcases hB.gap_le_two (s*n+k) (by omega) high with left | right
  · apply exclude_prime hB up ht hN (slope_positive geom dp multiple e.1) hhi pair.1 _ left
    use k
    rw [←hka]
    ring
  · apply exclude_prime hB up ht hN (slope_positive geom dp multiple e.2) hhi pair.2 _ right
    use k+1
    rw [←hkb]
    ring

end
end Erdos287.Scheme18Sparse

