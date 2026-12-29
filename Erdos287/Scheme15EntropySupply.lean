import Erdos287.Scheme15EntropyRoom
import Erdos287.Scheme15GridQuantity

/-! The entropy proof begins with raw hits, before any exclusion.
Only the analytic sampling threshold is needed to construct the list. -/
namespace Erdos287.Scheme15
open Real Finset Scheme14 Scheme14Entropy Scheme12FarCDF
open Scheme12ExplicitFar (tower)
open Scheme14ThreeGrid
noncomputable section
set_option maxHeartbeats 1800000

theorem sampling_only {u t U h M : ℕ} (sm : U ≤ tower u) (le : t ≤ u)
    (roomy : 2^(u+10) ≤ tower h) (big : 2^tower h ≤ M) :
    U*(tower t+0+1) ≤ M := by
  have l : tower t+0+1 ≤ 2^(2^u+1) := by
    have a := Scheme14NineGrid.tower_mono le
    rw [pow_succ]
    have p := tower_pos u
    unfold tower at *
    omega
  refine (Nat.mul_le_mul sm l).trans ?_
  unfold tower at sm
  change 2^(2^u) * 2^(2^u+1) ≤ _
  rw [← pow_add]
  refine (raise_two ?_).trans big
  rw [pow_add] at roomy
  have p : 0 < (2:ℕ)^u := pow_pos (by decide) _
  omega

theorem Candidates.witness {K D M : ℕ} {a : ℝ} (w : Candidates K D a M)
    (ha : 1 < a*exp 1) (mp : 0 < M) :
    Witness (max D 256) K (factor K) M := by
  obtain ⟨b,bp,Z,sz,f⟩ := w
  have dv {z : ℕ} (hz : z ∈ Z) : b+1 ∣ z+1 := by
    obtain ⟨_,_,_,q,_,_,_,e,_⟩ := f z hz
    exact ⟨q,e⟩
  refine ⟨Z,sz,?_,?_⟩
  · intro z hz hw
    have u : b+1 ∣ 1 := by simpa using Nat.dvd_sub (dv hw) (dv hz)
    exact (by omega : b+1 ≠ 1) (Nat.eq_one_of_dvd_one u)
  intro z hz
  obtain ⟨lo,hi,p,q,pp,qp,hz,hz',l,r⟩ := f z hz
  have ld : D ≤ 3*max D 256 := (le_max_left _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨?_,hi,p,q,pp,qp,⟨b,hz.trans (Nat.mul_comm _ _)⟩,⟨b+1,hz'.trans (Nat.mul_comm _ _)⟩,
    l.trans_le (Nat.mul_le_mul_right _ ld),r.trans_le (Nat.mul_le_mul_right _ ld)⟩
  rw [div_lt_iff₀ (exp_pos _)]
  have pM : 0 < (M:ℝ) := by exact_mod_cast mp
  linarith only [mul_lt_mul_of_pos_right ha pM,mul_le_mul_of_nonneg_right lo (exp_pos 1).le]

theorem from_z_pos {h M : ℕ} (big : 2^tower h ≤ M) : 0 < M :=
  (pow_pos (by decide : 0 < (2:ℕ)) _).trans_le big

theorem entropy_three_supply {M : ℕ}
    (s : ∀ A : Fin 3 × Fin (2^120) → ℕ, (∀ z, 0 < A z) → Function.Injective A →
      (∀ z, A z ≤ tower 10000) → ∀ N ≥ tower 40000, Scheme15Trial.Good 1 A N)
    (big : 2^tower 502 ≤ M) :
    Pack (3*2^120) (factor (3*2^120)/2) M := by
  obtain ⟨δ,L,dp,sb,x,lim⟩ := Scheme15Grid.three_array
  have hp := (by decide : 0 < 4).trans_le dp
  have ne := pow_pos (by decide : (0:ℕ)<2) 120
  have up := dp.trans (unit x ne)
  have sm := lim.trans (Scheme14NineGrid.tower_mono (by decide : 623 ≤ 240000))
  have trial := s (slopes x) (positive x hp) (injective x hp)
    (cap x ne lim (by decide))
  have onset := sampling_only (t:=40000) sm (by decide) (upper_power (by decide : 30 ≤ 502)) big
  have hk : ((3*2^120:ℕ):ℝ) ≤ dy 5000 := by
    refine le_trans ?_ (dy_mono (by decide : 122 ≤ 5000))
    norm_num [dy]
  have mp := from_z_pos big
  refine entropy_cutoff_replacement ((by decide : 2 ≤ 256).trans (le_max_right _ _))
    (factor_pos _) (entropy_room (by decide) big sb hk)
    (Candidates.witness (a:=4998/10000) ?_ (by linarith [exp_one_gt_d9]) mp)
  refine candidates (U:=U x) (t:=40000) (d:=1) (D:=L) x.site up hp sm (by decide)
    onset ?_ ?_ trial
  · intro g i
    exact ⟨(x.bounds g i).1,(x.bounds g i).2,bound x g i,
      dvd_mul_of_dvd_left (dvd x g i) _⟩
  intro g h gh _ i j
  let a := 2*(h.val-g.val)
  have l : 2 ≤ a := by unfold a; omega
  have u : a ≤ 4 := by unfold a; omega
  refine ⟨a,l,by omega,?_,?_⟩
  · have : (a:ℝ) ≤ 4 := by exact_mod_cast u
    linarith only [this]
  have spec := x.spec g h gh i j
  dsimp only [position] at spec
  rw [show (h.val-g.val)*(2*δ) = a*δ by unfold a; ring] at spec
  exact spec

end
end Erdos287.Scheme15

