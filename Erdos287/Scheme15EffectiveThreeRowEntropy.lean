import Erdos287.Scheme15EntropySupply
import Erdos287.Scheme15TrialThree

/-! Two applications of the same discrete trial. The first goes through
the entropy bound on admissible primes. The second excludes each
candidate separately and retains the entire lower bound. -/
namespace Erdos287.Scheme15
open Real Scheme14 Scheme14Entropy Scheme14ThreeAError
open Scheme12ExplicitFar (tower)
noncomputable section

theorem three_row_effective_entropy_Z502 (g : ExplicitDistribution) :
    (∀ M : ℕ, 2^tower 502 ≤ M →
      Pack (3*2^120) (factor (3*2^120)/2) M) ∧
    ∀ M : ℕ, ExceptionalMax M → M < 2^tower 502 := by
  have packs (M : ℕ) (h : 2^tower 502 ≤ M) :=
    entropy_three_supply (fun _ hp hi hs _ hn =>
      Scheme15Trial.three g rfl hn hp hi hs) h
  refine ⟨packs,?_⟩
  intro M ex
  exact lt_of_not_ge fun big => pack_excludes (half_pos (factor_pos _))
    (from_z_pos big) (packs M big) ex

theorem three_full_count (g : ExplicitDistribution) {M : ℕ} (big : 2^tower 502 ≤ M) :
    Pack (3*2^120) (factor (3*2^120)) M := by
  obtain ⟨D,_,bp,Z,sz,f⟩ := Scheme15Grid.three
    (fun _ hp hi hs _ hn => Scheme15Trial.three g rfl hn hp hi hs) big
  refine sub_pack (D:=D) bp sz le_rfl ?_
  intro z hz
  obtain ⟨lo,hi,p⟩ := f z hz
  refine ⟨?_,hi,p⟩
  rw [div_lt_iff₀ (exp_pos _)]
  have mp := (Nat.cast_pos.mpr (from_z_pos big) : (0:ℝ)<M)
  have h : 1 < 4998/10000*exp 1 := by linarith [exp_one_gt_d9]
  linarith only [mul_lt_mul_of_pos_right h mp,mul_le_mul_of_nonneg_right lo (exp_pos 1).le]

end
end Erdos287.Scheme15

