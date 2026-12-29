import verification.Scheme13CenteredBridge

/-! Alternative parameters below *both* split-root cutoffs. This does
not assume the availability of a dispersion estimate at these exponents. -/
namespace Erdos287.Scheme13Aligned
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open Scheme11Product Scheme13ContractedBridge Scheme13Joint Scheme13Average
open Scheme13CenteredBridge Scheme13GroupFiniteness
open private finite26 from Erdos287.Scheme13GroupFiniteness
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem cutoffs :
    (0:ℝ) < 5396/10000 ∧ (0:ℝ) < 1/3201 ∧
    (5396/10000:ℝ) + 1/2500 = 27/50 ∧
    (5396/10000:ℝ) = 1349*(1/2500) ∧ (2:ℝ)*(1/3201) < 1/1600 := by norm_num

theorem certificate :
    Pass (26*2^16000000) (5396/10000) (1/3201) 3464 (370645/100000) := by
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_of_original
    (h : ContractedUpperStripDispersion 26 (2^16000000) (5396/10000) (1/3201)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  exact finite26 (r:=16000000) rfl (by norm_num [dyadicFloor]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨3464,370645/100000,by norm_num,by norm_num,by norm_num,certificate⟩ h

theorem finite_of_cover
    (h : Cover (Scheme11TwentySix.slopes (2^16000000)) Scheme13FixedTrials.sample
      (5396/10000) (1/3201) 100 2503) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  exact via26 (r:=16000000) (μ:=3464) (β:=370645/100000) rfl (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) certificate (by norm_num [enlarged]) h

theorem finite_of_one_sided_mean
    (h : WindowMean (Scheme11TwentySix.slopes (2^16000000)) Scheme13FixedTrials.sample
      (5396/10000) (1/3201) 100 2503) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite_of_cover (cover (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _)
    (cap (r:=16000000) rfl (by decide) (by norm_num [dyadicFloor]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) h)

theorem finite_of_mean
    (h : Cesaro (Scheme11TwentySix.slopes (2^16000000)) Scheme13FixedTrials.sample
      (5396/10000) (1/3201)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply finite_of_cover
  apply cover_of_average (by decide)
  exact average_of_cesaro (cap (r:=16000000) rfl (by decide) (by norm_num [dyadicFloor]))
    certificate (by norm_num) (by decide) h

end
end Erdos287.Scheme13Aligned
