import Erdos287PrimeTheory.Scheme18MobiusDisk

namespace Erdos287PrimeTheory.Fusion
open OAI.LargePrimeGaps Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 2200000

def muSeq (n : ℕ) : ℂ := (μ n:ℂ)

theorem muSeq_norm (n : ℕ) : ‖muSeq n‖ ≤ 1 := by
  rw [muSeq,Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

theorem mu_LSeries {s : ℂ} (hs : 1 < s.re) : LSeries muSeq s = 1/riemannZeta s := by
  have z := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at z
  exact (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)).mpr (by rw [mul_comm];exact z)

theorem Gmu_identity {s : ℂ} (hs : 1 < s.re) :
    LSeries muSeq s / (s*(s+1)) = Gmu s := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  rw [mu_LSeries hs,Gmu,muKernel,poleRemovedL,if_pos rfl,
    DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
  congr 1
  have hn := sub_ne_zero.mpr hs1
  field_simp

theorem Gmu_zero_at_one : Gmu 1 = 0 := by simp [Gmu,muKernel]

theorem mu_mellin {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    rieszSum muSeq x = mellinInv σ Gmu (1/x) := by
  have h : LSeriesSummable muSeq (σ:ℂ) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by simpa using hσ)
  rw [← rieszSum_mellinInv hσ.le hx muSeq h]
  unfold mellinInv
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Gmu_identity (by simpa using hσ)]

end
end Erdos287PrimeTheory.Fusion

