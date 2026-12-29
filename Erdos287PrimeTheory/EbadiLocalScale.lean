import Erdos287PrimeTheory.EbadiLocalBlocks
import Erdos287PrimeTheory.EbadiLocalKernel
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

def scaled (N H : ℕ) (b : ℝ) (j : ℕ) := 2*(base N H j:ℝ)/b

theorem scaled_geometry {N H : ℕ} {b : ℝ} (hp : 0 < H) (fit : 4*H ≤ N) (bp : 0 < b) :
    (∀ j ∈ blocks N H, 3*H/b ≤ scaled N H b j ∧ scaled N H b j ≤ 6*N/b) ∧
    ∀ i ∈ blocks N H, ∀ j ∈ blocks N H, i+2 ≤ j →
      scaled N H b i+3*H/b < scaled N H b j := by
  constructor
  · intro j hj
    have f := (Nat.lt_div_iff_mul_lt hp).mp (mem_range.mp hj)
    unfold scaled
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast
      (show 3*H ≤ 2*base N H j by unfold base;omega)) bp.le,
      div_le_div_of_nonneg_right (by exact_mod_cast
      (show 2*base N H j ≤ 6*N by unfold base;omega)) bp.le⟩
  · intro i _ j _ hij
    unfold scaled
    rw [←add_div]
    apply div_lt_div_of_pos_right _ bp
    have t := Nat.mul_le_mul_right H hij
    rw [add_mul] at t
    exact_mod_cast (show 2*base N H i+3*H < 2*base N H j by unfold base;omega)

theorem scaled_mobius {ψ : ℝ} (mrt : MRTShortMobiusUniformity ψ)
    {ε A : ℝ} (ep : 0 < ε) (ap : 0 < A) :
    ∃ C Y₀ : ℝ, 0 < C ∧ ∀ (N H : ℕ) (b : ℝ), 0 < H → 4*H ≤ N → 0 < b →
      Y₀ ≤ 6*N/b → (6*N/b)^(ψ+ε) ≤ 6*H/b →
      ∑ j ∈ blocks N H, peak (segment (scaled N H b j) (3*H/b)) mu ^ 2 ≤
        C*((N:ℝ)*H/b^2)/(log (6*N/b))^(2*A) := by
  obtain ⟨C,cp,u⟩ := mobius_average mrt ep ap
  obtain ⟨Y₀,f⟩ := eventually_atTop.mp u
  refine ⟨18*C,Y₀,by positivity,?_⟩
  intro N H b hp fit bp y r
  obtain ⟨dom,sep⟩ := scaled_geometry hp fit bp
  have hi : 2*(3*H/b) ≤ 6*N/b := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (show 2*(3*H) ≤ 6*N by omega)) bp.le
  refine (f _ y _ (by positivity) (by convert r using 1;ring) hi _ _ dom sep).trans_eq ?_
  congr 1
  ring

end
end Erdos287PrimeTheory.EbadiLocal

