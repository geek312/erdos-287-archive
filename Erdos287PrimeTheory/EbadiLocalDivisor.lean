import Erdos287PrimeTheory.EbadiLocalMinor
import Erdos287PrimeTheory.EbadiLocalBlocks
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

open TauCeti AddCircle

def divisorWeight (D : ℕ) (w : ℕ → ℝ) (m : ℕ) :=
  ∑ d ∈ Icc 1 D, if d ∣ m then w d else 0

theorem divisor_fourier (D u v : ℕ) (w : ℕ → ℝ) (α : ℝ) :
    weighted (Ioc u v) (divisorWeight D w) (α:Circle₁) = divisorBlock D u v w α := by
  have phase (m : ℕ) : (fourier (m:ℤ) (α:Circle₁):ℂ) = expTwoPiI (m*α) := by
    rw [fourier_coe_apply,TauCeti.expTwoPiI_def]
    push_cast
    congr 1;ring
  change (∑ m ∈ Ioc u v, (divisorWeight D w m:ℂ)*fourier (m:ℤ) (α:Circle₁)) = _
  simp only [phase,divisorWeight,Complex.ofReal_sum,sum_mul,divisorBlock]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have dp : 0 < d := (mem_Icc.mp hd).1
  have eq : ((Ioc u v).filter fun m => d ∣ m) = (Ioc (u/d) (v/d)).image (fun k => k*d) := by
    ext m
    simp only [mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨l,r⟩,⟨k,rfl⟩⟩
      rw [mul_comm] at l r ⊢
      exact ⟨k,⟨(Nat.div_lt_iff_lt_mul dp).mpr l,(Nat.le_div_iff_mul_le dp).mpr r⟩,rfl⟩
    · rintro ⟨k,⟨l,r⟩,rfl⟩
      exact ⟨⟨(Nat.div_lt_iff_lt_mul dp).mp l,(Nat.le_div_iff_mul_le dp).mp r⟩,dvd_mul_left ..⟩
  have inj : Function.Injective (fun k => k*d) := fun _ _ e => Nat.eq_of_mul_eq_mul_right dp e
  calc
    _ = ∑ m ∈ (Ioc u v).filter (fun m => d ∣ m), (w d:ℂ)*expTwoPiI (m*α) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      split <;> simp
    _ = _ := by
      rw [eq,sum_image (fun _ _ _ _ e => inj e),Finset.smul_sum]
      simp only [Nat.cast_mul,mul_assoc,Complex.real_smul]

def arcs (H : ℕ) (R : ℝ) : Set Circle₁ :=
  ⋃ r : ℚ, ⋃ (_ : (r.den:ℝ) ≤ R), Metric.closedBall ((r:ℝ):Circle₁) (R/H)

theorem measurable_arcs (H : ℕ) (R : ℝ) : MeasurableSet (arcs H R) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => Metric.isClosed_closedBall.measurableSet

theorem local_minor {D H N : ℕ} {R : ℝ} (dp : 1 ≤ D) (rp : 1 ≤ R)
    (dR : (D:ℝ) ≤ H/R) (hN : H ≤ N) (n₂ : 2 ≤ N)
    (w : ℕ → ℝ) (hw : ∀ d ∈ Icc 1 D, |w d| ≤ 1) (j : ℕ)
    (x : Circle₁) (hx : x ∉ arcs H R) :
    ‖weighted (S N H j) (divisorWeight D w) x‖ ≤ 288*((H:ℝ)/R)*log N := by
  obtain ⟨α,_,rfl⟩ := AddCircle.eq_coe_Ico x
  have minor : Minor H R α := by
    intro r b
    by_contra! u
    apply hx
    refine Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨b,?_⟩⟩
    rw [Metric.mem_closedBall,dist_eq_norm]
    change ‖((α-(r:ℝ):ℝ):Circle₁)‖ ≤ _
    exact (show ‖((α-(r:ℝ):ℝ):Circle₁)‖ ≤ |α-r| from QuotientAddGroup.norm_mk_le_norm).trans u
  let u := 2*base N H j
  let v := min (2*N) (u+3*H)
  have eq : S N H j = Ioc u v := by
    ext m
    rw [S,mem_filter,mem_Icc,mem_Ioc]
    unfold v u base
    omega
  rw [eq,divisor_fourier]
  exact minor_bound dp rp dR hN n₂ (min_le_right _ _) w hw minor

end
end Erdos287PrimeTheory.EbadiLocal

