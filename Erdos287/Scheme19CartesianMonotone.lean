import Erdos287.Scheme19CartesianMode
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000


open Scheme17Fixed Scheme18Assembly Scheme16Dispersion Scheme15Rough MeasureTheory
variable {F : ℕ} [NeZero F] {X a d D : ℕ} {β α t δ : ℝ} {z z' : ℂ}

theorem avg_increase (le : d ≤ D) {R : ℝ} (h : Residual F δ d X R) :
    ∃ R', Residual F δ D X R' ∧ R ≤ R' := by
  rcases h with h|⟨k,f,V,H,r,s,u,p,g,e⟩
  · exact ⟨R,Or.inl h,le_rfl⟩
  refine ⟨_,Or.inr ⟨k,f,V,H,r,s,u,p,g,rfl⟩,?_⟩
  rw [e]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (Scheme17Density.tau_one (mem_Icc.mp (mem_filter.mp hi).1).1) le)
    (norm_nonneg _)

theorem cell_increase (m : ℕ)
    (cmp : ‖z'‖ * (log X)^a / X ≤ ‖z‖ * (log X)^(a+m) / X)
    (estimate : IntegralEstimate (Coefficients β α t X) F β α t δ (a+m) d X z) :
    IntegralEstimate (Coefficients β α t X) F β α t δ a (8*m+d) X z' := by
  obtain ⟨e,R,Ω,mS,μ,P,b,w,en,r,ok,mn,mi,fi,budget,u⟩ := estimate
  obtain ⟨R',r',le⟩ := avg_increase (Nat.le_add_left d (8*m)) r
  refine ⟨e,R',Ω,mS,μ,P,b,w,en,r',ok,mn,mi,fi,budget,?_⟩
  have nn : 0 ≤ log (X:ℝ) := by
    by_cases x : X=0
    · simp [x]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  apply (pow_le_pow_left₀ (by positivity) cmp 8).trans
  rw [show 8*a+(8*m+d)=8*(a+m)+d by omega]
  exact u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le le_rfl) le_rfl) (by positivity)))

theorem empty_extraction (p : Strip β α t) (hl : 1 ≤ log X)
    (small : ‖z‖ * log X ^ a / X ≤ 1) :
    IntegralEstimate (Coefficients β α t X) F β α t δ a d X z := by
  let u := σ β α t β - Scheme15Poly.i α t
  have dom : Domain β α t 0 β :=
    ⟨le_rfl,p.ap.le,by unfold Scheme15Poly.i;linarith [p.bl,p.ap,p.tp],le_rfl⟩
  have env : Envelope β α t (2*0+u-σ β α t β) :=
    ⟨0,β,β-u,u,dom,Or.inl ⟨_,3,⟨le_rfl,le_rfl,by unfold u;ring⟩,le_rfl,Or.inl rfl,Or.inl rfl⟩⟩
  have nn := zero_lt_one.trans_le hl
  let w : Empty → ℝ := fun _ => 0
  refine ⟨_,0,Empty,⊥,0,Empty.elim,w,w,env,Or.inl rfl,fun i => i.elim,
    fun i => i.elim,integrable_zero _ _ _,integrable_zero_measure,?_,?_⟩
  · rw [integral_zero_measure];positivity
  rw [integral_zero_measure]
  exact (pow_le_one₀ (by positivity) small).trans (le_add_of_nonneg_right (by positivity))

theorem mode_averaging {k : ℕ} {B : Sites (Fin k) → ℕ} {P j : ℕ} {V : Finset (ℕ × ℕ)}
    {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}
    (p : Strip β α t) (xp : 1 ≤ X) (hl : 1 ≤ log X)
    (w : ∀ b ∈ strictInteriorBoxes X j, ∃ c : ℝ,
      Nonempty (Separated (level (β-c) X) (level c X) f 0 ⌊level β X⌋₊) ∧
      ∀ x y, ModeSupported (level (β-c) X) x → ModeSupported (level c X) y →
      IntegralEstimate (Coefficients β α t X) F β α t δ (a+(boxPower j+2)) d X
        (mode B P X V g α t j b ⌊level β X⌋₊ x y))
    (ne : ¬IntegralEstimate (Coefficients β α t X) F β α t δ a (8*(boxPower j+2)+d) X z) :
    |∑ b ∈ strictInteriorBoxes X j, cell B P X V g β f α t j b| ≤
      (4^8*16:ℝ)*‖z‖/log X := by
  have lp := zero_lt_one.trans_le hl
  have h := strict_count hl j
  let Y := ‖z‖/log X^(boxPower j+2)
  have yp : 0 ≤ Y := by unfold Y;positivity
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ ∈ strictInteriorBoxes X j, 16*log X*Y)
  · apply sum_le_sum
    intro b hb
    obtain ⟨c,⟨S⟩,v⟩ := w b hb
    apply mode_transfer S p xp hl yp
    intro x y sx sy
    refine le_of_not_gt fun bad => ne (cell_increase (boxPower j+2) ?_ (v x y sx sy))
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [pow_add,mul_comm (‖z‖)]
    have bh := (div_lt_iff₀ (by positivity : 0 < log X ^ (boxPower j+2))).mp bad
    rw [←mul_assoc _ (log X ^ a), mul_comm _ (log X ^ a),mul_assoc]
    exact mul_le_mul_of_nonneg_left bh.le (by positivity)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 16*log X*Y)).trans
  unfold Y
  rw [pow_add]
  exact le_of_eq (by field_simp)

end
end Erdos287.Scheme19Rect
