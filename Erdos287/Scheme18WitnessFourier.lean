import Erdos287.Scheme18WitnessBoxes
import Erdos287.Scheme15FiberFourier
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

theorem divisor_rectangle (L U : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ t ∈ Ioc L U, ∑ z ∈ t.divisorsAntidiagonal, F z.1 z.2) =
      ∑ r ∈ Icc 1 U, ∑ s ∈ Icc 1 U,
        (if L < r*s ∧ r*s ≤ U then (1:ℂ) else 0) * F r s := by
  rw [sum_sigma']
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [←sum_product',←sum_filter]
  refine sum_bij' (fun z _ => z.2) (fun z _ => ⟨z.1*z.2,z⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t,r,s⟩ hz
    obtain ⟨a,b⟩ := mem_sigma.mp hz
    have rs : r*s = t := (Nat.mem_divisorsAntidiagonal.mp b).1
    have h : L < t ∧ t ≤ U := mem_Ioc.mp a
    have rp : 0 < r*s := by omega
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right rp,
      (Nat.le_of_dvd (by omega : 0<t) ⟨s,rs.symm⟩).trans h.2⟩,
      mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left rp,
      (Nat.le_of_dvd (by omega : 0<t) ⟨r,rs.symm.trans (mul_comm _ _)⟩).trans h.2⟩⟩,?_⟩
    simpa only [rs] using h
  · rintro ⟨r,s⟩ hz
    have h : L < r*s ∧ r*s ≤ U := (mem_filter.mp hz).2
    exact mem_sigma.mpr ⟨mem_Ioc.mpr h,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,(Nat.zero_le L |>.trans_lt h.1).ne'⟩⟩
  · rintro ⟨t,r,s⟩ hz
    have rs : r*s = t := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hz).2).1
    subst t;rfl
  · intros;rfl
  · intros;rfl

structure Separated (R S : ℝ) (f : ℕ → ℝ) (L U : ℕ) where
  I : Type
  [inst : Fintype I]
  v : I → ℝ
  left : I → ArithmeticFunction ℝ
  right : I → ArithmeticFunction ℝ
  mass : ∑ i, |v i| ≤ 1
  lc : ∀ i, Scheme9.Supported R (left i) ∧ Scheme9.OneBounded (left i)
  rc : ∀ i, Scheme9.Supported S (right i) ∧ Scheme9.OneBounded (right i)
  eqv : ∀ t, f t = ∑ i, v i * (left i * right i) t
  w : ZMod (2*U+1) → ℂ
  a : ZMod (2*U+1) → ℕ → ℂ
  b : ZMod (2*U+1) → ℕ → ℂ
  wm : (∑ h, ‖w h‖) ≤ 4*(1 + Real.log (2*U+1 : ℕ))
  ab : ∀ h r, ‖a h r‖ ≤ 1
  bb : ∀ h s, ‖b h s‖ ≤ 1
  cut : ∀ r s : ℕ, r ≤ U → 0 < s →
    (if L < r*s ∧ r*s ≤ U then (1:ℂ) else 0) = ∑ h, w h * a h r * b h s

theorem separation_exists {R S : ℝ} {L U : ℕ} {f : ℕ → ℝ} (r : 1 ≤ R) (s : 1 ≤ S)
    (lu : L ≤ U) (main : MainWeight (R*S) f) : Nonempty (Separated R S f L U) := by
  obtain ⟨I,i,v,l,z,m,c,d,e⟩ := main.2 R S r s rfl
  obtain ⟨w,a,b,y,p,q,h⟩ := Scheme15Repair.finite_fourier_separation U L U lu
  exact ⟨⟨I,v,l,z,m,c,d,e,w,a,b,y,p,q,h⟩⟩

variable {R S : ℝ} {L U : ℕ} {f : ℕ → ℝ}
attribute [local instance] Separated.inst

def Separated.expand (D : Separated R S f L U) (F : ℕ → ℝ) : ℂ :=
  ∑ i, ∑ h, ∑ r ∈ Icc 1 U, ∑ s ∈ Icc 1 U,
    (D.v i:ℂ) * D.w h * (D.a h r * D.left i r) * (D.b h s * D.right i s) * F (r*s)

theorem Separated.exact (D : Separated R S f L U) (F : ℕ → ℝ) :
    (↑(∑ t ∈ Ioc L U, f t * F t):ℂ) = D.expand F := by
  simp only [D.eqv,Complex.ofReal_sum,sum_mul,Complex.ofReal_mul,ArithmeticFunction.mul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let G := fun r s => (D.v i:ℂ) * ((D.left i r:ℂ) * D.right i s) * F (r*s)
  apply Eq.trans _ (Eq.trans (divisor_rectangle L U G) _)
  · refine sum_congr rfl fun t _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun z hz => ?_
    unfold G
    rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]
  · symm
    rw [sum_comm]
    refine sum_congr rfl fun r hr => ?_
    rw [sum_comm]
    refine sum_congr rfl fun s hs => ?_
    rw [D.cut r s (mem_Icc.mp hr).2 (mem_Icc.mp hs).1,sum_mul]
    exact sum_congr rfl fun _ _ => by unfold G;ring

end
end Erdos287.Scheme18Witness

