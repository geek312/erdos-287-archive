import Erdos287PrimeTheory.Scheme17MovingStrip

/-! Rearranging the actual sieve rows and both terms of the Vaughan identity. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open ArithmeticFunction hiding log
open OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

noncomputable section
set_option maxHeartbeats 950000

namespace Moving

open scoped ArithmeticFunction.zeta

variable {U N D m : ℕ} {c : ℝ}

def column (c : ℝ) (N t : ℕ) (f : ℕ → ℤ) : ℝ :=
  ∑ m ∈ Icc 1 N, if t ∣ m then rhoPlus c N m * f (m/t) else 0

def initial (U r s : ℕ) : ℤ :=
  smallMu U r * ((if s = 1 then 2 else 0) - short U s)

def selected (U r : ℕ) (P : ℕ → Prop) (s : ℕ) : ℤ :=
  if P s then μ r * (-short U s) else 0

theorem divisors_cut {A : Type*} [AddCommMonoid A] (f : ℕ → A) (mp : 0 < m) (mn : m ≤ N) :
    ∑ d ∈ m.divisors, f d = ∑ d ∈ Icc 1 N, if d ∣ m then f d else 0 := by
  have eq : (Icc 1 N).filter (fun d => d ∣ m) = m.divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,mp.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 mp,
      (Nat.le_of_dvd mp h.1).trans mn⟩,h.1⟩⟩
  rw [← sum_filter,eq]

theorem mass_columns (N : ℕ) (c : ℝ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℤ) :
    mass (Icc 1 N) c N (applyRow w f) =
    ∑ D ∈ Icc 1 N, (w D * (μ D:ℝ)) * column c N D (f D) := by
  unfold mass column
  simp only [Finset.mul_sum]
  rw [sum_comm (s:=Icc 1 N) (t:=Icc 1 N)]
  apply sum_congr rfl
  intro m hm
  obtain ⟨mp,mn⟩ := mem_Icc.mp hm
  rw [applyRow,divisors_cut _ mp mn,Finset.mul_sum]
  apply sum_congr rfl
  intro D _
  by_cases z : rhoPlus c N m = 0
  · simp [z]
  by_cases dv : D ∣ m
  · have co : D.Coprime (m/D) := Nat.coprime_of_squarefree_mul (by
      rw [Nat.mul_div_cancel' dv]; exact (rho_factor z (dvd_refl m)).2)
    rw [if_pos dv,if_pos dv,if_pos co]
    ring
  · simp [dv]

theorem column_divisors (c : ℝ) (N D : ℕ) (F : ℕ → ℕ → ℤ) :
    column c N D (fun m => ∑ r ∈ m.divisors, F r (m/r)) =
      ∑ r ∈ Icc 1 N, column c N (D*r) (F r) := by
  unfold column
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨mp,mn⟩ := mem_Icc.mp hm
  by_cases dv : D ∣ m
  · have kp := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dv) mp
    dsimp only
    rw [if_pos dv,divisors_cut _ kp ((Nat.div_le_self _ _).trans mn),Int.cast_sum,Finset.mul_sum]
    refine sum_congr rfl fun r _ => ?_
    by_cases dr : r ∣ m/D
    · rw [if_pos dr,if_pos ((Nat.dvd_div_iff_mul_dvd dv).mp dr),Nat.div_div_eq_div_mul]
    · simp [dr,← Nat.dvd_div_iff_mul_dvd dv]
  rw [if_neg dv]
  symm
  exact sum_eq_zero fun r _ => if_neg fun h => dv (dvd_trans (dvd_mul_right D r) h)

theorem initial_formula (U k : ℕ) :
    shortPart U k = ∑ r ∈ k.divisors, initial U r (k/r) := by
  let H := smallMu U
  have cut : ∑ a ∈ k.divisors with a ≤ U^2, (H*H) a =
      (H * (H * ζ)) k := by
    rw [← mul_assoc,coe_mul_zeta_apply,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split
    · rfl
    next large => exact (truncated_support (lt_of_not_ge large)).symm
  have unit : H k = ∑ r ∈ k.divisors, H r * (if k/r=1 then 1 else 0) := by
    conv_lhs => rw [← mul_one H,mul_apply,Nat.sum_divisorsAntidiagonal
      (fun r s => H r * (1:ArithmeticFunction ℤ) s)]
    simp only [ArithmeticFunction.one_apply]
  rw [shortPart,cut,mul_apply,Nat.sum_divisorsAntidiagonal (fun r s => H r * (H * ζ) s)]
  change 2 * H k - _ = _
  rw [unit,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [initial,show H = smallMu U by rfl,coe_mul_zeta_apply,short,sum_filter]
  have mon : ∑ d ∈ (k/r).divisors, smallMu U d =
      ∑ d ∈ (k/r).divisors, if d ≤ U then μ d else 0 := rfl
  rw [mon]
  split <;> ring

theorem block_formula (C : Cut) (hU : 1 ≤ C.U) (D k : ℕ) (P : ℕ → ℕ → Prop) :
    block C D k P =
      ∑ r ∈ k.divisors, selected C.U r (fun s => C.U < r ∧ C.U < s ∧ P r s) (k/r) := by
  rw [block,sum_filter,Nat.sum_divisorsAntidiagonal (fun r s =>
    if C.U < r ∧ C.U < s then if P r s then μ r * beta C.U s else 0 else 0)]
  refine sum_congr rfl fun r _ => ?_
  rw [selected,beta_formula,short]
  by_cases ok : C.U < r ∧ C.U < k/r
  · have neq : k/r ≠ 1 := by omega
    simp [ok.1,ok.2,neq]
  rw [if_neg ok,if_neg (fun H => ok ⟨H.1,H.2.1⟩)]

end Moving

end
end Erdos287PrimeTheory.Fusion
