import Erdos287PrimeTheory.Scheme17MovingMoment

/-! Exact divisor expansion in the model, with the coprime main term separated. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open ArithmeticFunction hiding log
open OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

noncomputable section
set_option maxHeartbeats 950000

namespace Moving

variable {N t a s U m l u : ℕ} {c : ℝ}

def short (U s : ℕ) : ℤ := ∑ a ∈ s.divisors with a ≤ U, μ a

def layer (U t m : ℕ) : ℝ := if t ∣ m then (short U (m/t):ℝ) else 0

def strip (c : ℝ) (N U t l u : ℕ) : ℝ :=
  ∑ m ∈ Ioc l u, rhoPlus c N m * layer U t m

def admissible (U t : ℕ) :=
  (Icc 1 U).filter fun a => a.Coprime (2*t) ∧ Squarefree a

theorem layer_expand (U t : ℕ) (mp : 0 < m) :
    layer U t m = ∑ a ∈ Icc 1 U, if t*a ∣ m then (μ a:ℝ) else 0 := by
  rw [layer]
  split
  next div =>
    have sp : 0 < m/t := Nat.div_pos (Nat.le_of_dvd mp div) (Nat.pos_of_dvd_of_pos div mp)
    have eq : ((m/t).divisors.filter (· ≤ U)) = (Icc 1 U).filter (fun a => t*a ∣ m) := by
      ext a
      rw [mem_filter,mem_filter,mem_Icc,Nat.mem_divisors,← Nat.dvd_div_iff_mul_dvd div]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 sp,h.2⟩,h.1.1⟩,
        fun h => ⟨⟨h.2,sp.ne'⟩,h.1.2⟩⟩
    rw [short,eq,Int.cast_sum,sum_filter]
  next notdiv =>
    symm
    exact sum_eq_zero fun a _ => if_neg fun h => notdiv (dvd_trans (dvd_mul_right t a) h)

theorem rho_factor (ne : rhoPlus c N m ≠ 0) (d : t ∣ m) : Odd t ∧ Squarefree t := by
  have g : Odd m ∧ Squarefree m := by
    by_contra bad
    simp [rhoPlus,parityFactor,bad] at ne
  exact ⟨Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr g.1).of_dvd_left d),
    g.2.squarefree_of_dvd d⟩

theorem strip_support (l u : ℕ) (h : ¬(Odd t ∧ Squarefree t)) : strip c N U t l u = 0 := by
  apply sum_eq_zero
  intro m _
  by_cases ne : rhoPlus c N m = 0
  · simp [ne]
  simp [layer,show ¬t ∣ m from fun d => h (rho_factor ne d)]

theorem strip_expand (c : ℝ) (N U t l u : ℕ) :
    strip c N U t l u =
      ∑ a ∈ admissible U t, (μ a:ℝ)*∑ m ∈ Ioc l u with t*a ∣ m, rhoPlus c N m := by
  calc
    _ = ∑ m ∈ Ioc l u, ∑ a ∈ Icc 1 U,
          rhoPlus c N m * (if t*a ∣ m then (μ a:ℝ) else 0) := by
      refine sum_congr rfl fun m hm => ?_
      rw [← Finset.mul_sum,layer_expand U t ((Nat.zero_le l).trans_lt (mem_Ioc.mp hm).1)]
    _ = _ := by
      rw [sum_comm,admissible,sum_filter]
      refine sum_congr rfl fun a _ => ?_
      split
      next _ =>
        rw [sum_filter,Finset.mul_sum]
        exact sum_congr rfl fun m _ => by split <;> ring
      next bad =>
        refine sum_eq_zero fun m _ => ?_
        by_cases ne : rhoPlus c N m = 0
        · simp [ne]
        split
        next dvd =>
          obtain ⟨odd,sf⟩ := rho_factor ne dvd
          obtain ⟨co,_,sf'⟩ := Nat.squarefree_mul_iff.mp sf
          exact (bad ⟨Nat.coprime_mul_iff_right.mpr
            ⟨Nat.coprime_two_right.mpr (Nat.odd_mul.mp odd).2,co.symm⟩,sf'⟩).elim
        · ring

theorem coprime_restrict (U t : ℕ) :
    coprimeMain U t = ∑ a ∈ admissible U t, (μ a:ℝ)/Nat.totient a := by
  unfold coprimeMain admissible
  symm
  apply sum_subset
  · intro a h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  intro a ha miss
  have ns : ¬Squarefree a := fun sf =>
    miss (mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,sf⟩)
  simp [moebius_eq_zero_of_not_squarefree ns]

theorem strip_exact (c : ℝ) (N U t l u : ℕ) :
    strip c N U t l u =
      (((u:ℝ)-l)/log N) * (1/(t.totient:ℝ)) * coprimeMain U t +
      ∑ a ∈ admissible U t, (μ a:ℝ)*movingError c N (t*a) l u := by
  rw [strip_expand,coprime_restrict,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have co := (Nat.coprime_mul_iff_right.mp (mem_filter.mp ha).2.1).2.symm
  rw [movingError,Nat.totient_mul co,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Moving

end
end Erdos287PrimeTheory.Fusion
