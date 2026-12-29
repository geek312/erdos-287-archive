import Erdos287PrimeTheory.Scheme17MovingRows
import Erdos287PrimeTheory.Scheme17MovingBounds

/-! Clipping a disjoint union of shell intervals before the Möbius expansion. -/
namespace Erdos287PrimeTheory.Fusion
open Finset Real Filter
open ArithmeticFunction hiding log
open OAI.LargePrimeGaps
open scoped ArithmeticFunction.Moebius Classical

noncomputable section
set_option maxHeartbeats 950000

namespace Moving

variable {c : ℝ} {J N U B t r : ℕ} {P : ℕ → Prop}

/-- The intervals are in the last cofactor. Their endpoints are independent
of the short divisor introduced on expanding the Vaughan coefficient. -/
def Pieces (N J : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ I : Finset (ℕ × ℕ), I.card ≤ J ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ioc i.1 i.2) (Ioc j.1 j.2)) ∧
    (∀ s ∈ Icc 1 N, P s ↔ ∃ i ∈ I, s ∈ Ioc i.1 i.2)

def region (c : ℝ) (N U t : ℕ) (P : ℕ → Prop) :=
  ∑ m ∈ Icc 1 N, if P (m/t) then rhoPlus c N m * layer U t m else 0

theorem all_pieces : Pieces N 1 (fun _ => True) := by
  refine ⟨{(0,N)},le_rfl,?_,?_⟩
  · simp
  intro s hs
  obtain ⟨l,u⟩ := mem_Icc.mp hs
  exact ⟨fun _ => ⟨(0,N),mem_singleton_self _,mem_Ioc.mpr ⟨l,u⟩⟩,fun _ => trivial⟩

theorem lower_pieces (N U : ℕ) : Pieces N 1 (fun s => U < s) := by
  refine ⟨{(U,N)},le_rfl,?_,?_⟩
  · simp
  intro s hs
  simp [mem_Ioc,(mem_Icc.mp hs).2]

theorem region_as_strip (c : ℝ) (N U : ℕ) (tp : 0 < t) (l u : ℕ) :
    region c N U t (fun s => s ∈ Ioc l u) =
      strip c N U t (t*l) (min N (t*u)) := by
  have eq : (Icc 1 N).filter (fun m => m ∈ Ioc (t*l) (t*u)) =
      Ioc (t*l) (min N (t*u)) := by
    ext m
    simp only [mem_filter,mem_Icc,mem_Ioc,le_min_iff]
    omega
  rw [region,strip,← eq,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases d : t ∣ m
  · have iff : m/t ∈ Ioc l u ↔ m ∈ Ioc (t*l) (t*u) := by
      rw [mem_Ioc,mem_Ioc]
      conv_rhs => rw [← Nat.mul_div_cancel' d]
      rw [Nat.mul_lt_mul_left tp,mul_le_mul_iff_right₀ tp]
    simp only [iff]
  simp [layer,d]

theorem region_bound (h : Estimates c N U B) (row : ShortRow N t)
    (shape : Pieces N J P) :
    |region c N U t P| ≤ J * (3 * gain N B * wt t) := by
  obtain ⟨I,hI,apart,cover⟩ := shape
  have eq : region c N U t P = ∑ i ∈ I, region c N U t (fun s => s ∈ Ioc i.1 i.2) := by
    unfold region
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    by_cases d : t ∣ m
    · have ds : m/t ∈ Icc 1 N := mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd d) (mem_Icc.mp hm).1,
          (Nat.div_le_self _ _).trans (mem_Icc.mp hm).2⟩
      by_cases mem : P (m/t)
      · obtain ⟨i,hi,hs⟩ := (cover _ ds).mp mem
        rw [if_pos mem,sum_eq_single_of_mem i hi,if_pos hs]
        intro j hj ne
        exact if_neg fun hj' => disjoint_left.mp (apart j hj i hi ne) hj' hs
      rw [if_neg mem]
      exact (sum_eq_zero fun i hi => if_neg
        fun hs => mem ((cover _ ds).mpr ⟨i,hi,hs⟩)).symm
    simp [layer,d]
  rw [eq]
  have gn := gain_nn (B:=B) h.logBound
  have tn := wt_nonneg t
  calc
    _ ≤ ∑ _ ∈ I, 3 * gain N B * wt t := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [region_as_strip c N U row.1]
      exact strip_bound h row (min_le_left _ _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) (by positivity)

theorem selected_eq (c : ℝ) (N U t r : ℕ) (P : ℕ → Prop) :
    column c N t (selected U r P) = -(μ r:ℝ) * region c N U t P := by
  rw [column,region,Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases d : t ∣ m <;> by_cases z : P (m/t) <;> simp [selected,layer,d,z]
  ring

theorem selected_bound (h : Estimates c N U B) (row : ShortRow N t)
    (shape : Pieces N J P) :
    |column c N t (selected U r P)| ≤ J * (3 * gain N B * wt t) := by
  rw [selected_eq,abs_mul,abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mu_bound r)).trans (region_bound h row shape)

theorem selected_empty (none : ∀ s : ℕ, t*s ≤ N → ¬P s) :
    column c N t (selected U r P) = 0 := by
  apply sum_eq_zero
  intro m hm
  split
  next d =>
    have no := none (m/t) (by rw [Nat.mul_div_cancel' d]; exact (mem_Icc.mp hm).2)
    simp [selected,no]
  · rfl

end Moving

end
end Erdos287PrimeTheory.Fusion
