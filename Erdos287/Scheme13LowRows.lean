import Erdos287.Scheme13Strip

namespace Erdos287.Scheme13LowRows
open Finset Real Erdos287GapTheory.AffineSieve LocalModel Scheme10Far Scheme11Grouped
open Scheme12Fibers Scheme13SignedRows Scheme13Packets Scheme13Endpoint Scheme13Strip
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ}
  {i j : ι} {P T K x : ℕ} {R : RosserCut} {l : (ι → ℕ) → ℝ}

def lower (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K x : ℕ) : Batch (Quad ι) where
  rows := (marked T P i j ×ˢ marked T P i j ×ˢ Icc 1 ⌊R.D⌋₊ ×ˢ ({1} : Finset ℕ)).filter
    fun v => raw R v.2.2.1 ≠ 0 ∧ allowed v.1 v.2.1 P v.2.2.1 ∧
      low x (A i * modulus v.1 v.2.1 P v.2.2.1)
  base := A i*P
  part := qpart
  residue v := res A v.1 v.2.1 i j P v.2.2.1
  x := x
  weight v := l v.1 * l v.2.1 * aggregate R K v.2.2.1

theorem identify (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K x : ℕ) :
    signed (lower A l i j P T R K x) = side false A l i j P T R K x := by
  unfold signed
  dsimp only [lower]
  rw [Finset.sum_filter]
  simp only [sum_product,sum_singleton,qpart,Nat.lcm_one_right,
    side,pairRows,rows,portion,modulus,Nat.mul_assoc,Bool.false_eq_true,if_false]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun t _ => ?_
  by_cases ht : raw R t = 0
  · have e : aggregate R K t = 0 := by
      rw [recover,Scheme12ContractedRosser.coeff,show Chen.LinearSieve.rosserCoefficient
        R.P R.z true R.D t = 0 from ht,zero_mul]
    simp [ht,e]
  · simp only [ht,ne_eq,not_false_eq_true,true_and]
    split <;> simp

theorem info {v : Quad ι} (h : v ∈ (lower A l i j P T R K x).rows) :
    Active i j T P v := by
  rcases v with ⟨d,e,t,u⟩
  simp only [lower,mem_filter,mem_product,mem_singleton] at h
  obtain ⟨⟨hd,he,_,rfl⟩,ht,ok,_⟩ := h
  have sf := (modulus_specs (v:=(d,e)) (mem_filter.mp hd).1 (mem_filter.mp he).1 ok.1).1
  have st := Scheme12ContractedRosser.supported_squarefree R ht
  simp only [Active,qpart,Nat.lcm_one_right]
  exact ⟨hd,he,ok,(Nat.squarefree_mul ok.2.2.symm).mpr ⟨sf,st⟩⟩

theorem bounded {B : ℝ} (s : System A P) (ne : i ≠ j) (h2 : 2 < x) (hlog : 2 ≤ log x)
    (hb : 0 ≤ B) (hl : ∀ d ∈ marked T P i j, |l d| ≤ B) (R : RosserCut) (K : ℕ) :
    Bounded (3*Fintype.card ι) (B^2) (lower A l i j P T R K x) := by
  refine ⟨⟨h2,hlog⟩,Nat.mul_pos (s.slope _) s.pos,sq_nonneg B,?_,?_⟩
  · intro v hv
    have fs := (info hv).2.2.2
    rcases v with ⟨d,e,t,u⟩
    simp only [lower,mem_filter,mem_product,mem_singleton] at hv
    obtain ⟨⟨hd,he,ht,rfl⟩,_,ok,lo⟩ := hv
    have r := match_row s ne hd he (mem_Icc.mp ht).1 ok
    refine ⟨fs,?_⟩
    simp only [lower,qpart,Nat.lcm_one_right,Nat.mul_assoc]
    exact ⟨lo,r.1,r.2.1⟩
  · intro q
    let F := lower A l i j P T R K x
    let S := F.rows.filter (fun v => F.part v = q)
    have act (v) (hv : v ∈ S) : Active i j T P v := info (mem_filter.mp hv).1
    have mult : (S.card:ℝ) ≤ ((3*Fintype.card ι:ℕ):ℝ)^q.primeFactors.card := by
      exact_mod_cast multiplicity S act (fun v hv => (mem_filter.mp hv).2)
    refine le_trans (sum_le_card_nsmul _ _ (B^2) ?_) ?_
    · intro v hv
      have u := act v hv
      have hr : |aggregate R K v.2.2.1| ≤ 1 := by
        rw [recover]
        exact Scheme12ContractedRosser.coeff_bound _ (fun p =>
          ⟨(Scheme12WellFactorableCollapse.retain_bounds K p).1.le,
            (Scheme12WellFactorableCollapse.retain_bounds K p).2⟩) _
      simp only [lower,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) hr).trans
        ((mul_le_mul (hl _ u.1) (hl _ u.2.1) (abs_nonneg _) hb).trans_eq (pow_two B).symm)
    · rw [nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left mult (sq_nonneg B)

end
end Erdos287.Scheme13LowRows
