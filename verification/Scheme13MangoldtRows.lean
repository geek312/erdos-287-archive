import verification.Scheme13VectorWeight
import verification.Scheme13RationalShift

/-! For an upper pair moment we can work directly with von Mangoldt
weights. The prime-power terms have the correct sign before expansion. -/
namespace Erdos287.Scheme13MangoldtRows
open Finset Real Erdos287GapTheory.AffineSieve LocalModel Scheme10Far Scheme11Grouped
open Scheme12WellFactorableCollapse (retain retain_bounds)
open Scheme12AuxRows Scheme13Thinning Scheme13Packets Scheme13SignedRows
open Scheme13RationalShift Scheme13Strip Scheme13VectorWeight
open ArithmeticFunction hiding log
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ}
  {P T L U t N : ℕ} {d e : ι → ℕ} {i j : ι}

def weighted (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T L U : ℕ) (R : RosserCut) (K : ℕ) :=
  pairRows l i j P T R K (fun d e t => row A d e i j P t L U vonMangoldt)

set_option maxHeartbeats 1200000 in
omit [DecidableEq ι] in
theorem expand (A : ι → ℕ) (s : Finset (ι → ℕ)) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P L U : ℕ) (R : RosserCut) (K : ℕ) :
    (∑ n ∈ Icc L U, presieve P n * weight A s l n * vonMangoldt (form A i n) *
      Scheme12ContractedRosser.contracted R (retain K) (form A j n)) =
    rows s l R K (fun d e t => row A d e i j P t L U vonMangoldt) := by
  have cut (n : ℕ) := finite_eval R (retain K) (show form A j n ≠ 0 from Nat.succ_ne_zero _)
  simp_rw [quadratic_expansion,Finset.mul_sum,Finset.sum_mul,cut,Finset.mul_sum]
  unfold rows
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [recover]
  dsimp only [row]
  rw [sum_filter,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [lcm_conditions,cell,lcms,presieve]
  split_ifs <;> simp_all
  ring


theorem majorant (s : System A P) (l : (ι → ℕ) → ℝ) (i j : ι) (U : ℕ)
    (R : RosserCut) (K : ℕ) (hT : T ≤ L) (hR : R.z ≤ L+1)
    (hl : N ≤ L) (hn : 1 < (N:ℝ)) :
    (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n *
      prime (form A i n) * prime (form A j n)) * log N ≤ weighted A l i j P T L U R K := by
  refine (mul_le_mul_of_nonneg_right (majorize s l i j R K hT hR U)
    (log_pos hn).le).trans ?_
  rw [← marked_arithmetic]
  unfold weighted pairRows
  rw [← expand,Finset.sum_mul]
  refine sum_le_sum fun n hm => ?_
  have h : prime (form A i n) * log N ≤ vonMangoldt (form A i n) := by
    by_cases a : (form A i n).Prime
    · rw [prime,if_pos a,one_mul,vonMangoldt_apply_prime a]
      apply log_le_log (by linarith)
      exact_mod_cast (hl.trans (mem_Icc.mp hm).1).trans
        ((Nat.le_mul_of_pos_left n (s.slope i)).trans (Nat.le_succ _))
    · rw [prime,if_neg a,zero_mul]
      exact vonMangoldt_nonneg
  have h1 : 0 ≤ presieve P n * weight A (marked T P i j) l n := by
    unfold presieve weight
    split <;> positivity
  have h2 := Scheme12ContractedRosser.contracted_nonneg R
    (fun p => ⟨(retain_bounds K p).1.le,(retain_bounds K p).2⟩) (form A j n)
  rw [mul_right_comm _ _ (log _),mul_assoc _ _ (log _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h h1) h2

def incidenceClass (A v : ι → ℕ) (i j : ι) (P t h : ℕ) : Prop :=
  h ≡ 1 [MOD A i * P] ∧ (∀ a, shifted (A i) (A a) (v a) h) ∧ shifted (A i) (A j) t h

def psi (A v : ι → ℕ) (i j : ι) (P t X : ℕ) : ℝ :=
  ∑ h ∈ Ioc 0 X, if incidenceClass A v i j P t h then vonMangoldt h else 0

def change (A v : ι → ℕ) (i j : ι) (P t X : ℕ) : ℝ :=
  if t.Coprime P ∧ t.Coprime (q v) then
    psi A v i j P t X - (X:ℝ) / (A i * (P.totient:ℝ) * ((q v).totient * (t.totient:ℝ)))
  else 0

def factor (a P L U : ℕ) := (((a*U+1:ℕ):ℝ) - (a*L:ℕ)) / ((a:ℝ)*P.totient)

theorem row_difference (s : System A P) (ne : i ≠ j)
    (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j) (ht : 0 < t)
    (ok : allowed d e P t) (hu : L ≤ U) :
    row A d e i j P t L U vonMangoldt =
      psi A (lcms d e) i j P t (A i*U+1) - psi A (lcms d e) i j P t (A i*L) := by
  rw [(match_row s ne hd he ht ok).2.2,Finset.sum_filter]
  have h : A i * L ≤ A i * U+1 := (Nat.mul_le_mul_left _ hu).trans (Nat.le_succ _)
  rw [psi,psi,← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (A i*L)) h,
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl),add_sub_cancel_left]
  apply sum_congr rfl
  intro z hz
  have a := residue_law s ne hd he ht ok
    (Nat.zero_lt_of_lt (mem_Ioc.mp hz).1)
  rw [if_congr a rfl rfl]
  rfl

theorem row_identity (s : System A P) (ne : i ≠ j)
    (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j) (ht : 0 < t) (hu : L ≤ U) :
    row A d e i j P t L U vonMangoldt =
      factor (A i) P L U * density d e P t +
      if compatible (lcms d e) then
        change A (lcms d e) i j P t (A i*U+1) - change A (lcms d e) i j P t (A i*L)
      else 0 := by
  by_cases ok : allowed d e P t
  · have v : t.Coprime P ∧ t.Coprime (q (lcms d e)) := ok.2
    rw [row_difference s ne hd he ht ok hu,density,if_pos ok,if_pos ok.1,
      change,change,if_pos v,if_pos v,factor]
    change _ = _ * (1 / (((q (lcms d e)).totient:ℝ)*t.totient)) + _
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · obtain ⟨d₀,d₁,d₂⟩ := mem_filter.mp hd
    obtain ⟨e₀,e₁,e₂⟩ := mem_filter.mp he
    have no := (row_transform s d₀ e₀ ne (by simp [lcms,d₁,e₁]) (by simp [lcms,d₂,e₂]) ht).2
    rw [no ok,density,if_neg ok,mul_zero,zero_add]
    split_ifs with hc
    · have v : ¬(t.Coprime P ∧ t.Coprime (q (lcms d e))) := fun h => ok ⟨hc,h⟩
      simp [change,v]
    · rfl


end
end Erdos287.Scheme13MangoldtRows
