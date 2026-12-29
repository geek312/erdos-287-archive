import Erdos287PrimeTheory.EbadiSquare

namespace Erdos287PrimeTheory.Fusion
open Finset ArithmeticFunction Chen
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- The cube switch p³ ≥ Y represents precisely p ≥ (2N)^(37/100). -/
def Y (N : ℕ) := ⌈(2*(N:ℝ))^(111/100:ℝ)⌉₊

theorem le_switch {N : ℕ} (n : 0 < N) : 2*N ≤ Y N := by
  have h : (1:ℝ) ≤ 2*N := by exact_mod_cast (show 1 ≤ 2*N by omega)
  unfold Y
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_mul]
  exact_mod_cast (Real.self_le_rpow_of_one_le h (by norm_num : (1:ℝ) ≤ 111/100)).trans
    (Nat.le_ceil _)

def upper (N m : ℕ) : ℝ := if rough N m then 1-(charge (Y N) m:ℝ)/2 else 0
def triple (N m : ℕ) : Prop := rough N m ∧ Squarefree m ∧ switched (Y N) m = true
def ind (p : Prop) : ℝ := if p then 1 else 0
def T₁ (N : ℕ) (w : ℕ → ℝ) := ∑ q ∈ band N, w (companion q)
def triples (N : ℕ) := ∑ q ∈ band N, ind (triple N (companion q))
def T₂ (N : ℕ) (w : ℕ → ℝ) := ∑ q ∈ band N, w (companion q)*(μ (companion q):ℝ)

theorem chen_projector {m N : ℕ} (hm : 1 < m) (hn : m < Y N)
    {w : ℝ} (hw : w ≤ upper N m) :
    w - w*(μ m:ℝ) ≤ 2*ind m.Prime + ind (triple N m) +
      ind (rough N m ∧ ¬Squarefree m) := by
  have mu : (0:ℝ) ≤ 1-(μ m:ℝ) := by
    rcases moebius_eq_or m with h|h|h <;> simp [h]
  have major := mul_le_mul_of_nonneg_right hw mu
  have nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
  by_cases r : rough N m
  · rw [upper, if_pos r] at major
    have ch : (0:ℝ) ≤ charge (Y N) m := by positivity
    by_cases sq : Squarefree m
    · have hb := chen_pointwise (m:=m) (X:=Y N) (by omega) hn
      have rep : repeated m = false := by
        simp [repeated,(Nat.squarefree_iff_nodup_primeFactorsList (by omega : m ≠ 0)).mp sq]
      by_cases pr : m.Prime
      · rw [moebius_apply_prime pr] at major ⊢
        simp only [Int.cast_neg, Int.cast_one] at major ⊢
        rw [show ind m.Prime = 1 by simp [ind,pr]]
        linarith [nonneg (triple N m),nonneg (rough N m ∧ ¬Squarefree m)]
      by_cases a : almost m = true
      · have h : cardFactors m ≤ 2 := by simpa [almost,cardFactors_apply] using a
        have ne : cardFactors m ≠ 1 := mt cardFactors_eq_one_iff_prime.mp pr
        have one : μ m = 1 := by
          rw [moebius_apply_of_squarefree sq]
          rcases (show cardFactors m = 0 ∨ cardFactors m = 2 by omega) with h|h <;> norm_num [h]
        rw [one,Int.cast_one]
        linarith [nonneg m.Prime,nonneg (triple N m),nonneg (rough N m ∧ ¬Squarefree m)]
      have val : (μ m:ℝ) = 1 ∨ (μ m:ℝ) = -1 := by
        exact_mod_cast (moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr sq))
      by_cases sw : switched (Y N) m = true
      · simp [a,rep,sw] at hb
        have h : (1:ℝ) ≤ charge (Y N) m := by exact_mod_cast (show 1 ≤ charge (Y N) m by omega)
        rw [show ind (triple N m) = 1 by simp [ind,triple,r,sq,sw]]
        rcases val with v|v <;> rw [v] at major ⊢ <;> linarith [nonneg m.Prime,nonneg (rough N m ∧ ¬Squarefree m)]
      · simp [a,rep,sw] at hb
        have h : (2:ℝ) ≤ charge (Y N) m := by exact_mod_cast hb
        have h0 := mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-(charge (Y N) m:ℝ)/2 ≤ 0) mu
        linarith [nonneg m.Prime,nonneg (triple N m),nonneg (rough N m ∧ ¬Squarefree m)]
    · rw [moebius_eq_zero_of_not_squarefree sq, Int.cast_zero] at major ⊢
      rw [show ind (rough N m ∧ ¬Squarefree m) = 1 by simp [ind,r,sq]]
      linarith [nonneg m.Prime,nonneg (triple N m)]
  · rw [upper, if_neg r] at major
    linarith [nonneg m.Prime,nonneg (triple N m),nonneg (rough N m ∧ ¬Squarefree m)]

theorem chen_mobius_master (N : ℕ) (n : 0 < N) (w : ℕ → ℝ)
    (hw : ∀ q ∈ band N, w (companion q) ≤ upper N (companion q)) :
    (T₁ N w - triples N - T₂ N w)/2 - (2*(N:ℝ))^(8/9:ℝ) ≤ (primePairSet N).card := by
  have h := sum_le_sum (s:=band N) (fun q hq => by
    have p := (mem_filter.mp hq).2.two_le
    have b := (mem_Ioc.mp (mem_filter.mp hq).1).2
    exact chen_projector (m:=companion q) (by unfold companion; omega)
      ((show companion q < 2*N by unfold companion; omega).trans_le (le_switch n)) (hw q hq))
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have count (p : ℕ → Prop) [DecidablePred p] :
      ∑ q ∈ band N, ind (p q) = ((band N).filter p).card := by
    calc
      _ = ∑ _q ∈ (band N).filter p, (1:ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro q _
        by_cases h : p q <;> simp [ind,h]
      _ = _ := by simp
  rw [count (fun q => (companion q).Prime),
    count (fun q => rough N (companion q) ∧ ¬Squarefree (companion q))] at h
  have eq : ((band N).filter fun q => (companion q).Prime) = primePairSet N := by
    ext; simp [band,primePairSet,companion,and_assoc]
  rw [eq] at h
  change T₁ N w - T₂ N w ≤ 2*((primePairSet N).card:ℝ) + triples N + (bad N).card at h
  linarith [ninth_square_error N n]

end
end Erdos287PrimeTheory.Fusion
