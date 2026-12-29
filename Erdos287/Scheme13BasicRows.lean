import Erdos287.Scheme13System
import Erdos287.Scheme12PairCost

/-! Two endpoint estimates for the same nonnegative weight.
For a single prime the auxiliary square can be taken at radius one. -/
namespace Erdos287.Scheme13BasicRows
open Finset Real Erdos287GapTheory ElliottHalberstamConjecture
open Erdos287GapTheory.AffineSieve LocalModel Scheme11Grouped
open Scheme12AuxRows Scheme12PairCost Scheme13System
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ}
  {P T L U : ℕ} {d e : ι → ℕ} {i : ι}

def spanLen (L U : ℕ) : ℝ := (U:ℝ)+1-L

theorem rounded (s : System A P) (hd : d ∈ support T P) (he : e ∈ support T P)
    (hLU : L ≤ U) :
    |Scheme11Single.row A d e P L U (fun _ => 1) -
      spanLen L U/P * ordinaryKernel d e| ≤ 1 := by
  have h := Scheme11Single.mass_transform s hd he
  by_cases hc : compatible (lcms d e)
  · obtain ⟨r,hr,hrow⟩ := h.1 hc
    rw [hrow,ordinaryKernel,if_pos hc]
    have hh := class_rounding (hLU.trans (Nat.le_succ U)) (Nat.zero_lt_of_lt hr) r
    rw [show Ico L (U+1) = Icc L U by ext; simp] at hh
    simpa [spanLen,jointMod,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh
  · rw [h.2 hc,ordinaryKernel,if_neg hc]; norm_num

theorem mass_error (s : System A P) (l : (ι → ℕ) → ℝ) (T : ℕ) (hLU : L ≤ U) :
    |(∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n) -
      spanLen L U/P * algebraic l ordinaryKernel T P| ≤
        (∑ d ∈ support T P, |l d|)^2 := by
  have h := Scheme11Single.transform_identity A l (support T P) P L U (fun _ => 1)
  simp only [mul_one] at h
  rw [h,algebraic,pow_two,sum_mul]
  simp_rw [Finset.mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  rw [mul_left_comm (spanLen L U / P), ← mul_sub,abs_mul, abs_mul]
  exact mul_le_of_le_one_right (by positivity) (rounded s hd he hLU)

open private interval_error from Erdos287.Scheme11GroupedSieve

theorem prime_row (s : System A P) (hd : d ∈ marked T P i i) (he : e ∈ marked T P i i)
    (hLU : L ≤ U) :
    |Scheme11Single.row A d e P L U (fun n => prime (form A i n)) -
      mainFactor (A i) P L U * primeKernel i d e| ≤ cost (A i) P L U d e 1 := by
  obtain ⟨d₀,di,_⟩ := mem_filter.mp hd
  obtain ⟨e₀,ei,_⟩ := mem_filter.mp he
  have hi : lcms d e i = 1 := by simp [lcms,di,ei]
  have h := Scheme11Single.single_transform s d₀ e₀ hi
  by_cases hc : compatible (lcms d e)
  · obtain ⟨r,hr,hc',law⟩ := h.1 hc
    have ok : allowed d e P 1 := ⟨hc,by simp,by simp⟩
    have hφ := totient_split s d₀ e₀ ok i
    simp only [modulus,mul_one,Nat.totient_one,
      (modulus_specs (v:=(d,e)) d₀ e₀ hc).2.2.2] at hφ
    have hh := interval_error ((Nat.mul_le_mul_left (A i) hLU).trans (Nat.le_succ _))
      (Nat.zero_lt_of_lt hr) hc'
    rw [law L U prime, primeKernel, if_pos ⟨hc,di,ei⟩,cost,if_pos ok]
    rw [hφ] at hh
    simpa only [Nat.succ_eq_add_one,mainFactor,modulus,mul_one,one_mul,Nat.cast_mul,Nat.cast_prod,div_eq_mul_inv,
      mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh
  · simp [h.2 hc,primeKernel,hc,cost,allowed]

theorem prime_algebraic (l : (ι → ℕ) → ℝ) (T P : ℕ) (i : ι) :
    algebraic l (primeKernel i) T P =
    ∑ d ∈ marked T P i i, ∑ e ∈ marked T P i i, l d*l e*primeKernel i d e := by
  unfold algebraic marked
  simp_rw [sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hd : d i = 1
  · simp only [hd,and_self,↓reduceIte]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e i = 1 <;> simp [he,primeKernel]
  · simp [primeKernel,hd]

theorem prime_error (s : System A P) (l : (ι → ℕ) → ℝ) (i : ι) (hT : T ≤ L) (hLU : L ≤ U) :
    |(∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n * prime (form A i n)) -
       mainFactor (A i) P L U * algebraic l (primeKernel i) T P| ≤
     totalCost l i i P T 1 (A i) L U := by
  have h := Scheme11Single.transform_identity A l (marked T P i i) P L U
    (fun n => prime (form A i n))
  have h' : (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n * prime (form A i n)) =
     ∑ n ∈ Icc L U, presieve P n * weight A (marked T P i i) l n * prime (form A i n) := by
    refine sum_congr rfl fun n hn => ?_
    by_cases hp : (form A i n).Prime
    · rw [erase_pair s l (hT.trans (mem_Icc.mp hn).1) hp hp]
    · simp [prime,hp]
  have one : Scheme11SelbergAux.coeff P 1 1 = 1 := by
    simp [Scheme11SelbergAux.coeff]
    exact div_self (Scheme11SelbergAux.mass_pos P (le_refl 1)).ne'
  rw [h',h,prime_algebraic,totalCost]
  simp only [Nat.floor_one,Icc_self,sum_singleton,one, mul_one, Nat.lcm_self]
  simp_rw [Finset.mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  rw [mul_left_comm (mainFactor _ _ _ _), ← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (prime_row s hd he hLU) (abs_nonneg _)

def size (K T P : ℕ) : ℝ := ((1+log T)^2)^K * (sieveMass P T)^K

def errScale (k a L U : ℕ) : ℝ :=
  ((a*U+1:ℕ):ℝ)/(log (a*U+1:ℕ))^k + ((a*L:ℕ):ℝ)/(log (a*L:ℕ))^k

theorem single_log_saving {θ : ℝ} (hθ : θ < 1/2) (k : ℕ) :
    ∃ c > (0:ℝ), ∀ {T P : ℕ} {i : ι} {L U : ℕ} {A : ι → ℕ}
      (y : (ι → ℕ) → ℝ), System A P → T ≤ L → L ≤ U →
      (∀ d∈support T P, |y d| ≤ 1) →
      Endpoint θ (A i) P T 1 (A i*U+1) → Endpoint θ (A i) P T 1 (A i*L) →
      |(∑ n ∈ Icc L U, common A T P y n * prime (form A i n)) -
         mainFactor (A i) P L U * algebraic (coefficients T P y) (primeKernel i) T P| ≤
       (size (Fintype.card ι) T P)^2*c*errScale k (A i) L U := by
  obtain ⟨c,hc,h⟩ := totalCost_log_saving (ι:=ι) hθ k
  refine ⟨c,hc,?_⟩
  intro T P i L U A y s hT hLU hy hu hd
  have mass : 0 ≤ sieveMass P T := sum_nonneg (fun _ _ => by positivity)
  have pos : 0 ≤ size (Fintype.card ι) T P := by unfold size; positivity
  refine (prime_error s (coefficients T P y) i hT hLU).trans ?_
  refine h _ (Nat.mul_pos (s.slope i) s.pos) le_rfl pos (fun d hmem => ?_) hu hd
  simpa only [one_mul,size] using
    coefficient_bound zero_le_one hy (mem_filter.mp hmem).1

end
end Erdos287.Scheme13BasicRows
