import Erdos287.Scheme11EntropyLock

namespace Erdos287.Scheme12Packing
open Finset Filter Real Scheme11Truncation
open scoped Topology Classical
noncomputable section

def v (M : ℕ) : ℝ := (log (log M) + log (log (log M))) / log M

theorem v_scales : Tendsto v atTop (𝓝 0) ∧
    Tendsto (fun M : ℕ => (M:ℝ)*v M) atTop atTop ∧
    Tendsto (fun M : ℕ => v M / rate M) atTop (𝓝 1) := by
  have mt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lt := tendsto_log_atTop.comp mt
  have ll := tendsto_log_atTop.comp lt
  have q : Tendsto (fun n => rate n) atTop (𝓝 0) := by
    simpa [Function.comp_def,rate] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp lt
  have r : Tendsto (fun n : ℕ => log (log (log n)) / log (log n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ll
  have eq : ∀ᶠ n : ℕ in atTop, v n = (1 + log (log (log n)) / log (log n)) * rate n := by
    filter_upwards [ll.eventually_gt_atTop 0] with n hn
    change 0 < log (log n) at hn
    unfold v rate
    rw [← mul_div_assoc]
    congr 1
    field_simp
  have e : Tendsto (fun n : ℕ => (1:ℝ) + log (log (log n)) / log (log n)) atTop (𝓝 1) := by
    simpa using r.const_add 1
  refine ⟨?_,?_,?_⟩
  · have t := e.mul q
    rw [mul_zero] at t
    apply t.congr'
    filter_upwards [eq] with n hn using hn.symm
  · refine tendsto_atTop_mono' atTop ?_ ll
    filter_upwards [ll.eventually_ge_atTop 1,lt.eventually_gt_atTop 0,eventually_gt_atTop 0]
      with n hn ht hp
    change 1 ≤ log (log n) at hn
    change 0 < log (n:ℝ) at ht
    change log (log n) ≤ (n:ℝ)*v n
    rw [v,← mul_div_assoc,le_div_iff₀ ht,mul_comm]
    exact mul_le_mul ((log_le_sub_one_of_pos (by exact_mod_cast hp : 0 < (n:ℝ))).trans
      (by linarith : (n:ℝ)-1 ≤ n)) (le_add_of_nonneg_right (log_nonneg hn)) (by linarith) (by positivity)
  · apply e.congr'
    filter_upwards [eq,scales 0] with M he hs
    have hr := hs.2.2.2.2.1
    rw [he,mul_div_cancel_right₀ _ hr.ne']

def safe (M : ℕ) (H : Finset ℕ) : Prop :=
  ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → Disjoint H A

def Band (M : ℕ) (a b t : ℝ) (H : Finset ℕ) : Prop :=
  (∀ n ∈ H, a*M < (n:ℝ) ∧ (n:ℝ) ≤ b*M) ∧
  t*(b-a)*M*rate M ≤ (H.card:ℝ) ∧ safe M H

def Loss (M : ℕ) (x : ℝ) (H : Finset ℕ) : Prop :=
  (∀ n ∈ H, exp (-1)*M + 1 ≤ (n:ℝ) ∧ n ≤ M) ∧
  x ≤ (∑ n ∈ H, (1:ℝ)/n) ∧
  (1-2*exp (-1))*M*x ≤ (∑ n ∈ H, (1-exp (-1)*M/(n:ℝ))) ∧ safe M H

theorem pack {n M : ℕ} {b : ℕ → ℝ} {t : ℝ} {H : ℕ → Finset ℕ}
    (hm : 0 < (M:ℝ)) (hr : 0 < rate M) (ht : 0 < t)
    (hb : StrictMono b) (hb0 : exp (-1) < b 0) (hbn : b n = 1)
    (hgap : exp (-1)*M + 1 ≤ b 0 * M)
    (h1 : t ≤ ∑ i ∈ range n, (b (i+1)-b i) / b (i+1))
    (h2 : (1-2*exp (-1))*t ≤ ∑ i ∈ range n, (b (i+1)-b i)*(1-exp (-1)/b i))
    (hH : ∀ i ∈ range n, Band M (b i) (b (i+1)) t (H i)) :
    Loss M (t*t*rate M) ((range n).biUnion H) := by
  have low (i : ℕ) := hb0.trans_le (hb.monotone (Nat.zero_le i))
  have pos (i : ℕ) := (exp_pos _).trans (low i)
  have dis : (↑(range n) : Set ℕ).PairwiseDisjoint H := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro m hmi hmj
    have I := (hH i hi).1 m hmi
    have J := (hH j hj).1 m hmj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (J.1.trans_le (I.2.trans (mul_le_mul_of_nonneg_right (hb.monotone h) hm.le))).false
    · exact (I.1.trans_le (J.2.trans (mul_le_mul_of_nonneg_right (hb.monotone h) hm.le))).false
  refine ⟨?_,?_,?_,?_⟩
  · intro m h
    obtain ⟨i,hi,hm'⟩ := mem_biUnion.mp h
    obtain ⟨l,u⟩ := (hH i hi).1 m hm'
    have up := hb.monotone (show i+1 ≤ n from mem_range.mp hi)
    rw [hbn] at up
    refine ⟨(hgap.trans (mul_le_mul_of_nonneg_right (hb.monotone (Nat.zero_le i)) hm.le)).trans l.le,?_⟩
    exact_mod_cast u.trans (mul_le_of_le_one_left hm.le up)
  · rw [sum_biUnion dis]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ht.le) hr.le).trans ?_
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hp : 0 < b (i+1) * M := mul_pos (pos _) hm
    calc
      _ = t*(b (i+1)-b i)*M*rate M * (1/(b (i+1)*M)) := by
        have := pos (i+1)
        field_simp
      _ ≤ (H i).card * (1/(b (i+1)*M)) :=
        mul_le_mul_of_nonneg_right (hH i hi).2.1 (by positivity)
      _ = ∑ _m ∈ H i, 1/(b (i+1)*M) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun m h => one_div_le_one_div_of_le
        ((mul_pos (pos i) hm).trans ((hH i hi).1 m h).1) ((hH i hi).1 m h).2
  · rw [sum_biUnion dis]
    have r := mul_le_mul_of_nonneg_right h2
      (show 0 ≤ t*M*rate M by positivity)
    refine le_trans (le_of_eq (by ring : (1-2*exp (-1))*M*(t*t*rate M) =
      (1-2*exp (-1))*t*(t*M*rate M))) (r.trans ?_)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have p := pos i
    have c := sub_nonneg.mpr ((div_le_one p).mpr (low i).le)
    calc
      _ = t*(b (i+1)-b i)*M*rate M * (1-exp (-1)/b i) := by ring
      _ ≤ (H i).card * (1-exp (-1)/b i) := mul_le_mul_of_nonneg_right (hH i hi).2.1 c
      _ = ∑ _m ∈ H i, (1-exp (-1)/b i) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun m h => sub_le_sub_left ?_ _
        have lo := ((hH i hi).1 m h).1
        rw [div_le_div_iff₀ ((mul_pos p hm).trans lo) p]
        simpa only [mul_assoc,mul_left_comm,mul_comm] using
          mul_le_mul_of_nonneg_left lo.le (exp_pos (-1)).le
  · intro A ha hmax
    refine disjoint_left.mpr fun m hh hma => ?_
    obtain ⟨i,hi,hmi⟩ := mem_biUnion.mp hh
    exact disjoint_left.mp ((hH i hi).2.2 A ha hmax) hmi hma

end
end Erdos287.Scheme12Packing
