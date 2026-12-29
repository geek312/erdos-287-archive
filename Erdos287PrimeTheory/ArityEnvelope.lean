import Erdos287PrimeTheory.Erdos287UpTo2e200
import Erdos287GapTheory.FiniteReduction

/-! Bounds on the largest denominator in terms of the number of summands.
The two logarithms are obtained by summing the one-step rectangle comparisons
for the integral of the decreasing function `1 / x`. -/
namespace Erdos287PrimeTheory

open Finset Erdos287GapTheory

theorem exceptional_arity_cutoffs {k M : ℕ} (h : Exceptional k M) :
    2 * 10^200 < k ∧ 2 * 10^200 + 1 < M := by
  obtain ⟨hk,n,hs,hf,h1,rfl,hgap⟩ := h
  have gap := (max_gap_le_iff n).mp hgap
  constructor
  · by_contra! small
    obtain ⟨i,hi⟩ := erdos287_arity_up_to_2e200 n hk small hs hf h1
    exact (by have := gap i; omega)
  · by_contra! small
    obtain ⟨i,hi⟩ := erdos287_unconditional_up_to_2e200 n hk hs hf small h1
    exact (by have := gap i; omega)

theorem exceptional_arity_excluded {k : ℕ} (h : k ≤ 2 * 10^200) :
    k ∉ ExceptionalLengths := by
  rintro ⟨M,hM⟩
  exact (not_lt_of_ge h) (exceptional_arity_cutoffs hM).1

private theorem tail_displacement {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (hs : StrictMono n) (hg : max_gap k n ≤ 2) (i : Fin k) :
    n i + (k-1-i.val) ≤ n ⟨k-1,by omega⟩ ∧
    n ⟨k-1,by omega⟩ ≤ n i + 2*(k-1-i.val) := by
  have step (d : ℕ) (hd : i.val + d < k) :
      n i + d ≤ n ⟨i.val+d,hd⟩ ∧ n ⟨i.val+d,hd⟩ ≤ n i + 2*d := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hp := ih (by omega)
      have hl := hs (show (⟨i.val+d,by omega⟩ : Fin k) < ⟨i.val+(d+1),hd⟩ from by
        change i.val+d < i.val+(d+1); omega)
      have hu := (max_gap_le_iff n).mp hg ⟨i.val+d,by omega⟩
      change n ⟨i.val+d+1,by omega⟩ - n ⟨i.val+d,by omega⟩ ≤ 2 at hu
      change n ⟨i.val+(d+1),hd⟩ - n ⟨i.val+d,by omega⟩ ≤ 2 at hu
      omega
  obtain ⟨hl,hu⟩ := step (k-1-i.val) (by omega)
  have heq : i.val+(k-1-i.val) = k-1 := by omega
  simpa only [heq] using And.intro hl hu

private theorem log_grid_sum (b d : ℝ) (k : ℕ) :
    (∑ i : Fin k, (Real.log (b+d*((i.val:ℝ)+1)) - Real.log (b+d*i.val))) =
      Real.log (b+d*k) - Real.log b := by
  have eq := sum_range_sub (fun j : ℕ => Real.log (b+d*j)) k
  rw [← Fin.sum_univ_eq_sum_range] at eq
  simpa using eq

/-- Every term lies to the left of the corresponding unit-width rectangle.
The strict inequality is the strict comparison with its logarithmic integral. -/
theorem exceptional_lower_log_envelope {k M : ℕ} (h : Exceptional k M) :
    Real.log (((M:ℝ)+1) / ((M:ℝ)-k+1)) < 1 := by
  have km := exceptional_length_le_max h
  obtain ⟨hk,n,hs,hf,h1,hM,hgap⟩ := h
  let b : ℝ := (M:ℝ)-k+1
  have hkm : (k:ℝ) ≤ M := by exact_mod_cast km
  have hb : 0 < b := by dsimp [b]; linarith
  have term (i : Fin k) :
      Real.log (b+1*((i.val:ℝ)+1)) - Real.log (b+1*i.val) < 1/(n i:ℝ) := by
    let x := b+(i.val:ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hnpos : 0 < (n i:ℝ) := by
      have hmin := hs.monotone (show (⟨0,by omega⟩ : Fin k) ≤ i from Nat.zero_le _)
      exact_mod_cast (show 0 < n i by omega)
    have disp := (tail_displacement hk hs hgap i).1
    rw [hM] at disp
    have dn : n i + k ≤ M + i.val + 1 := by omega
    have dn' : (n i:ℝ) + k ≤ (M:ℝ) + i.val + 1 := by exact_mod_cast dn
    have hn : (n i:ℝ) ≤ x := by dsimp [x,b]; linarith
    have ratio : 1 < (x+1)/x := (one_lt_div hx).mpr (by linarith)
    have hh := Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one ratio) (ne_of_gt ratio)
    rw [Real.log_div (by positivity) hx.ne'] at hh
    have eq : (x+1)/x-1 = 1/x := by field_simp; ring
    rw [eq] at hh
    simpa [x,add_assoc] using hh.trans_le (one_div_le_one_div_of_le hnpos hn)
  have : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  have H := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => term i)
  rw [log_grid_sum, (sum_reciprocals_rat_iff_real n).mp h1] at H
  rw [Real.log_div (by positivity) hb.ne']
  rwa [show b+1*(k:ℝ) = M+1 by dsimp [b]; ring] at H

/-- Step-two right-endpoint rectangles bound the harmonic sum from above. -/
theorem exceptional_upper_log_envelope {k M : ℕ} (h : Exceptional k M)
    (hspan : 2*(k:ℝ) < M) : 2 ≤ Real.log ((M:ℝ)/((M:ℝ)-2*k)) := by
  obtain ⟨hk,n,hs,hf,h1,hM,hgap⟩ := h
  let b : ℝ := (M:ℝ)-2*k
  have hb : 0 < b := sub_pos.mpr hspan
  have term (i : Fin k) : 2 * (1/(n i:ℝ)) ≤
      Real.log (b+2*((i.val:ℝ)+1)) - Real.log (b+2*i.val) := by
    let x := b+2*(i.val:ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hy : 0 < x+2 := by positivity
    have disp := (tail_displacement hk hs hgap i).2
    rw [hM] at disp
    have dn : M + 2*i.val + 2 ≤ n i + 2*k := by omega
    have dn' : (M:ℝ)+2*i.val+2 ≤ (n i:ℝ)+2*k := by exact_mod_cast dn
    have hn : x+2 ≤ (n i:ℝ) := by dsimp [x,b]; linarith
    have hh := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hh
    have eq : 1 - ((x+2)/x)⁻¹ = 2*(1/(x+2)) := by field_simp; ring
    rw [eq] at hh
    have endpt : b+2*((i.val:ℝ)+1) = x+2 := by dsimp [x]; ring
    rw [endpt]
    exact (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hy hn) (by norm_num)).trans hh
  have H := sum_le_sum (s:=univ) (fun i _ => term i)
  rw [← mul_sum, (sum_reciprocals_rat_iff_real n).mp h1, mul_one, log_grid_sum] at H
  have hMpos : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hspan
  rw [Real.log_div hMpos.ne' hb.ne']
  rwa [show b+2*(k:ℝ) = M by dsimp [b]; ring] at H

theorem exceptional_arity_envelope {k M : ℕ} (h : Exceptional k M) :
    (79/50:ℝ)*k < M ∧ (M:ℝ) < (58/25:ℝ)*k := by
  have large := (exceptional_arity_cutoffs h).1
  have hk : (1000:ℝ) ≤ k := by exact_mod_cast (show 1000 ≤ k by omega)
  have hkm : (k:ℝ) ≤ M := by exact_mod_cast exceptional_length_le_max h
  constructor
  · by_contra! small
    have hb : (0:ℝ) < (M:ℝ)-k+1 := by linarith
    have H := Real.log_lt_iff_lt_exp (y:=1) (div_pos (by positivity : 0 < (M:ℝ)+1) hb)
    have ratio := H.mp (exceptional_lower_log_envelope h)
    have up : Real.exp 1 < 272/100 := by linarith [Real.exp_one_lt_d9]
    have := (div_lt_iff₀ hb).mp (ratio.trans up)
    linarith
  · by_contra! big
    have hspan : 2*(k:ℝ) < M := by linarith
    have hb : (0:ℝ) < (M:ℝ)-2*k := sub_pos.mpr hspan
    have ratio := (Real.le_log_iff_exp_le (div_pos (by linarith : 0 < (M:ℝ)) hb)).mp
      (exceptional_upper_log_envelope h hspan)
    have E : 27/10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have E2 : 29/4 < Real.exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 27/10) E]
    have := (lt_div_iff₀ hb).mp (E2.trans_le ratio)
    linarith

/-- Every arity in the inner interval would have its maximum in the outer interval. -/
theorem exceptional_arity_hole_transfer {Y : ℝ} (_hY : 0 ≤ Y)
    (hm : ∀ M : ℕ, Y ≤ (M:ℝ) → (M:ℝ) ≤ (8/5:ℝ)*Y → M ∉ ExceptionalMaxima) :
    ∀ k : ℕ, (16/25:ℝ)*Y ≤ k → (k:ℝ) ≤ (17/25:ℝ)*Y → k ∉ ExceptionalLengths := by
  rintro k hk₁ hk₂ ⟨M,hM⟩
  obtain ⟨lo,hi⟩ := exceptional_arity_envelope hM
  exact hm M (by linarith) (by linarith) ⟨k,hM⟩

end Erdos287PrimeTheory
