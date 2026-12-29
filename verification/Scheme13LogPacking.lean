import verification.Scheme13Quantiles

/-! Uniform harmonic bounds over arbitrary long multiplicative
intervals, without requiring a quantitative onset of separation. -/
namespace Erdos287.Scheme13LogPacking
open Filter Real Finset Scheme13Coordinates Scheme13BandTransfer
open scoped Classical
noncomputable section
set_option maxHeartbeats 1650000
variable {P : ℕ → Prop} {x y r R D ε : ℝ} {n m Z : ℕ}

theorem block (S : Finset ℕ) (rp : 0 ≤ r) (mp : 0 < (m:ℝ))
    (lo : ∀ n ∈ S, m ≤ n) (hi : ∀ n ∈ S, (n:ℝ) ≤ r*m) :
    (∑ n ∈ S, (1:ℝ)/n) ≤ r := by
  have p : 1 ≤ m := by exact_mod_cast mp
  have s : S ⊆ Icc 1 ⌊r*m⌋₊ :=
    fun n h => mem_Icc.mpr ⟨p.trans (lo n h),Nat.le_floor (hi n h)⟩
  have c : (S.card:ℝ) ≤ r*m := by
    apply le_trans _ (Nat.floor_le (mul_nonneg rp mp.le))
    exact_mod_cast (by simpa [Nat.card_Icc] using card_le_card s : S.card ≤ ⌊r*m⌋₊)
  refine le_trans (sum_le_card_nsmul _ _ (1/(m:ℝ)) (fun n h =>
    one_div_le_one_div_of_le mp (by exact_mod_cast lo n h))) ?_
  rw [nsmul_eq_mul,mul_one_div,div_le_iff₀ mp]; exact c

theorem grouped (S : Finset ℕ) (hr : 1 < r) (rp : 0 < R)
    (ep : 0 < ε) (slack : r ≤ ε*log R)
    (sep : ∀ n ≥ Z, ∀ m : ℕ, r*n ≤ m → (m:ℝ) ≤ R*n → ¬ (P n ∧ P m))
    (u : ∀ n ∈ S, Z ≤ n ∧ P n) (xp : 0 < x) (xy : x ≤ y)
    (h : ∀ n ∈ S, x ≤ n ∧ (n:ℝ) ≤ y) :
    (∑ n ∈ S, (1:ℝ)/n) ≤ r + ε*(log y - log x) := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    have l : 0 ≤ ε*(log y-log x) := mul_nonneg ep.le (sub_nonneg.mpr (log_le_log xp xy))
    have r0 := zero_lt_one.trans hr
    by_cases ne : S.Nonempty
    · let t := S.min' ne
      have e : t ∈ S := S.min'_mem _
      have xt := (h t e).1
      have tp := xp.trans_le xt
      let T := S.filter (fun j : ℕ => ¬ (j:ℝ) < r*t)
      have inc : T ⊆ S := filter_subset _ _
      have gap : ∀ j ∈ T, R*x ≤ j ∧ (j:ℝ) ≤ y := by
        intro j hj
        obtain ⟨js,hi⟩ := mem_filter.mp hj
        have hjt : R*t < (j:ℝ) := not_le.mp (fun g =>
          sep t (u t e).1 j (not_lt.mp hi) g ⟨(u t e).2,(u j js).2⟩)
        exact ⟨(mul_le_mul_of_nonneg_left xt rp.le).trans hjt.le,(h j js).2⟩
      have a := block (S.filter (fun j : ℕ => (j:ℝ) < r*t)) r0.le tp
        (fun j hj => S.min'_le _ (mem_filter.mp hj).1) (fun _ hj => (mem_filter.mp hj).2.le)
      rw [← sum_filter_add_sum_filter_not S (fun j : ℕ => (j:ℝ) < r*t)]
      by_cases pos : T.Nonempty
      · have strict : T ⊂ S := (ssubset_iff_of_subset inc).mpr
          ⟨t,e,fun ht => (mem_filter.mp ht).2 (lt_mul_of_one_lt_left tp hr)⟩
        obtain ⟨j,hj⟩ := pos
        have b := ih T strict (fun j hj => u j (inc hj)) (mul_pos rp xp)
          ((gap j hj).1.trans (gap j hj).2) gap
        rw [log_mul rp.ne' xp.ne'] at b
        change _ + (∑ j ∈ T, (1:ℝ)/j) ≤ _
        linarith only [a,b,slack]
      · change _ + (∑ j ∈ T, (1:ℝ)/j) ≤ _
        rw [not_nonempty_iff_eq_empty.mp pos,sum_empty]
        linarith only [a,l]
    · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      linarith

end
end Erdos287.Scheme13LogPacking
