import Erdos287GapTheory.ZeroDensity

namespace Erdos287GapTheory.LogCells
open Finset

noncomputable def cell (j : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ (Ico (2^j) (2^(j+1))).filter (· ∈ ExceptionalMaxima), (1:ℝ)/n

theorem cell_le_one (j : ℕ) : cell j ≤ 1 := by
  classical
  let S := (Ico (2^j) (2^(j+1))).filter (· ∈ ExceptionalMaxima)
  have hcard : S.card ≤ 2^j := by
    have hh := card_le_card (filter_subset (fun n => n ∈ ExceptionalMaxima) (Ico (2^j) (2^(j+1))))
    simpa [S,Nat.card_Ico,pow_succ,Nat.mul_two] using hh
  calc
    cell j ≤ ∑ _n ∈ S, (1:ℝ)/(2^j:ℕ) := by
      apply sum_le_sum
      intro n hn
      have h := (mem_Ico.mp (mem_filter.mp hn).1).1
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
    _ = S.card / (2^j:ℕ) := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hcard)

def blockSum (f : ℕ → ℝ) (a w : ℕ) := ∑ i ∈ range w, f (a+i)

open scoped Classical in
/-- The cell weights reproduce the actual reciprocal-denominator mass on any
dyadic block, including its left endpoint and excluding its right endpoint. -/
theorem dyadic_mass (a w : ℕ) : blockSum cell a w =
    ∑ n ∈ (Ico (2^a) (2^(a+w))).filter (· ∈ ExceptionalMaxima), (1:ℝ)/n := by
  classical
  induction w with
  | zero => simp [blockSum]
  | succ w ih =>
    have hs : blockSum cell a (w+1) = blockSum cell a w + cell (a+w) := by
      simp [blockSum,sum_range_succ]
    rw [hs,ih]
    simp only [cell,sum_filter]
    have hlow : (2:ℕ)^a ≤ 2^(a+w) := Nat.pow_le_pow_right (by decide) (by omega)
    have hhigh : (2:ℕ)^(a+w) ≤ 2^(a+w+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact sum_Ico_consecutive _ hlow hhigh

theorem exceptionalMass_dyadic (w : ℕ) :
    exceptionalMass (2^w-1) = blockSum cell 0 w := by
  classical
  have he : Icc 1 ((2:ℕ)^w-1) = Ico 1 (2^w) := by
    ext n
    have hp : 0 < (2:ℕ)^w := by positivity
    simp only [mem_Icc,mem_Ico]
    omega
  simp only [dyadic_mass,exceptionalMass,he,pow_zero,zero_add]

lemma partition (f : ℕ → ℝ) (a w b : ℕ) :
    blockSum f a (w*b) = ∑ j ∈ range b, blockSum f (a+w*j) w := by
  induction b with
  | zero => simp [blockSum]
  | succ b ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,← ih]
    simp only [blockSum,Finset.sum_range_add,Nat.add_assoc]

/-- Below a fixed block, one wholly missing child at every internal node
bounds the weighted mass by (b-1)^depth times the leaf bound. -/
theorem cantor (f : ℕ → ℝ) {b L : ℕ} (_hb : 2 ≤ b) (C : ℝ)
    (j a : ℕ)
    (leaf : ∀ x, a ≤ x → x+L ≤ a+L*b^j → blockSum f x L ≤ C)
    (hole : ∀ t < j, ∀ x, a ≤ x → x+L*b^(t+1) ≤ a+L*b^j →
      ∃ i < b, blockSum f (x+L*b^t*i) (L*b^t) = 0) :
    blockSum f a (L*b^j) ≤ ((b-1 : ℕ) : ℝ)^j*C := by
  induction j generalizing a with
  | zero => simpa using leaf a le_rfl (by simp)
  | succ j ih =>
    let w := L*b^j
    have hlen : L*b^(j+1) = w*b := by simp [w,pow_succ,Nat.mul_assoc]
    obtain ⟨i,hi,hi0⟩ := hole j (by omega) a le_rfl le_rfl
    have sub (l : ℕ) (hl : l ∈ range b) :
        blockSum f (a+w*l) w ≤ ((b-1:ℕ):ℝ)^j*C := by
      have he := Nat.mul_le_mul_left w (Nat.succ_le_of_lt (mem_range.mp hl))
      have hu : a+w*l+w ≤ a+L*b^(j+1) := by rw [hlen]; nlinarith
      apply ih (a+w*l)
      · intro x hx hx'
        exact leaf x (by omega) (hx'.trans hu)
      · intro t ht x hx hx'
        exact hole t (by omega) x (by omega) (hx'.trans hu)
    rw [hlen,partition]
    have hzero : blockSum f (a+w*i) w = 0 := hi0
    have hrem := sum_erase_add (range b) (fun l => blockSum f (a+w*l) w) (mem_range.mpr hi)
    rw [hzero,add_zero] at hrem
    rw [← hrem]
    calc
      _ ≤ ∑ _l ∈ (range b).erase i, ((b-1:ℕ):ℝ)^j*C :=
        sum_le_sum (fun l hl => sub l (mem_of_mem_erase hl))
      _ = _ := by
        rw [sum_const,card_erase_of_mem (mem_range.mpr hi),card_range,nsmul_eq_mul,pow_succ]
        ring

theorem cantor_exponent {b : ℕ} (hb : 2 < b) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ j : ℕ,
      ((b-1:ℕ):ℝ)^j = ((b:ℝ)^j)^(1-η) := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast (by omega : 1<b)
  have hm : 1 < ((b-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1<b-1)
  have hlt : ((b-1:ℕ):ℝ) < b := by exact_mod_cast (by omega : b-1<b)
  let r := Real.log (b-1:ℕ)/Real.log (b:ℝ)
  have hl := Real.log_pos hb'
  have hr : 0<r := div_pos (Real.log_pos hm) hl
  have hr' : r<1 := (div_lt_one hl).mpr (Real.log_lt_log (by linarith) hlt)
  refine ⟨1-r,by linarith,by linarith,?_⟩
  intro j
  rw [show 1-(1-r)=r by ring,Real.rpow_def_of_pos (pow_pos (by linarith) j),
    Real.log_pow]
  have he : Real.log (b:ℝ)*r = Real.log (b-1:ℕ) := by dsimp [r]; field_simp
  rw [mul_assoc,he,Real.exp_nat_mul,Real.exp_log (by linarith)]

end Erdos287GapTheory.LogCells
