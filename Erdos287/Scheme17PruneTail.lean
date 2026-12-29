import Erdos287.Scheme16BilinearNorms

namespace Erdos287.Scheme17Prune
open Finset Real Scheme16Div
noncomputable section
set_option maxHeartbeats 700000

/-- Counts on a possibly clipped signed progression, including periods longer than J. -/
def hits (J l : ℕ) (a d : ℤ) :=
  (range J).filter fun i : ℕ => l ∣ (a + d*i).natAbs

theorem hits_le {J l : ℕ} {a d : ℤ} (hl : 0 < l) (co : l.Coprime d.natAbs) :
    ((hits J l a d).card : ℝ) ≤ J / (l:ℝ) + 1 := by
  have k : (hits J l a d).card ≤ J/l + 1 := by
    rw [← card_range (J/l+1)]
    apply card_le_card_of_injOn (fun i => i/l)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hi).1).le))
    intro i hi j hj eq
    have s : l / l.gcd d.natAbs = l := by rw [co.gcd_eq_one,Nat.div_one]
    rcases le_total i j with h|h
    · exact quotient_unique hl h (mem_filter.mp hi).2 (mem_filter.mp hj).2 (by rw [s];exact eq)
    · exact (quotient_unique hl h (mem_filter.mp hj).2 (mem_filter.mp hi).2 (by rw [s];exact eq.symm)).symm
  have b : ((J/l:ℕ):ℝ) ≤ J/(l:ℝ) := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self J l
  exact (Nat.cast_le.mpr k).trans (by push_cast;linarith)

theorem inverse_tail {D T : ℕ} (pos : 0 < D) (lt : D ≤ T) :
    ∑ i ∈ Ico D T, 1 / (((i:ℝ)+1)^2) ≤ 1/(D:ℝ) := by
  let f := fun i : ℕ => -(1/(i:ℝ))
  apply le_trans (b := ∑ i ∈ Ico D T, (f (i+1) - f i))
  · apply sum_le_sum
    intro i hi
    have p := pos.trans_le (mem_Ico.mp hi).1
    unfold f; push_cast; field_simp; nlinarith
  rw [sum_Ico_sub f lt]
  unfold f
  linarith [show 0 ≤ 1/(T:ℝ) by positivity]

theorem square_forced {r s l n : ℕ} (hr : l ∣ r) (hs : l ∣ s) (h : r*s ∣ n) :
    l^2 ∣ n := by rw [sq];exact (Nat.mul_dvd_mul hr hs).trans h

theorem square_divisor_tail (a d : ℤ) {J D T : ℕ} (pos : 0 < D) (lt : D ≤ T)
    (cop : ∀ i ∈ Ico D T, (i+1).Coprime d.natAbs) :
    ∑ i ∈ Ico D T, ((hits J ((i+1)^2) a d).card:ℝ) ≤ (J:ℝ)/D + T := by
  have h := inverse_tail pos lt
  calc
    _ ≤ ∑ i ∈ Ico D T, ((J:ℝ)*(1/((i:ℝ)+1)^2)+1) := by
      apply sum_le_sum;intro i hi
      apply (hits_le (by positivity) ((cop i hi).pow_left 2)).trans
      push_cast;rw [mul_one_div]
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
      have b : ((T-D:ℕ):ℝ) ≤ T := by exact_mod_cast Nat.sub_le _ _
      rw [← mul_one_div (J:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) b

/-- The two independent restrictions can have offsets and steps depending
on the first coordinate. This includes the non-Cartesian Type II fibers. -/
theorem joint_tail {D T J K : ℕ} (pos : 0 < D) (lt : D ≤ T)
    (a d : ℕ → ℤ) (b e : ℕ → ℕ → ℤ)
    (cop : ∀ i ∈ Ico D T, (i+1).Coprime (d i).natAbs)
    (cop' : ∀ i ∈ Ico D T, ∀ j ∈ hits J (i+1) (a i) (d i), (i+1).Coprime (e i j).natAbs)
    (small : T ≤ J) (small' : T ≤ K) :
    ∑ i ∈ Ico D T, ∑ j ∈ hits J (i+1) (a i) (d i),
      ((hits K (i+1) (b i j) (e i j)).card:ℝ) ≤ 4*(J:ℝ)*K/D := by
  rw [← mul_one_div (4*(J:ℝ)*K)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (inverse_tail pos lt) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have u := (mem_Ico.mp hi).2
  have c (A : ℕ) (h : T ≤ A) : 1 ≤ (A:ℝ)/↑(i+1) := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show i+1 ≤ A by omega)
  have p : ((hits J (i+1) (a i) (d i)).card:ℝ) ≤ 2*((J:ℝ)/↑(i+1)) := by
    apply (hits_le (by omega) (cop i hi)).trans
    linarith [c J small]
  apply le_trans (b := ∑ _j ∈ hits J (i+1) (a i) (d i), 2*((K:ℝ)/↑(i+1)))
  · apply sum_le_sum;intro j hj
    apply (hits_le (by omega) (cop' i hi j hj)).trans
    linarith [c K small']
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right p (by positivity)).trans
  push_cast; exact le_of_eq (by field_simp;ring)

/-- The same large-divisor saving applies after splitting s against v₁v₂. -/
theorem split_shared_divisor {s v w D l : ℕ} (a : l ∣ s) (b : l ∣ v*w) (h : D^2 < l) :
    (∃ d, D < d ∧ d ∣ s ∧ d ∣ v) ∨ (∃ d, D < d ∧ d ∣ s ∧ d ∣ w) := by
  obtain ⟨u,t,c,f,rfl⟩ := Nat.dvd_mul.mp b
  rcases lt_or_ge D u with g|g
  · exact Or.inl ⟨u,g,(dvd_mul_right u t).trans a,c⟩
  right
  refine ⟨t,?_,(dvd_mul_left t u).trans a,f⟩
  by_contra! k
  rw [sq] at h
  exact h.not_ge (Nat.mul_le_mul g k)

end
end Erdos287.Scheme17Prune
