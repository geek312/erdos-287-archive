import Erdos287.Scheme17PruneTail

/-! Product congruences for the two short entries. All periods are full
products, including repeated prime factors shared by s and r. -/
namespace Erdos287.Scheme17Double
open Finset Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

structure Row (q s A b r m n : ℕ) : Prop where
  split : q.Coprime (s*r)
  unit_q : q.Coprime b
  unit_s : (s*r).Coprime A
  aux : m*n ≡ b [MOD q]
  main : m*n ≡ A [MOD s*r]

variable {q s A b r u m n k l : ℕ}

theorem Row.restrict (h : Row q s A b r m n) (d : u ∣ r) : Row q s A b u m n :=
  ⟨h.split.of_dvd_right (Nat.mul_dvd_mul_left _ d),
    h.unit_q,h.unit_s.of_dvd_left (Nat.mul_dvd_mul_left _ d),
    h.aux,h.main.of_dvd (Nat.mul_dvd_mul_left _ d)⟩

theorem Row.units (h : Row q s A b r m n) :
    (q*s*r).Coprime m ∧ (q*s*r).Coprime n := by
  have x : (m*n).Coprime q := h.aux.gcd_eq.trans h.unit_q.symm.gcd_eq_one
  have y : (m*n).Coprime (s*r) := h.main.gcd_eq.trans h.unit_s.symm.gcd_eq_one
  rw [mul_assoc]
  exact Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mpr ⟨x,y⟩).symm

theorem Row.product (h : Row q s A b r m n) (g : Row q s A b r k l) :
    m*n ≡ k*l [MOD q*s*r] := by
  rw [mul_assoc]
  exact (Nat.modEq_and_modEq_iff_modEq_mul h.split).mp
    ⟨h.aux.trans g.aux.symm,h.main.trans g.main.symm⟩

theorem Row.short (h : Row q s A b r m n) (g : Row q s A b u m l)
    (d₁ : k ∣ r) (d₂ : k ∣ u) : n ≡ l [MOD q*s*k] :=
  Nat.ModEq.cancel_left_of_coprime (h.restrict d₁).units.1.gcd_eq_one
    ((h.restrict d₁).product (g.restrict d₂))

theorem Row.long (h : Row q s A b r m n) (g : Row q s A b r k n) :
    m ≡ k [MOD q*s*r] := by
  have z := h.product g
  rw [mul_comm m,mul_comm k] at z
  exact Nat.ModEq.cancel_left_of_coprime h.units.2.gcd_eq_one z

/-- A shared divisor is retained in the modulus even when it divides s. -/
theorem Row.shared {d v : ℕ} (h : Row q s A b (r*v) m n) (dv : d ∣ v) :
    (d*s:ℕ) ∣ ((m:ℤ)*n-A).natAbs := by
  have c := (h.restrict (dv.trans (dvd_mul_left v r))).main.symm.dvd
  rw [mul_comm d,← Int.natCast_dvd,← Int.natCast_mul]
  exact c

def longSet (q s A b M J r n : ℕ) :=
  (range J).filter fun j => Row q s A b r (M+j) n

def shortSet (W V n k : ℕ) :=
  (range V).filter fun j => n ≡ W+j [MOD k]

theorem class_bound {T : Finset ℕ} {D J : ℕ} (dp : 0 < D) (dj : D ≤ J)
    (rangeT : T ⊆ range J) (unique : ∀ i ∈ T, ∀ j ∈ T, i ≡ j [MOD D]) :
    (T.card:ℝ) ≤ 2*J/(D:ℝ) := by
  rcases T.eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,card_empty,Nat.cast_zero];positivity
  have sub : T ⊆ hits J D (-(i:ℤ)) 1 := by
    intro j hj
    refine mem_filter.mpr ⟨rangeT hj,?_⟩
    rw [← Int.natCast_dvd,one_mul,add_comm,← sub_eq_add_neg]
    exact (unique i hi j hj).dvd
  refine le_trans (Nat.cast_le.mpr (card_le_card sub)) ((hits_le dp (by simp)).trans ?_)
  have one : (1:ℝ) ≤ J/(D:ℝ) := (le_div_iff₀ (by positivity)).mpr
    (by rw [one_mul];exact_mod_cast dj)
  rw [mul_div_assoc]
  linarith

theorem long_bound {M J : ℕ} (dp : 0 < q*s*r) (dj : q*s*r ≤ J) :
    ((longSet q s A b M J r n).card:ℝ) ≤ 2*J/(q*s*r:ℕ) := by
  refine class_bound dp dj (filter_subset _ _) ?_
  intro i hi j hj
  exact Nat.ModEq.add_left_cancel' M ((mem_filter.mp hi).2.long (mem_filter.mp hj).2)

theorem short_bound {W V : ℕ} (dp : 0 < k) (dv : k ≤ V) :
    ((shortSet W V n k).card:ℝ) ≤ 2*V/(k:ℝ) := by
  refine class_bound dp dv (filter_subset _ _) ?_
  intro i hi j hj
  exact Nat.ModEq.add_left_cancel' W ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem comparison_tail (C : ℕ) {D T : ℕ} (dp : 0 < D) (dt : D ≤ T) :
    ∑ g ∈ Ioc D T, (g.divisors.card:ℝ)^C / (g:ℝ)^2 ≤
      (1+Real.log T)^(2^C:ℕ) / D := by
  have sub : Ioc D T ⊆ Icc 1 T := fun _ h => by simp only [mem_Ioc,mem_Icc] at *;omega
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Erdos287.Scheme16Div.harmonic C T (dp.trans_le dt)) (Nat.cast_nonneg _))
  rw [sum_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros;positivity))
  apply sum_le_sum
  intro g hg
  have gd := (mem_Ioc.mp hg).1
  have gp := dp.trans gd
  rw [← div_mul_eq_div_div,sq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

end
end Erdos287.Scheme17Double
