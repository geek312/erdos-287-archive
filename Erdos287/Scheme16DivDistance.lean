import Erdos287.Scheme16DivHarmonic
import Mathlib.Data.Nat.Dist

/-! Gcd weighted moments of two arguments and their difference. -/
namespace Erdos287.Scheme16Div
open Finset
noncomputable section
set_option maxHeartbeats 700000

theorem gcd_row (V n : ℕ) (p : 0 < n) :
    (∑ m ∈ Icc 1 V, (n.gcd m:ℝ)) ≤ (n.divisors.card:ℝ) * V := by
  calc
    _ ≤ ∑ m ∈ Icc 1 V, ∑ d ∈ n.divisors, if d ∣ m then (d:ℝ) else 0 := by
      apply sum_le_sum
      intro m hm
      rw [← sum_filter]
      exact single_le_sum (f:=fun d : ℕ => (d:ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n m,p.ne'⟩,Nat.gcd_dvd_right n m⟩)
    _ ≤ ∑ _ ∈ n.divisors, (V:ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro d hd
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have h : ((Icc 1 V).filter (d ∣ ·)).card ≤ V/d := by
        rw [← Nat.card_multiples]
        apply card_le_card_of_injOn (fun m : ℕ => m-1)
        · intro m hm
          obtain ⟨r,k⟩ := mem_filter.mp hm
          obtain ⟨l,u⟩ := mem_Icc.mp r
          exact mem_filter.mpr ⟨mem_range.mpr (show m-1<V by omega),by rwa [Nat.sub_add_cancel l]⟩
        · intro i hi j hj eq
          have x := (mem_Icc.mp (mem_filter.mp hi).1).1
          have y := (mem_Icc.mp (mem_filter.mp hj).1).1
          change i-1=j-1 at eq
          omega
      exact_mod_cast (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self _ _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private def mass (n m : ℕ) : ℝ := (n.divisors.card : ℝ)^4 * n.gcd m

private theorem total (V : ℕ) (hV : 0 < V) :
    (∑ n ∈ Icc 1 V, ∑ m ∈ Icc 1 V, mass n m) ≤ (V:ℝ)^2*(1+Real.log V)^32 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic 5 V hV) (sq_nonneg (V:ℝ)))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨p,v⟩ := mem_Icc.mp hn
  have np : (0:ℝ)<n := by exact_mod_cast p
  unfold mass
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (gcd_row V n p) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ np]
  calc
    _ ≤ (n.divisors.card:ℝ)^4 * (n.divisors.card * (V:ℝ)) * V :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast v) (by positivity)
    _ = _ := by ring

private theorem shifted (V : ℕ) :
    (∑ n ∈ Icc 1 V, ∑ m ∈ Icc 1 V, mass (n-m) m) ≤
      (∑ n ∈ Icc 1 V, ∑ m ∈ Icc 1 V, mass n m) := by
  rw [sum_comm, sum_comm (f:=mass)]
  apply sum_le_sum
  intro m hm
  let S := (Icc 1 V).filter (m < ·)
  have inj : Set.InjOn (fun n => n-m) S := by
    intro i hi j hj eq
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    change i-m=j-m at eq
    omega
  calc
    _ = ∑ r ∈ S.image (fun n => n-m), mass r m := by
      rw [sum_image inj]
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro n hn h
      have : n ≤ m := le_of_not_gt (fun k => h (mem_filter.mpr ⟨hn,k⟩))
      simp [mass,Nat.sub_eq_zero_of_le this]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        obtain ⟨n,h,rfl⟩ := mem_image.mp hr
        obtain ⟨hn,hm⟩ := mem_filter.mp h
        have := (mem_Icc.mp hn).2
        exact mem_Icc.mpr (by omega)
      · exact fun _ _ _ => by unfold mass; positivity

private theorem fourth {x y z : ℝ}  :
    x*y*z^2 ≤ x^4+y^4+z^4 := by
  have h := sq_nonneg (x^2-y^2)
  nlinarith [sq_nonneg (x*y-z^2),sq_nonneg (x*y),sq_nonneg (z^2)]

private theorem point (n m : ℕ) :
    ((n.divisors.card:ℝ) * m.divisors.card * ((Nat.dist n m).divisors.card:ℝ)^2) *
      (Nat.gcd n m:ℝ) ≤ mass n m + mass m n + mass (n-m) m + mass (m-n) n := by
  apply le_trans (mul_le_mul_of_nonneg_right
    fourth (by positivity))
  unfold mass
  rcases le_total n m with h | h
  · simp [Nat.dist,Nat.sub_eq_zero_of_le h,Nat.gcd_sub_self_left h,Nat.gcd_comm m n,add_mul]
  · simp [Nat.dist,Nat.sub_eq_zero_of_le h,Nat.gcd_sub_self_left h,Nat.gcd_comm m n,add_mul]

theorem distance (V : ℕ) (hV : 0 < V) :
    ∑ n ∈ Icc 1 V, ∑ m ∈ Icc 1 V,
      ((n.divisors.card:ℝ) * m.divisors.card * ((Nat.dist n m).divisors.card:ℝ)^2) *
        (Nat.gcd n m:ℝ) ≤ 4 * (V:ℝ)^2 * (1+Real.log V)^32 := by
  apply le_trans (sum_le_sum (fun n _ => sum_le_sum (fun m _ => point n m)))
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun n m => mass m n),sum_comm (f:=fun n m => mass (m-n) n)]
  linarith only [total V hV,shifted V]

end
end Erdos287.Scheme16Div

