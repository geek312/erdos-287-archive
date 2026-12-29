import Erdos287.Scheme16DivHarmonic
import Erdos287.Scheme16TypeIIDefs
namespace Erdos287.Scheme16TypeII
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 500000

open Scheme16Div

theorem divisor_mass (X : ℕ) (p : 0 < X) :
    ∑ n ∈ Icc 1 X, (n.divisors.card:ℝ) ≤ X * (1+Real.log X)^2 := by
  have h := harmonic 1 X p
  rw [pow_one] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  rw [pow_one]
  obtain ⟨a,b⟩ := mem_Icc.mp hn
  calc
    _ = (n:ℝ) * ((n.divisors.card:ℝ)/n) := by rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) (by positivity)

/-- Determinant zero. Once t, n, k are fixed, m divides k n and
determines h. The t-range saves the factor q. -/
theorem diagonal_count {V H T q : ℕ} (vq : 0 < q) (vp : 0 < V) (hp : 0 < H)
    (S : Finset Entry) (rows : ∀ x ∈ S, Box V H T x ∧ x.h*x.m = x.k*x.n ∧ q ∣ x.t) :
    (S.card:ℝ) ≤ (T:ℝ)/q * (V*(1+Real.log V)^2) * (H*(1+Real.log H)^2) := by
  let R := Icc 1 (T/q) ×ˢ (Icc 1 V ×ˢ Icc 1 H)
  let f := fun x : Entry => (x.t/q,x.n,x.k)
  let d := fun a : ℕ × ℕ × ℕ => (a.2.1 * a.2.2).divisors
  have c : S.card ≤ (R.sigma d).card := by
    refine card_le_card_of_injOn (fun x => ⟨f x,x.m⟩) ?_ ?_
    · intro x hx
      obtain ⟨b,e,a⟩ := rows x hx
      refine mem_sigma.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd b.tp a) vq,Nat.div_le_div_right b.tt⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨b.np,b.nv⟩,mem_Icc.mpr ⟨b.kp,b.kh⟩⟩⟩,?_⟩
      exact Nat.mem_divisors.mpr ⟨by change x.m ∣ x.n*x.k;rw [mul_comm,←e];exact dvd_mul_left _ _,
        (Nat.mul_pos b.np b.kp).ne'⟩
    intro x hx y hy he
    have m : x.m = y.m := congrArg (fun a : Sigma (fun _ : ℕ × ℕ × ℕ => ℕ) => a.2) he
    have l : f x = f y := congrArg Sigma.fst he
    simp only [f,Prod.mk.injEq] at l
    obtain ⟨t,n,k⟩ := l
    obtain ⟨b,e,a⟩ := rows x hx
    obtain ⟨_,g,j⟩ := rows y hy
    have tt : x.t = y.t := by rw [← Nat.div_mul_cancel a,t,Nat.div_mul_cancel j]
    have hh : x.h = y.h := Nat.mul_right_cancel b.mp (by rw [e,k,n,← g,m])
    exact Entry.ext n m hh k tt
  refine (Nat.cast_le.mpr c).trans ?_
  rw [card_sigma,Nat.cast_sum]
  have a : (↑(T/q : ℕ) : ℝ) ≤ (T:ℝ)/q := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self T q
  calc
    _ ≤ ∑ b ∈ R, (b.2.1.divisors.card:ℝ) * b.2.2.divisors.card :=
      sum_le_sum fun b _ => card_mul_real _ _
    _ = (↑(T/q : ℕ) : ℝ) * ((∑ n ∈ Icc 1 V, (n.divisors.card:ℝ)) *
        ∑ k ∈ Icc 1 H, (k.divisors.card:ℝ)) := by
      simp only [R,sum_product,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,sum_mul_sum]
    _ ≤ _ := by
      rw [mul_assoc ((T:ℝ)/q)]
      exact mul_le_mul a (mul_le_mul (divisor_mass _ vp) (divisor_mass _ hp)
        (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity))
        (mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _))
        (by positivity)

end
end Erdos287.Scheme16TypeII
