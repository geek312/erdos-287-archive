import Erdos287PrimeTheory.Scheme17CoprimeKernel
import Erdos287PrimeTheory.Scheme17CoprimeMean

/-! Finite square decomposition and a half-moment for the quotient.
No Euler product at a moving modulus is needed. -/
namespace Erdos287PrimeTheory.Fusion.CoprimeLocal
open Finset Filter Real
noncomputable section
set_option maxHeartbeats 1400000

theorem decompose (t n : ℕ) (hn : 1 ≤ n) :
    ∃ b c d : ℕ, d ∣ 2*t ∧ n = d*b^2*c ∧ |kernel t n|^2*c ≤ 1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    exact ⟨1,1,1,one_dvd _,by norm_num,by simp [(kernel_mult t).map_one]⟩
  | prime_pow p k hp hk =>
    obtain ⟨low,high⟩ := prime_bounds t p k hp hk
    have u : |kernel t (p^k)|^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) low 2
    rcases Nat.even_or_odd k with he|ho
    · obtain ⟨j,hj⟩ := he
      exact ⟨p^j,1,1,one_dvd _,by rw [hj,pow_add]; ring,by simpa using u⟩
    obtain ⟨j,hj⟩ := ho
    have eq : p^k = (p^j)^2*p := by rw [hj,mul_comm 2 j,pow_succ,pow_mul]
    by_cases pd : p ∣ 2*t
    · exact ⟨p^j,1,p,pd,eq.trans (by ring),by simpa using u⟩
    exact ⟨p^j,p,1,one_dvd _,eq.trans (by ring),high pd⟩
  | coprime n m sn sm hcn ih jh =>
    obtain ⟨b,c,d,hd,e,f⟩ := ih sn.le
    obtain ⟨x,y,z,hz,g,h⟩ := jh sm.le
    have dn : d ∣ n := e ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have zm : z ∣ m := g ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have cop := (hcn.of_dvd_left dn).of_dvd_right zm
    refine ⟨b*x,c*y,d*z,cop.mul_dvd_of_dvd_of_dvd hd hz,by rw [e,g];ring,?_⟩
    rw [(kernel_mult t).map_mul_of_coprime hcn,abs_mul,Nat.cast_mul]
    exact le_trans (le_of_eq (by ring))
      (mul_le_one₀ f (by positivity) h)

theorem pointwise (t n : ℕ) (hn : 1 ≤ n) : |kernel t n| ≤ 1 := by
  obtain ⟨b,c,d,_,eq,bound⟩ := decompose t n hn
  have c₁ : (1:ℝ) ≤ c := by
    exact_mod_cast (show 1 ≤ c by by_contra! h; rw [show c=0 by omega,mul_zero] at eq;omega)
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (le_mul_of_one_le_right (sq_nonneg _) c₁).trans bound

private theorem factor_bound {H : ℝ} {n b c d : ℕ} (hn : 1 ≤ n)
    (eq : n = d*b^2*c) (q : |H|^2*c ≤ 1) :
    |H| / n * √n ≤ (1:ℝ)/b * (1/c) := by
  have pos : 0 < d*b^2*c := eq ▸ hn
  have cp := Nat.pos_of_mul_pos_left pos
  have dp := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pos)
  have bp := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)
  have z : (1:ℝ) ≤ d := by exact_mod_cast dp
  have cr : (0:ℝ) < c := Nat.cast_pos.mpr cp
  have br : (0:ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h =>
    by rw [h] at bp; norm_num at bp))
  have dr : (0:ℝ) < d := Nat.cast_pos.mpr dp
  have sqb : |H| * √n ≤ d*b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    calc
      _ = (|H|^2*c)*(d*(b:ℝ)^2) := by ring
      _ ≤ (d:ℝ)*(d*(b:ℝ)^2) := mul_le_mul_of_nonneg_right (q.trans z) (by positivity)
      _ = _ := by ring
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<n)]
  exact sqb.trans_eq (by rw [eq];push_cast;field_simp)

theorem half_moment (t X : ℕ) (tp : 0 < t) :
    ∑ n ∈ Icc 1 X, |kernel t n| / n * √n ≤
      ((2*t).divisors.card:ℝ) * (1+log X)^2 := by
  let R := Icc 1 X
  let S := (2*t).divisors ×ˢ (R ×ˢ R)
  let val (p : ℕ × ℕ × ℕ) := p.1*p.2.1^2*p.2.2
  let wt (p : ℕ × ℕ × ℕ) := (1:ℝ)/p.2.1 * (1/p.2.2)
  have ws (p : ℕ × ℕ × ℕ) : 0 ≤ wt p := by unfold wt;positivity
  calc
    _ ≤ ∑ n ∈ R, ∑ p ∈ S, if n = val p then wt p else 0 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨lo,hi⟩ := mem_Icc.mp hn
      obtain ⟨b,c,d,div,eq,h⟩ := decompose t n lo
      have pos : 0 < d*b^2*c := eq ▸ lo
      have cp := Nat.pos_of_mul_pos_left pos
      have bp : 0 < b := Nat.pos_of_ne_zero (fun u => by rw [u] at pos;norm_num at pos)
      have bnd : b ≤ X := (Nat.le_of_dvd lo (show b ∣ n by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self b (by decide)) d) c)).trans hi
      have cnd : c ≤ X := (Nat.le_of_dvd lo (show c ∣ n by rw [eq];exact dvd_mul_left _ _)).trans hi
      have mem : (d,b,c) ∈ S := mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨div,by positivity⟩,mem_product.mpr
          ⟨mem_Icc.mpr ⟨bp,bnd⟩,mem_Icc.mpr ⟨cp,cnd⟩⟩⟩
      refine le_trans ?_ (single_le_sum (f:=fun p => if n = val p then wt p else 0)
        (fun p _ => by split;exact ws p;exact le_rfl) mem)
      rw [if_pos (show n = val (d,b,c) from eq)]
      exact factor_bound lo eq h
    _ ≤ ∑ p ∈ S, wt p := by
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      simp only [sum_ite_eq']
      split
      · exact le_rfl
      exact ws p
    _ = ((2*t).divisors.card:ℝ) * (∑ b ∈ R, (1:ℝ)/b)^2 := by
      simp only [S,wt,sum_product,sum_const,nsmul_eq_mul,sq,sum_mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (unit_harmonic X) 2) (by positivity)

end
end Erdos287PrimeTheory.Fusion.CoprimeLocal
