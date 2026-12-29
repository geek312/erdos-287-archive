import Erdos287.Scheme15SmoothBlocks

/-! Count products by their last large prime factor. Recurring on the residual
scale avoids the enumeration of tuples and repeated-prime multiplicities. -/
namespace Erdos287.Scheme15Smooth
open Finset Filter Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {p r n : ℕ} {X Z a b c T : ℝ}

def eligible (a b X Z : ℝ) (p r n : ℕ) : Prop :=
  a*Z<n ∧ (n:ℝ)<b*Z ∧ n%2=r ∧ ¬ p ∣ n ∧
    ∀ q : ℕ, q.Prime → q ∣ n → (q:ℝ) ≤ X^3

def candidates (a b X Z : ℝ) (p r : ℕ) :=
  (range (⌊b*Z⌋₊+1)).filter (eligible a b X Z p r)

theorem mem_candidates : n ∈ candidates a b X Z p r ↔ eligible a b X Z p r n := by
  rw [candidates,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.1.le),h⟩⟩

theorem few_primes (hx : 1<X) (hn : 0<n) (hu : (n:ℝ) < X^31) (p : ℕ) :
    ((band X p).filter (fun q => q ∣ n)).card ≤ 31 := by
  let Q := (band X p).filter (fun q => q ∣ n)
  have prime (q : ℕ) (hq : q ∈ Q) := band_mem (zero_lt_one.trans hx) (mem_filter.mp hq).1
  have hd : ∏ q ∈ Q, q ∣ n := prod_primes_dvd _
    (fun q hq => (prime q hq).1.prime) (fun _ h => (mem_filter.mp h).2)
  have h : X^Q.card ≤ (n:ℝ) := by
    calc
      _ = ∏ _q ∈ Q, X := by rw [prod_const]
      _ ≤ ∏ q ∈ Q, (q:ℝ) := prod_le_prod (fun _ _ => zero_le_one.trans hx.le)
        (fun q hq => (prime q hq).2.1.le)
      _ ≤ _ := by simpa only [Nat.cast_prod] using
        (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd hn hd)
  by_contra! large
  exact hu.not_ge ((pow_le_pow_right₀ hx.le large.le).trans h)

theorem grow (hx : 2≤X) (hp : p.Prime) {q : ℕ} (hq : q ∈ band X p)
    (hn : n ∈ candidates a b X (Z/q) p r) :
    q*n ∈ candidates a b X Z p r := by
  obtain ⟨pr,lo,hi,ne⟩ := band_mem (by linarith : 0<X) hq
  have pos : 0 < (q:ℝ) := by linarith
  obtain ⟨l,u,e,nd,f⟩ := mem_candidates.mp hn
  rw [← mul_div_assoc,div_lt_iff₀ pos] at l
  rw [← mul_div_assoc,lt_div_iff₀ pos] at u
  apply mem_candidates.mpr
  refine ⟨by rw [Nat.cast_mul,mul_comm (q:ℝ)];exact l,by rw [Nat.cast_mul,mul_comm];exact u,?_,?_,?_⟩
  · have gt : 2<q := by exact_mod_cast hx.trans_lt lo
    have odd : q%2 = 1 := (pr.eq_two_or_odd.resolve_left gt.ne')
    rw [Nat.mul_mod,odd,one_mul,Nat.mod_mod,e]
  · intro h
    exact ne ((Nat.prime_dvd_prime_iff_eq hp pr).mp ((hp.dvd_mul.mp h).resolve_right nd)).symm
  intro t pt dv
  rcases pt.dvd_mul.mp dv with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq pt pr).mp h]
    exact hi.trans (pow_le_pow_right₀ (by linarith) (by decide))
  exact f t pt h

theorem count_step (hx : 2≤X) (hz : 0<Z) (ha : 0<a) (hu : b*Z ≤ X^31)
    (hc : 0<c) (hp : p.Prime) (mass : 1/4 ≤ ∑ q ∈ band X p, (q:ℝ)⁻¹)
    (ih : ∀ q ∈ band X p, c*(Z/q) ≤ (candidates a b X (Z/q) p r).card) :
    c/124*Z ≤ (candidates a b X Z p r).card := by
  let S := candidates a b X Z p r
  let Q := band X p
  have lower (q : ℕ) (hq : q ∈ Q) :
      c*Z*(q:ℝ)⁻¹ ≤ ((S.filter (fun n => q ∣ n)).card:ℝ) := by
    let A := candidates a b X (Z/q) p r
    have sub : A.image (q*·) ⊆ S.filter (fun n => q ∣ n) := by
      intro _ h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨grow hx hp hq hm,dvd_mul_right _ _⟩
    have inj : Function.Injective (q*·) :=
      fun _ _ => Nat.eq_of_mul_eq_mul_left (band_mem (by linarith : 0<X) hq).1.pos
    have ub := card_le_card sub
    rw [card_image_of_injective _ inj] at ub
    rw [← div_eq_mul_inv,mul_div_assoc]
    exact (ih q hq).trans (Nat.cast_le.mpr ub)
  have up (n : ℕ) (hn : n ∈ S) : ((Q.filter (fun q => q ∣ n)).card:ℝ) ≤ 31 := by
    have h := mem_candidates.mp hn
    have npos : 0<n := Nat.cast_pos.mp ((mul_pos ha hz).trans h.1)
    exact_mod_cast few_primes (by linarith : 1<X) npos (h.2.1.trans_le hu) p
  have top : c*Z*(1/4) ≤ S.card * (31:ℝ) := by
    calc
      _ ≤ c*Z * ∑ q ∈ Q, (q:ℝ)⁻¹ := mul_le_mul_of_nonneg_left mass (mul_pos hc hz).le
      _ ≤ ∑ q ∈ Q, ((S.filter (fun n => q ∣ n)).card:ℝ) := by
        rw [Finset.mul_sum]
        exact sum_le_sum lower
      _ = ∑ n ∈ S, ((Q.filter (fun q => q ∣ n)).card:ℝ) := by
        simp only [natCast_card_filter]
        rw [sum_comm]
      _ ≤ ∑ _n ∈ S, (31:ℝ) := sum_le_sum up
      _ = _ := by simp
  change _ ≤ (S.card:ℝ)
  linarith only [top]

end
end Erdos287.Scheme15Smooth
