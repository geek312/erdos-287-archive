import Erdos287.Scheme13Packets

/-! A balanced convolution cannot represent the whole upper polynomial.
Only squarefree arguments are used, as required by Scheme 9. -/
namespace Erdos287.Scheme13Triangle
open Finset Scheme9
noncomputable section

variable {a b f : ArithmeticFunction ℝ} {p q r : ℕ} {L : ℝ}

theorem at_prime (hp : p.Prime) :
    (a*b) p = a p * b 1 + a 1 * b p := by
  have s : p.divisorsAntidiagonal = {(p,1),(1,p)} := by
    ext ⟨i,j⟩
    rw [Nat.mem_divisorsAntidiagonal,mem_insert,mem_singleton]
    change i*j = p ∧ p ≠ 0 ↔ (i,j) = (p,1) ∨ (i,j) = (1,p)
    constructor
    · rintro ⟨h,_⟩
      rcases (Nat.dvd_prime hp).mp (show i ∣ p from ⟨j,h.symm⟩) with rfl|h'
      · exact Or.inr (Prod.ext rfl (by simpa using h))
      · subst i
        exact Or.inl (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using h)))
    · rintro (e|e) <;> cases e <;> simp [hp.ne_zero]
  rw [ArithmeticFunction.mul_apply,s,sum_pair (fun e => hp.ne_one (congrArg Prod.fst e))]

theorem at_pair (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ha : Supported L a) (hb : Supported L b) (big : L < (p:ℝ)*q) :
    (a*b) (p*q) = a p * b q + a q * b p := by
  have small : ({(p,q),(q,p)} : Finset (ℕ × ℕ)) ⊆ (p*q).divisorsAntidiagonal := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · exact h.symm ▸ Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · rw [mem_singleton] at h
      rw [h]
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_comm q p,mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have vanish (g : ArithmeticFunction ℝ) (hg : Supported L g) : g (p*q) = 0 := by
    by_contra h
    exact big.not_ge (by simpa only [Nat.cast_mul] using hg _ h)
  rw [ArithmeticFunction.mul_apply,← sum_subset small _,sum_pair (fun e => ne (congrArg Prod.fst e))]
  rintro ⟨i,j⟩ hij outside
  have h : i*j = p*q := (Nat.mem_divisorsAntidiagonal.mp hij).1
  obtain ⟨u,v,hu,hv,e⟩ := Nat.dvd_mul.mp (show i ∣ p*q from ⟨j,h.symm⟩)
  subst i
  rcases (Nat.dvd_prime hp).mp hu with rfl|rfl <;>
    rcases (Nat.dvd_prime hq).mp hv with rfl|rfl
  · have hj : j=p*q := by simpa using h
    simp [hj,vanish b hb]
  · have hj : j=p := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa only [one_mul,Nat.mul_comm p] using h)
    exact (outside (by simp [hj])).elim
  · have hj : j=q := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using h)
    exact (outside (by simp [hj])).elim
  · simp [vanish a ha]

def skew (a b : ArithmeticFunction ℝ) (p : ℕ) := a p * b 1 - a 1 * b p

theorem determinant (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ha : Supported L a) (hb : Supported L b) (big : L < (p:ℝ)*q)
    (eq : ∀ n : ℕ, Squarefree n → f n = (a*b) n) :
    skew a b p * skew a b q = f p * f q - 2 * f 1 * f (p*q) := by
  have sp := hp.prime.squarefree
  have sq := hq.prime.squarefree
  have s := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr ne)).mpr ⟨sp,sq⟩
  rw [eq p sp,eq q sq,eq 1 squarefree_one,eq _ s,ArithmeticFunction.mul_apply_one,
    at_prime hp,at_prime hq,at_pair hp hq ne ha hb big]
  unfold skew
  ring

theorem no_triangle {x y z : ℝ} (xy : x*y < 0) (yz : y*z < 0) (xz : x*z < 0) : False := by
  have h := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg xy yz) xz
  rw [show x*y*(y*z)*(x*z) = (x*y*z)^2 by ring] at h
  exact (sq_nonneg _).not_gt h

theorem cannot_split (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (big : L < (p:ℝ)*q)
    (u : f p * f q < 2 * f 1 * f (p*q))
    (v : f q * f r < 2 * f 1 * f (q*r))
    (w : f p * f r < 2 * f 1 * f (p*r))
    (bound : ArithmeticFunction ℝ → Prop) : ¬ Split L L f bound := by
  rintro ⟨a,b,ha,hb,_,_,eq⟩
  have r₁ : L < (p:ℝ)*r := big.trans_le
    (mul_le_mul_of_nonneg_left (by exact_mod_cast qr.le) (by positivity))
  have r₂ : L < (q:ℝ)*r := r₁.trans_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast pq.le) (by positivity))
  apply no_triangle (x:=skew a b p) (y:=skew a b q) (z:=skew a b r)
  · rw [determinant hp hq pq.ne ha hb big eq]; exact sub_neg.mpr u
  · rw [determinant hq hr qr.ne ha hb r₂ eq]; exact sub_neg.mpr v
  · rw [determinant hp hr (pq.trans qr).ne ha hb r₁ eq]; exact sub_neg.mpr w

end
end Erdos287.Scheme13Triangle
