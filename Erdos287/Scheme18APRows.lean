import Erdos287.Scheme17PruneTail

namespace Erdos287.Scheme18AP
open Finset Real Filter ArithmeticFunction Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

def pairs (m : ℕ) := range m ×ˢ range m

/-- The two rows after removal of their common content. -/
structure Rows (m : ℕ) where
  x : ℕ
  y : ℕ
  A : ℕ
  B : ℕ
  h : ℕ × ℕ → ℕ
  a : 0 < A
  b : 0 < B
  prim : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ B → ¬ p ∣ y-x
  gap : ∀ z ∈ pairs m, x+A*z.1+h z = y+B*z.2
  pos : ∀ z ∈ pairs m, 0 < h z
  good : ∀ z ∈ pairs m, h z ∣ x+A*z.1

variable {m : ℕ} (R : Rows m)

def occur (d : ℕ) := (pairs m).filter fun z => d ∣ R.h z

theorem endpoints {d : ℕ} {z : ℕ × ℕ} (hz : z ∈ occur R d) :
    d ∣ R.x+R.A*z.1 ∧ d ∣ R.y+R.B*z.2 := by
  obtain ⟨u,v⟩ := mem_filter.mp hz
  have h := v.trans (R.good z u)
  exact ⟨h, (R.gap z u) ▸ dvd_add h v⟩

theorem residue_one {p A : ℕ} (hp : p.Prime) (ha : ¬p ∣ A) (x : ℕ) :
    ∃ i < p, ((x+A*i:ℕ):ZMod p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let t := (1-(x:ZMod p))/(A:ZMod p)
  refine ⟨t.val,t.val_lt,?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have a : (A:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr ha
  unfold t
  field_simp
  ring

theorem prime_obstruction {p : ℕ} (hp : p.Prime) (le : p ≤ m) : p ∣ R.A*R.B := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra n
  obtain ⟨i,hi,s⟩ := residue_one hp (fun h => n (dvd_mul_of_dvd_left h _)) R.x
  obtain ⟨j,hj,t⟩ := residue_one hp (fun h => n (dvd_mul_of_dvd_right h _)) R.y
  have ij : (i,j) ∈ pairs m := mem_product.mpr ⟨mem_range.mpr (hi.trans_le le),
    mem_range.mpr (hj.trans_le le)⟩
  have e := congrArg (fun k : ℕ => (k:ZMod p)) (R.gap (i,j) ij)
  change ((R.x+R.A*i+R.h (i,j):ℕ):ZMod p) = ((R.y+R.B*j:ℕ):ZMod p) at e
  rw [Nat.cast_add,s,t] at e
  have z : p ∣ R.h (i,j) := (ZMod.natCast_eq_zero_iff _ _).mp (add_eq_left.mp e)
  exact one_ne_zero (s.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (z.trans (R.good _ ij))))

theorem step_lower : Chebyshev.theta m ≤ log ((R.A*R.B:ℕ):ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log,←vonMangoldt_sum]
  have ap := Nat.mul_pos R.a R.b
  apply le_trans (b:=∑ p ∈ m.primesLE, vonMangoldt p)
  · exact le_of_eq (sum_congr rfl fun p hp => (vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2).symm)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro p h
  obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp h
  exact Nat.mem_divisors.mpr ⟨prime_obstruction R hp le,ap.ne'⟩

theorem count_occur {d : ℕ} (hd : IsPrimePow d) :
    ((occur R d).card:ℝ) ≤ (m:ℝ)*((m:ℝ)/d+1) := by
  by_cases no : (occur R d) = ∅
  · rw [no,card_empty,Nat.cast_zero];positivity
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr no
  obtain ⟨p,k,hp,hk,rfl⟩ := hd
  have pr := Nat.prime_iff.mpr hp
  have pd := dvd_pow_self p hk.ne'
  have dp := pow_pos pr.pos k
  have cases : (p^k).Coprime R.A ∨ (p^k).Coprime R.B := by
    by_cases a : p ∣ R.A
    · right; apply Nat.Coprime.pow_left;apply pr.coprime_iff_not_dvd.mpr
      intro b
      obtain ⟨l,r⟩ := endpoints R hz
      exact R.prim p pr a b (Nat.dvd_sub
        ((Nat.dvd_add_left (dvd_mul_of_dvd_left b _)).mp (pd.trans r))
        ((Nat.dvd_add_left (dvd_mul_of_dvd_left a _)).mp (pd.trans l)))
    · exact Or.inl ((pr.coprime_iff_not_dvd.mpr a).pow_left _)
  rcases cases with co|co
  · have sub : occur R (p^k) ⊆ hits m (p^k) R.x R.A ×ˢ range m := by
      intro t ht
      obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp ht).1
      refine mem_product.mpr ⟨mem_filter.mpr ⟨l,?_⟩,r⟩
      rw [←Nat.cast_mul,←Nat.cast_add,Int.natAbs_natCast]
      exact (endpoints R ht).1
    apply (Nat.cast_le.mpr (card_le_card sub)).trans
    rw [card_product,card_range,Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hits_le dp (by simpa)) (by positivity)
  · have sub : occur R (p^k) ⊆ range m ×ˢ hits m (p^k) R.y R.B := by
      intro t ht
      obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp ht).1
      refine mem_product.mpr ⟨l,mem_filter.mpr ⟨r,?_⟩⟩
      rw [←Nat.cast_mul,←Nat.cast_add,Int.natAbs_natCast]
      exact (endpoints R ht).2
    apply (Nat.cast_le.mpr (card_le_card sub)).trans
    rw [card_product,card_range,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hits_le dp (by simpa)) (by positivity)

theorem repeated_step {a u i j d : ℕ} (hi : i < m) (hj : j < m) (ne : i ≠ j)
    (x : d ∣ a+u*i) (y : d ∣ a+u*j) : d ∣ u*m.factorial := by
  wlog lt : i < j generalizing i j
  · exact this hj hi ne.symm y x (by omega)
  have h := Nat.dvd_sub y x
  rw [Nat.add_sub_add_left,←Nat.mul_sub] at h
  exact h.trans (Nat.mul_dvd_mul_left u (Nat.dvd_factorial (by omega) (by omega)))

theorem repeated {d : ℕ} (n : 1 < (occur R d).card) : d ∣ R.A*R.B*m.factorial := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp n
  obtain ⟨a,b⟩ := endpoints R hi
  obtain ⟨c,f⟩ := endpoints R hj
  obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hi).1
  obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp hj).1
  by_cases h : i.1 = j.1
  · rw [mul_assoc]
    exact dvd_mul_of_dvd_right (repeated_step (mem_range.mp r) (mem_range.mp v)
      (fun eq => ne (Prod.ext h eq)) b f) _
  · rw [mul_comm R.A,mul_assoc]
    exact dvd_mul_of_dvd_right (repeated_step (mem_range.mp l) (mem_range.mp u) h a c) _


end
end Erdos287.Scheme18AP

