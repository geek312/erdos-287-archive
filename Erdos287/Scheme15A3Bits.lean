import Erdos287.Scheme14A3
namespace Erdos287.Scheme15A3
open Finset Scheme4
set_option maxHeartbeats 400000
set_option maxRecDepth 24000

def add (p d S : ℕ) : ℕ :=
  S ||| ((S <<< d) ||| (S >>> (p-d)))

def run (p D i j l : ℕ) : ℕ → ℕ
  | 0 => 1 <<< (((D/i)+(D/j))%p)
  | n+1 =>
    let S := run p D i j l n
    if l+n=i ∨ l+n=j then S else add p (D/(l+n)%p) S

def check (p i j l b : ℕ) : Bool :=
  (run p (lcmUpTo b) i j l (b+1-l))%2 == 0

variable {p i j l b n D S u v : ℕ}

/-- Retain the unwrapped copy as well. Only the low p bits are used by
the proof. No mask or large power in the exported statements is needed. -/
theorem step (hp : 0 < p) (h : S.testBit (u%p) = true) :
    (add p (v%p) S).testBit ((u+v)%p) = true := by
  have a := Nat.mod_lt u hp
  have b := Nat.mod_lt v hp
  rw [add,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Nat.add_mod u v p]
  by_cases f : u%p+v%p < p
  · rw [Nat.mod_eq_of_lt f,Nat.add_sub_cancel]
    have l : u%p+v%p ≥ v%p := by omega
    simp only [h,decide_eq_true l,Bool.true_and,Bool.true_or,Bool.or_true]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),
      show p - v%p + (u%p + v%p - p) = u%p by omega,h]
    simp

theorem preserve (p d : ℕ) (h : S.testBit u = true) :
    (add p d S).testBit u = true := by rw [add,Nat.testBit_or,h];rfl

theorem covers (hp : 0<p) (ij : i ≠ j) (n : ℕ) (T : Finset ℕ) (a : i ∈ T) (c : j ∈ T)
    (range : ∀ k ∈ T, k=i ∨ k=j ∨ l ≤ k ∧ k < l+n) :
    (run p D i j l n).testBit ((∑ k ∈ T,D/k)%p) = true := by
  induction n generalizing T with
  | zero =>
    have id : T = {i,j} := by
      ext k
      simp only [mem_insert,mem_singleton]
      constructor
      · intro h
        have w := range k h
        omega
      rintro (rfl|rfl) <;> assumption
    rw [id,sum_insert (by simpa using ij),sum_singleton,run,Nat.testBit_shiftLeft]
    simp
  | succ n ih =>
    rw [run]
    by_cases h : l+n ∈ T ∧ l+n ≠ i ∧ l+n ≠ j
    · have y := ih (T.erase (l+n)) (mem_erase.mpr ⟨Ne.symm h.2.1,a⟩)
        (mem_erase.mpr ⟨Ne.symm h.2.2,c⟩) (fun k hk => by
          obtain ⟨ne,g⟩ := mem_erase.mp hk
          have := range k g
          omega)
      have eq : ∑ k ∈ T,D/k = (∑ k ∈ T.erase (l+n),D/k) + D/(l+n) :=
        (sum_erase_add _ _ h.1).symm
      rw [if_neg (not_or.mpr h.2),eq]
      exact step hp y
    · have y := ih T a c (fun k hk => by
        have m := range k hk
        by_cases e : k=l+n
        · subst k
          by_cases v : l+n=i
          · exact Or.inl v
          exact Or.inr (Or.inl (by by_contra w;exact h ⟨hk,v,w⟩))
        omega)
      split
      · exact y
      · exact preserve _ _ y

theorem sound (hp : 0<p) (ij : i ≠ j) (test : check p i j l b = true)
    (T : Finset ℕ) (a : i ∈ T) (c : j ∈ T) (sub : T ⊆ Icc l b) :
    ¬ p ∣ cofactorNumerator b T := by
  intro h
  have r := covers (D:=lcmUpTo b) (l:=l) hp ij (b+1-l) T a c (fun k hk => by
    obtain ⟨lb,ub⟩ := mem_Icc.mp (sub hk)
    omega)
  change p ∣ (∑ k ∈ T,lcmUpTo b/k) at h
  rw [Nat.mod_eq_zero_of_dvd h] at r
  unfold check at test
  rw [Nat.mod_two_eq_zero_iff_testBit_zero.mp (eq_of_beq test)] at r
  contradiction

theorem prime_check {r : ℕ} (p₁ : 1 < p) (hi : p < (r+1)^2)
    (e : Nat.gcd p (Nat.factorial r) = 1) : p.Prime := by
  by_contra bad
  have le := Nat.minFac_sq_le_self (by omega : 0 < p) bad
  have h : p.minFac ≤ r := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 2).trans le)) hi
  have dv := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos _) h)
  rw [e] at dv
  exact (Nat.minFac_prime (ne_of_gt p₁)).not_dvd_one dv

end Erdos287.Scheme15A3
