import Erdos287.Scheme15PinEntropy

/-! A connected arithmetic counterexample to the unrestricted
row-count test. These are local choices, not an exceptional set. -/
namespace Erdos287.Scheme15Pin
open Finset Scheme4 Scheme9Paths Scheme14Cycles

def primes700 : Fin 4 → ℕ := ![29,37,41,47]
def pins700 : Fin 4 → Finset ℕ := ![{16,18},{12,16},{10,12},{12,14}]
def starts700 : Fin 5 → ℕ := ![406,696,376,369,517]
def rows700 : Fin 5 → Finset (Fin 4) := ![{0,1},{0,2},{0,3},{1,2},{1,3}]
def site700 (e : Fin 5) (p : Fin 4) := (starts700 e+1)/primes700 p
def yes700 : Fin 4 → Finset ℕ := ![{13,14,16,18,20,24},
  {7,8,9,10,11,12,13,14,16},{7,8,9,10,12,17},{6,7,8,11,12,13,14}]
def no700 : Fin 4 → Finset ℕ := ![{12,16,18},{9,12,16},{7,10,11,12},{5,7,9,10,12,14}]
def allowed700 := prune (fun p => arithOptions (700/3) 700 (primes700 p)) pins700

theorem high700 {m : ℕ} (hm : 300 ≤ m ∧ m < 700) : High 700 m := by
  refine ⟨?_,hm.2⟩
  have em : (5:ℝ)/2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have lim := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 700) (by norm_num) em
  have hi : (300:ℝ) ≤ m := by exact_mod_cast hm.1
  norm_num
  linarith

theorem primes700_ok : (∀ p, (primes700 p).Prime ∧ 700 < (primes700 p)^2) ∧
    (∀ p, ∀ j ∈ pins700 p, EntropyPin 700 2 (primes700 p) j) := by
  have data : ∀ p, ∀ j ∈ pins700 p, ∃ n ∈ ({463,521,443,593,409,491,563,659} : Finset ℕ),
      (300 ≤ min (j*primes700 p) n ∧ min (j*primes700 p) n < 700) ∧
      (j*primes700 p+1 = n ∨ n+1 = j*primes700 p) ∧ n.Prime ∧ 350 < n := by
    decide +kernel
  refine ⟨by decide +kernel,?_⟩
  intro p j hj
  obtain ⟨n,_,lo,d,pr,lt⟩ := data p j hj
  refine ⟨_,n,n,high700 lo,?_,pr,lt,dvd_refl _,?_⟩
  · unfold Connects
    omega
  · rw [show entropyList 700 2 = ∅ by decide +kernel]
    simp

theorem edges700_ok : ArithmeticEdges 700 primes700 rows700 site700 := by
  have links : ∀ e, (300 ≤ starts700 e ∧ starts700 e < 700) ∧
      ∃ p ∈ rows700 e, ∃ r ∈ rows700 e,
        site700 e p * primes700 p = starts700 e ∧
        site700 e r * primes700 r = starts700 e + 1 := by decide +kernel
  intro e
  obtain ⟨h,p,hp,r,hr,l,u⟩ := links e
  exact ⟨p,hp,r,hr,starts700 e,high700 h,Or.inl ⟨l,u⟩⟩

theorem patterns700 : ∀ p, yes700 p ∈ allowed700 p ∧ no700 p ∈ allowed700 p := by
  simp only [allowed700,prune,mem_filter,arith_mem]
  decide +kernel

theorem counterexample700 :
    (∀ p, ∀ j ∈ pins700 p, EntropyPin 700 2 (primes700 p) j) ∧
    ArithmeticEdges 700 primes700 rows700 site700 ∧
    (∀ p : Fin 4, p ≠ 0 → ∃ e, rows700 e = {0,p}) ∧
    (∀ e e', rows700 e = rows700 e' → e = e') ∧
    Free rows700 site700 allowed700 univ ∧
    (multiRows rows700 allowed700 univ).card < (univ : Finset (Fin 5)).card ∧
    Realizable rows700 site700 allowed700 := by
  have marks : ∀ e, ∀ p ∈ rows700 e, site700 e p ∈ yes700 p ∧
      site700 e p ∉ no700 p := by decide +kernel
  refine ⟨primes700_ok.2,edges700_ok,by decide +kernel,by decide +kernel,?_,?_,?_⟩
  · exact fun e _ p hp => ⟨_,(patterns700 p).2,(marks e p hp).2⟩
  · exact lt_of_le_of_lt (Finset.card_le_univ _) (by simp)
  · refine ⟨yes700,fun p => (patterns700 p).1,?_⟩
    intro e
    obtain ⟨p,hp⟩ := (show ∀ e, (rows700 e).Nonempty by decide +kernel) e
    exact ⟨p,hp,(marks e p hp).1⟩

end Erdos287.Scheme15Pin
