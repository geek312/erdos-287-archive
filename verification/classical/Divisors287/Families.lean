import Divisors287.Survival
import Divisors287.PositiveMass
import Divisors287.WeightMean
import Erdos287.ClassicalDI.Template145.Concrete

/-! Clusters of adjacent multiples with fixed cofactor. -/
namespace Erdos287.Denominator
open Finset ClassicalDI ClassicalDI.Moments145
noncomputable section
set_option maxHeartbeats 1200000

/-- The left member of a pair with consecutive cofactors. -/
def pairAt (D M b z : ℕ) : Prop :=
  (389970 / 1060001:ℝ) * M < z ∧ z + 1 ≤ M ∧
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z = b * p ∧ z + 1 = (b+1) * q ∧
    M < D * p ∧ M < D * q ∧ B (M/p) < p ∧ B (M/q) < q

def family (D M b : ℕ) (Z : Finset ℕ) : Prop :=
  0 < b ∧ b < D ∧ ∀ z ∈ Z, pairAt D M b z

def large (D M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (mass S).den.primeFactors.filter (fun p => M < D * p)

/-- Uncovered starts in the part of the interval used by the sieve. -/
def missed (M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range M).filter (fun z => (389970 / 1060001:ℝ) * M < z ∧ z ∉ S ∧ z+1 ∉ S)

variable {D M b : ℕ} {S Z : Finset ℕ}

theorem in_large (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) {p n : ℕ} (hp : p.Prime)
    (h : M < D * p) (hb : B (M/p) < p) (hn : n ∈ S) (hd : p ∣ n) :
    p ∈ large D M S := mem_filter.mpr
  ⟨Nat.mem_primeFactors.mpr ⟨hp,(survives hp hS hb).mpr ⟨n,hn,hd⟩,
    (mass S).den_ne_zero⟩,h⟩

theorem charge (H : family D M b Z) (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) :
    Z.card ≤ (missed M S).card + 2*(large D M S).card := by
  let P := large D M S
  let T := P.image (fun p => b*p)
  let U := P.image (fun p => (b+1)*p-1)
  have h : Z ⊆ missed M S ∪ (T ∪ U) := by
    intro z hz
    obtain ⟨lo,hi,p,q,hp,hq,e,f,r,s,v,w⟩ := H.2.2 z hz
    by_cases u : z ∈ S
    · have h := in_large hS hp r v u (by rw [e]; exact dvd_mul_left _ _)
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_,h,e.symm⟩))
    by_cases a : z+1 ∈ S
    · have h := in_large hS hq s w a (by rw [f]; exact dvd_mul_left _ _)
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,h,by rw [← f]; omega⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hi,lo,u,a⟩)
  have h₁ : T.card ≤ P.card := card_image_le
  have h₂ : U.card ≤ P.card := card_image_le
  change Z.card ≤ (missed M S).card + 2*P.card
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (by omega)) _))

theorem family.disjoint (H : family D M b Z) {x y : ℕ} (hx : x ∈ Z) (hy : y ∈ Z)
    (hlt : x < y) : x+1 < y := by
  obtain ⟨_,_,_,q,_,_,_,h,_,_,_,_⟩ := H.2.2 _ hx
  obtain ⟨_,_,_,q',_,_,_,h',_,_,_,_⟩ := H.2.2 _ hy
  have z : q < q' := by
    by_contra! he
    have ht := Nat.mul_le_mul_left (b+1) he
    omega
  have u := Nat.mul_le_mul_left (b+1) (show q+1 ≤ q' from z)
  rw [Nat.mul_add, mul_one] at u
  have := H.1
  omega

theorem harmonic_margin (h : 100000 ≤ M) :
    (M:ℝ) / Real.exp 1 + 1 < (389970 / 1060001:ℝ) * M := by
  have h₀ : (100000:ℝ) ≤ M := by exact_mod_cast h
  have e : (1:ℝ) / Real.exp 1 < 40320/109601 := by
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.exp_one_gt_d9]
  have s := mul_lt_mul_of_pos_right e (show (0:ℝ) < M by linarith)
  rw [div_mul_eq_mul_div,one_mul] at s
  linarith

end
end Erdos287.Denominator
