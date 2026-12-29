import Erdos287.Scheme18APConsequences
import Erdos287.Scheme13Window

namespace Erdos287.Scheme19AP
open Finset Filter Real Scheme18AP ArithmeticFunction
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {m : ℕ} (R : Rows m)

theorem ap_image_size {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : ¬p ∣ a)
    (le : m ≤ p) (x : ℕ) :
    ((range m).image (fun i => ((x+a*i:ℕ):ZMod p))).card = m := by
  let : Fact p.Prime := ⟨hp⟩
  conv_rhs => rw [←card_range m]
  apply card_image_iff.mpr
  intro i hi j hj h
  simp only [Nat.cast_add,Nat.cast_mul,add_right_inj] at h
  have ne : (a:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr ha
  have e := congrArg ZMod.val (mul_left_cancel₀ ne h)
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le le),
    Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le le)] at e

/-- Common residues of the two rows must be zero. Hence primes up to
twice the length minus two divide the product of the steps. -/
theorem doubled_obstruction {p : ℕ} (hp : p.Prime) (le : p ≤ 2*m-2) : p ∣ R.A*R.B := by
  by_cases small : p ≤ m
  · exact prime_obstruction R hp small
  let : Fact p.Prime := ⟨hp⟩
  by_contra h
  let U := (range m).image (fun i => ((R.x+R.A*i:ℕ):ZMod p))
  let V := (range m).image (fun i => ((R.y+R.B*i:ℕ):ZMod p))
  have a : U.card = m := ap_image_size hp (fun u => h (dvd_mul_of_dvd_left u _)) (by omega) _
  have b : V.card = m := ap_image_size hp (fun u => h (dvd_mul_of_dvd_right u _)) (by omega) _
  have sub : U ∩ V ⊆ {0} := by
    intro t ht
    obtain ⟨l,r⟩ := mem_inter.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp l
    obtain ⟨j,hj,eq⟩ := mem_image.mp r
    have z : (i,j) ∈ pairs m := mem_product.mpr ⟨hi,hj⟩
    have g := congrArg (fun k : ℕ => (k:ZMod p)) (R.gap (i,j) z)
    change ((R.x+R.A*i+R.h (i,j):ℕ):ZMod p) = ((R.y+R.B*j:ℕ):ZMod p) at g
    rw [Nat.cast_add,eq] at g
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp (add_eq_left.mp g)
    exact mem_singleton.mpr ((ZMod.natCast_eq_zero_iff _ _).mpr (dv.trans (R.good _ z)))
  have v := card_le_univ (U ∪ V)
  rw [ZMod.card] at v
  have w := card_le_card sub
  rw [card_singleton] at w
  have t := card_union_add_card_inter U V
  have := hp.two_le
  omega

theorem doubled_theta :
    Chebyshev.theta ((2*m-2:ℕ):ℝ) ≤ log ((R.A*R.B:ℕ):ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log,←vonMangoldt_sum]
  have ap := Nat.mul_pos R.a R.b
  apply le_trans (b:=∑ p ∈ (2*m-2).primesLE, vonMangoldt p)
  · exact le_of_eq (sum_congr rfl fun p hp => (vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2).symm)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro p h
  obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp h
  exact Nat.mem_divisors.mpr ⟨doubled_obstruction R hp le,ap.ne'⟩

end
end Erdos287.Scheme19AP
