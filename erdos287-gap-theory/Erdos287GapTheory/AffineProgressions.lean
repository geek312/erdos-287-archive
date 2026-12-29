import Erdos287GapTheory.Constellation
import Erdos287GapTheory.MaynardBridge

namespace Erdos287GapTheory.AffineSieve
open Finset

/-- The adjacent-multiple identity precludes a shared factor, at every n. -/
theorem pairwise_coprime_values {u v W : ℕ} (uw : u ∣ W) (vw : v ∣ W)
    (huv : u < v) (du : v-u ∣ u) (dv : v-u ∣ v) (n : ℕ) :
    ((W/u)*n+1).Coprime ((W/v)*n+1) := by
  let p := (W/u)*n+1
  let q := (W/v)*n+1
  let g := Nat.gcd p q
  have hp : g ∣ (u/(v-u))*p := (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)
  have hq : g ∣ (v/(v-u))*q := (Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)
  have he : (v/(v-u))*q = (u/(v-u))*p+1 := Constellation.adjacent_identity uw vw huv du dv n
  rw [he] at hq
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hp).mpr hq)

/-- The simultaneous affine divisibility conditions form one residue class
modulo the product when the coordinate moduli are pairwise coprime. -/
theorem affine_crt {ι : Type*} [Fintype ι] (A m : ι → ℕ)
    (hA : ∀ i, (A i).Coprime (m i))
    (hm : Pairwise fun i j => (m i).Coprime (m j)) :
    ∃ z : ZMod (∏ i, m i), ∀ n : ℕ,
      (∀ i, m i ∣ form A i n) ↔ (n : ZMod (∏ i, m i)) = z := by
  classical
  choose r hr hur using fun i => show ∃ x, _ ∧ ∀ y, _ → y=x from affine_root (hA i)
  let E := ZMod.prodEquivPi m hm
  refine ⟨E.symm r, fun n => ?_⟩
  have coord (i : ι) : m i ∣ form A i n ↔ (n : ZMod (m i)) = r i := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [form,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    exact ⟨fun h => hur i _ h, fun h => h ▸ hr i⟩
  have cast_at (i : ι) : E (n : ZMod (∏ i, m i)) i = (n : ZMod (m i)) := by
    simp [E]
  constructor
  · intro hn
    apply E.injective
    rw [E.apply_symm_apply]
    exact funext fun i => (cast_at i).trans ((coord i).mp (hn i))
  · intro hn i
    apply (coord i).mpr
    rw [← cast_at,hn,E.apply_symm_apply]

theorem affine_class_count {ι : Type*} [Fintype ι] (A m : ι → ℕ)
    (hA : ∀ i, (A i).Coprime (m i)) (hm : Pairwise fun i j => (m i).Coprime (m j))
    (hp : 0 < ∏ i, m i) :
    ∃ v < ∏ i, m i, ∀ a b : ℕ,
      ((Finset.filter (fun n => ∀ i, m i ∣ form A i n) (Ico a b)).card : ℤ) =
        max (⌈((b:ℚ)-v)/(∏ i, m i : ℕ)⌉ - ⌈((a:ℚ)-v)/(∏ i, m i : ℕ)⌉) 0 := by
  classical
  obtain ⟨z,hz⟩ := affine_crt A m hA hm
  let _ : NeZero (∏ i, m i) := ⟨hp.ne'⟩
  refine ⟨z.val,ZMod.val_lt z,fun a b => ?_⟩
  have hset : ((Ico a b).filter (fun n => ∀ i, m i ∣ form A i n)) =
      ((Ico a b).filter fun n => n ≡ z.val [MOD ∏ i, m i]) := by
    ext n
    simp only [mem_filter,hz,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  rw [hset,Nat.Ico_filter_modEq_card a b hp]

/-- All prime factors of a slope may be included in the pre-sieving modulus.
The Euler factor then exactly cancels the dilation by the slope. -/
theorem phi_slope_presieve {A P : ℕ} (hA : A ≠ 0) (hP : P ≠ 0)
    (h : A.primeFactors ⊆ P.primeFactors) : (A*P).totient = A*P.totient := by
  have hset : (A*P).primeFactors = P.primeFactors := by
    rw [Nat.primeFactors_mul hA hP,Finset.union_eq_right.mpr h]
  have h1 := Nat.totient_mul_prod_primeFactors (A*P)
  rw [hset] at h1
  have h2 := Nat.totient_mul_prod_primeFactors P
  apply Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp) :
    0 < ∏ p ∈ P.primeFactors, p)
  calc
    _ = A*(P*∏ p ∈ P.primeFactors, (p-1)) := h1.trans (Nat.mul_assoc _ _ _)
    _ = A*(P.totient*∏ p ∈ P.primeFactors, p) := by rw [h2]
    _ = _ := (Nat.mul_assoc _ _ _).symm

theorem phi_prime_modulus {A P m : ℕ} (hA : A ≠ 0) (hP : P ≠ 0)
    (h : A.primeFactors ⊆ P.primeFactors) (hm : (A*P).Coprime m) :
    (A*P*m).totient = A*(P.totient*m.totient) := by
  rw [Nat.totient_mul hm,phi_slope_presieve hA hP h,mul_assoc]

end Erdos287GapTheory.AffineSieve
