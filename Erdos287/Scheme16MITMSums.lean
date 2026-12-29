import Erdos287.Scheme16MITMCompare
namespace Erdos287.Scheme16MITM
open Finset Scheme4 Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 48000

variable {p D s : ℕ} {xs ys : List ℕ} {T U : Finset ℕ}

def total (D : ℕ) (T : Finset ℕ) := ∑ i ∈ T, D/i

def residues (b : Bool) (p D : ℕ) (T : Finset ℕ) :=
  ∑ i ∈ T, weight b p (D/i)

/-- Every subset sum survives every merge, regardless of order.
This inclusion is sufficient for a negative certificate. -/
theorem retain (b : Bool) (sub : ∀ i ∈ T, i ∈ xs) :
    (s + residues b p D T)%p ∈ sums b p D s xs := by
  induction xs generalizing T with
  | nil =>
    have e : T = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => List.not_mem_nil (sub i hi))
    simp [e,residues,sums]
  | cons i xs ih =>
    rw [sums]
    by_cases h : i∈T
    · have l : ∀ k ∈ T.erase i, k ∈ xs := by
        intro k hk
        obtain ⟨ne,q⟩ := mem_erase.mp hk
        exact (List.mem_cons.mp (sub _ q)).resolve_left ne
      have eq : residues b p D T = residues b p D (T.erase i) + weight b p (D/i) :=
        (sum_erase_add _ _ h).symm
      rw [eq,← add_assoc,← Nat.mod_add_mod]
      exact (in_shift (ih l)).2
    have l : ∀ k ∈ T, k ∈ xs := by
      intro k hk
      exact (List.mem_cons.mp (sub _ hk)).resolve_left (by rintro rfl;exact h hk)
    exact (in_shift (ih l)).1

theorem positive (T : Finset ℕ) :
    residues true p D T ≡ total D T [MOD p] := by
  induction T using Finset.induction_on with
  | empty => simp [residues,total,Nat.ModEq]
  | @insert i T h ih =>
    unfold residues total
    rw [sum_insert h,sum_insert h]
    exact (Nat.mod_modEq _ _).add ih

theorem negative (hp : 0<p) (T : Finset ℕ) :
    residues false p D T + total D T ≡ 0 [MOD p] := by
  induction T using Finset.induction_on with
  | empty => simp [residues,total,Nat.ModEq]
  | @insert i T h ih =>
    have m : weight false p (D/i) + D/i ≡ 0 [MOD p] := by
      have z := (Nat.mod_modEq (p-(D/i)%p) p).add (Nat.mod_modEq (D/i) p).symm
      rw [Nat.sub_add_cancel (Nat.mod_lt _ hp).le] at z
      exact z.trans (dvd_refl p).modEq_zero_nat
    unfold residues total
    rw [sum_insert h,sum_insert h,add_add_add_comm]
    simpa only [residues,total,zero_add] using m.add ih

theorem collision (hp : 0<p) (l : ∀ i ∈ T, i ∈ xs) (r : ∀ i ∈ U, i ∈ ys)
    (h : p ∣ s + total D T + total D U)
    (ok : passes (sums true p D s xs) (sums false p D 0 ys) = true) : False := by
  have e : s + residues true p D T ≡ 0 + residues false p D U [MOD p] := by
    rw [zero_add]
    exact ((positive T).add_left s).trans
      (Nat.ModEq.add_right_cancel' _ (h.modEq_zero_nat.trans (negative hp U).symm))
  apply disjoint_of_passes ok (retain true l)
  rw [show (s+residues true p D T)%p=(0+residues false p D U)%p from e]
  exact retain false r

end Erdos287.Scheme16MITM
