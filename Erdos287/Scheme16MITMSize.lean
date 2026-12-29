import Erdos287.Scheme16MITMLists
namespace Erdos287.Scheme16MITM
open Finset Scheme4 Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 48000

theorem weave_length (n : ℕ) (xs ys : List ℕ) :
    (weave n xs ys).length = xs.length + ys.length := by
  induction n generalizing xs ys with
  | zero => simp [weave]
  | succ n ih =>
    cases xs with
    | nil => simp [weave]
    | cons x xs =>
      cases ys with
      | nil => simp [weave]
      | cons y ys =>
        rw [weave]
        split <;> simp only [List.length_cons, ih] <;> omega

theorem shift_length (p d : ℕ) (xs : List ℕ) :
    (insertShift p d xs).length = 2 * xs.length := by
  let f := fun x => decide (x+d<p)
  have t : (xs.takeWhile f).length + (xs.dropWhile f).length = xs.length := by
    rw [← List.length_append,List.takeWhile_append_dropWhile]
  unfold insertShift
  dsimp only
  rw [weave_length,List.length_map,List.length_append,add_comm (List.length (xs.dropWhile f)),t,
    two_mul]

/-- Exact entry count including possible collisions within a half. -/
theorem sums_length (b : Bool) (p D s : ℕ) (ks : List ℕ) :
    (sums b p D s ks).length = 2 ^ ks.length := by
  induction ks with
  | nil => simp [sums]
  | cons k ks ih => rw [sums,shift_length,ih,List.length_cons,pow_succ,mul_comm]

theorem half_lengths (p D s : ℕ) (ks : List ℕ) :
    (sums true p D s (ks.take (ks.length/2))).length = 2 ^ (ks.length/2) ∧
    (sums false p D 0 (ks.drop (ks.length/2))).length = 2 ^ ((ks.length+1)/2) := by
  rw [sums_length,sums_length,List.length_take,List.length_drop,
    min_eq_left (by omega : ks.length/2 ≤ ks.length),
    show ks.length - ks.length/2 = (ks.length+1)/2 by omega]
  exact ⟨rfl,rfl⟩

end Erdos287.Scheme16MITM
