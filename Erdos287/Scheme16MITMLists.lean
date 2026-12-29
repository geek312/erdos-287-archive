import Erdos287.Scheme15A3Window
namespace Erdos287.Scheme16MITM
open Finset Scheme4 Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 48000

/-- The fuel permits ordinary structural recursion. If it is ever
exhausted, concatenation still retains every possible residue. -/
def weave : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | n+1, x::xs, y::ys =>
    if x ≤ y then x :: weave n xs (y::ys) else y :: weave n (x::xs) ys

/-- Adding d modulo p rotates a sorted list at the unique wrap point. -/
def insertShift (p d : ℕ) (xs : List ℕ) : List ℕ :=
  let f := fun x => decide (x+d<p)
  let ys := xs.dropWhile f ++ xs.takeWhile f
  weave (2*xs.length) xs (ys.map (fun x => (x+d)%p))

def weight (positive : Bool) (p x : ℕ) : ℕ :=
  if positive then x%p else (p-x%p)%p

def sums (positive : Bool) (p D seed : ℕ) : List ℕ → List ℕ
  | [] => [seed%p]
  | j::js => insertShift p (weight positive p (D/j)) (sums positive p D seed js)

def ordered (k : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => decide (k ≤ x) && ordered x xs

def apart : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _+1, [], _ => true
  | _+1, _::_, [] => true
  | n+1, x::xs, y::ys =>
    if x < y then apart n xs (y::ys)
    else if y < x then apart n (x::xs) ys
    else false

def passes (xs ys : List ℕ) :=
  ordered 0 xs && ordered 0 ys && apart (xs.length+ys.length+1) xs ys

def free (l b i j : ℕ) :=
  (List.range' l (b+1-l)).filter (fun k => k != i && k != j)

def mitm (p i j l b : ℕ) : Bool :=
  let D := lcmUpTo b
  let ks := free l b i j
  let h := ks.length/2
  passes (sums true p D (D/i+D/j) (ks.take h)) (sums false p D 0 (ks.drop h))

theorem in_weave (n : ℕ) (xs ys : List ℕ) (k : ℕ) :
    k ∈ weave n xs ys ↔ k ∈ xs ∨ k ∈ ys := by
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
        split <;> simp only [List.mem_cons,ih] <;> tauto

theorem in_shift {p d x : ℕ} {xs : List ℕ} (h : x ∈ xs) :
    x ∈ insertShift p d xs ∧ (x+d)%p ∈ insertShift p d xs := by
  let f := fun k => decide (k+d<p)
  have t : x ∈ xs.takeWhile f ++ xs.dropWhile f := by simpa
  have u : x ∈ xs.dropWhile f ++ xs.takeWhile f :=
    List.mem_append.mpr (List.mem_append.mp t).symm
  unfold insertShift
  exact ⟨(in_weave ..).mpr (Or.inl h),
    (in_weave ..).mpr (Or.inr (List.mem_map.mpr ⟨x,u,rfl⟩))⟩

end Erdos287.Scheme16MITM
