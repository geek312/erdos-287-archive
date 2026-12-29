import Erdos287.Scheme13SignedRows
import Erdos287.Scheme13Endpoint
import Erdos287.Scheme13BasicRows

/-! Split the discrepancy of each primitive arithmetic progression
at each of the two endpoints, including the slope in the modulus. -/
namespace Erdos287.Scheme13Strip
open Finset Erdos287GapTheory.AffineSieve LocalModel Scheme10Far Scheme11Grouped
open Scheme12Fibers Scheme13SignedRows Scheme13Packets Scheme13Endpoint
open scoped Classical
open private interval_count from Erdos287.Scheme11GroupedSieve
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A d e : ι → ℕ}
  {i j : ι} {P T t L U : ℕ}

/-- A single residue independent of the interval and of the test. -/
def Matches (A d e : ι → ℕ) (i j : ι) (P t r : ℕ) : Prop :=
  let q := A i * modulus d e P t
  r < q ∧ r.Coprime q ∧ ∀ L U f,
    row A d e i j P t L U f =
      ∑ n ∈ (Ioc (A i*L) (A i*U+1)).filter (fun n => n ≡ r [MOD q]), f n

def res (A d e : ι → ℕ) (i j : ι) (P t : ℕ) : ℕ :=
  if h : ∃ r, Matches A d e i j P t r then Nat.find h else 0

theorem match_row (s : System A P) (ne : i ≠ j) (hd : d ∈ marked T P i j)
    (he : e ∈ marked T P i j) (ht : 0 < t) (ok : allowed d e P t) :
    Matches A d e i j P t (res A d e i j P t) := by
  obtain ⟨d₀,d₁,d₂⟩ := mem_filter.mp hd
  obtain ⟨e₀,e₁,e₂⟩ := mem_filter.mp he
  have h : ∃ r, Matches A d e i j P t r :=
    (row_transform s d₀ e₀ ne (by simp [lcms,d₁,e₁]) (by simp [lcms,d₂,e₂]) ht).1 ok
  rw [res,dif_pos h]
  exact Nat.find_spec h

def low (x q : ℕ) : Prop := q ≤ ⌊(x:ℝ)^(49/100:ℝ)⌋₊

def portion (upper : Bool) (A : ι → ℕ) (i j : ι) (P x : ℕ) (d e : ι → ℕ) (t : ℕ) : ℝ :=
  let q := A i * modulus d e P t
  if allowed d e P t ∧ (if upper then ¬low x q else low x q)
  then error x q (res A d e i j P t) else 0

omit [DecidableEq ι] in
theorem joined (A d e : ι → ℕ) (i j : ι) (P x t : ℕ) :
    portion false A i j P x d e t + portion true A i j P x d e t =
    if allowed d e P t then error x (A i*modulus d e P t) (res A d e i j P t) else 0 := by
  by_cases ok : allowed d e P t <;> by_cases q : low x (A i*modulus d e P t) <;>
    simp [portion,ok,q]

theorem split_row (s : System A P) (ne : i ≠ j)
    (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j) (ht : 0 < t) (hu : L ≤ U) :
    row A d e i j P t L U prime = principal (A i) P L U d e t +
      (portion false A i j P (A i*U+1) d e t + portion true A i j P (A i*U+1) d e t) -
      (portion false A i j P (A i*L) d e t + portion true A i j P (A i*L) d e t) := by
  rw [joined,joined]
  by_cases ok : allowed d e P t
  · have h := match_row s ne hd he ht ok
    rw [if_pos ok,if_pos ok,principal,if_pos ok,h.2.2,
      ← totient_split s (mem_filter.mp hd).1 (mem_filter.mp he).1 ok i]
    unfold error
    rw [sub_div]
    linarith only [interval_count (M:=A i * modulus d e P t) (r:=res A d e i j P t)
      ((Nat.mul_le_mul_left (A i) hu).trans (Nat.le_succ _))]
  · have c := marked_remainder s ne hd he ht hu
    rw [cost,if_neg ok,abs_nonpos_iff,sub_eq_zero] at c
    rw [if_neg ok,if_neg ok,add_zero,sub_zero,c]

def side (h : Bool) (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K x : ℕ) :=
  pairRows l i j P T R K (portion h A i j P x)

def band (h : Bool) (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K L U : ℕ) :=
  side h A l i j P T R K (A i*U+1) - side h A l i j P T R K (A i*L)

theorem split_rows (s : System A P) (ne : i ≠ j) (hu : L ≤ U)
    (l : (ι → ℕ) → ℝ) (T : ℕ) (R : RosserCut) (K : ℕ) :
    contractedPairRows A l i j P T L U R K =
    Scheme12AuxRows.mainFactor (A i) P L U * formSum l i j P T R K +
      band false A l i j P T R K L U + band true A l i j P T R K L U := by
  rw [← principal_factor]
  unfold contractedPairRows band side pairRows rows
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => sum_congr rfl fun t ht => ?_
  rw [split_row s ne hd he (mem_Icc.mp ht).1 hu]
  ring

end
end Erdos287.Scheme13Strip
