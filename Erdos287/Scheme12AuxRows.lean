import Erdos287.Scheme11SelbergAux

/-! Exact reduction of the auxiliary Selberg square to prime progression sums.
The joint modulus uses the lcm of the two auxiliary divisors. All compatibility
checks are retained inside the signed principal form. -/
namespace Erdos287.Scheme12AuxRows
open Finset Erdos287GapTheory.AffineSieve LocalModel Scheme11Grouped
open Scheme11SelbergAux (Q square_expansion pair_majorant)
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → ℕ} {P T L U r u : ℕ} {R : ℝ} {i j : ι} {d e : ι → ℕ}

def quad (l : (ι → ℕ) → ℝ) (i j : ι) (P T : ℕ) (R : ℝ)
    (f : (ι → ℕ) → (ι → ℕ) → ℕ → ℝ) : ℝ :=
  ∑ d ∈ marked T P i j, ∑ e ∈ marked T P i j,
    ∑ r ∈ Icc 1 ⌊R⌋₊, ∑ u ∈ Icc 1 ⌊R⌋₊,
      l d * l e * (Scheme11SelbergAux.coeff P R r * Scheme11SelbergAux.coeff P R u) *
        f d e (Nat.lcm r u)

def density (d e : ι → ℕ) (P t : ℕ) : ℝ :=
  if allowed d e P t then 1 / (((jointMod (d,e)).totient:ℝ) * t.totient) else 0

def mainForm (l : (ι → ℕ) → ℝ) (i j : ι) (P T : ℕ) (R : ℝ) : ℝ :=
  quad l i j P T R (fun d e t => density d e P t)

def mainFactor (a P L U : ℕ) : ℝ :=
  (((a*U+1).primeCounting:ℝ) - (a*L).primeCounting) / ((a:ℝ) * P.totient)

def totalCost (l : (ι → ℕ) → ℝ) (i j : ι) (P T : ℕ) (R : ℝ) (a L U : ℕ) : ℝ :=
  ∑ d ∈ marked T P i j, ∑ e ∈ marked T P i j,
    ∑ r ∈ Icc 1 ⌊R⌋₊, ∑ u ∈ Icc 1 ⌊R⌋₊,
      |l d * l e * (Scheme11SelbergAux.coeff P R r * Scheme11SelbergAux.coeff P R u)| *
        cost a P L U d e (Nat.lcm r u)

set_option maxHeartbeats 1200000 in
theorem square_transform (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T L U : ℕ) (R : ℝ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc L U, presieve P n * weight A (marked T P i j) l n *
      f (form A i n) * (Q P R (form A j n))^2) =
      quad l i j P T R (fun d e t => row A d e i j P t L U f) := by
  simp_rw [mul_right_comm _ (f _) ((Q _ _ _)^2),quadratic_expansion,
    Finset.mul_sum,Finset.sum_mul,square_expansion,Finset.mul_sum,Finset.sum_mul]
  unfold quad
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  dsimp only [row]
  rw [sum_filter,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [lcm_conditions,cell,lcms,presieve]
  split_ifs <;> simp_all

/-- Compatible monomials occupy one primitive progression, with the same
residue for all tests and intervals. The two auxiliary factors cost at
most the square of the cutoff, even when they overlap. -/
theorem reduced_row (s : System A P) (ne : i ≠ j)
    (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j)
    (hr : r ∈ Icc 1 ⌊R⌋₊) (hu : u ∈ Icc 1 ⌊R⌋₊) :
    let t := Nat.lcm r u
    let m := A i * modulus d e P t
    (allowed d e P t →
      m ≤ A i * (P * (T^2 * ⌊R⌋₊^2)) ∧
      m.totient = A i * (P.totient * ((jointMod (d,e)).totient * t.totient)) ∧
      ∃ b < m, b.Coprime m ∧ ∀ L U f,
        row A d e i j P t L U f =
          ∑ p ∈ (Ioc (A i*L) (A i*U+1)).filter (fun p => p ≡ b [MOD m]), f p) ∧
    (¬allowed d e P t → ∀ L U f, row A d e i j P t L U f = 0) := by
  intro t m
  obtain ⟨d₀,d₁,d₂⟩ := mem_filter.mp hd
  obtain ⟨e₀,e₁,e₂⟩ := mem_filter.mp he
  have hi : lcms d e i = 1 := by simp [lcms,d₁,e₁]
  have hj : lcms d e j = 1 := by simp [lcms,d₂,e₂]
  obtain ⟨rp,rb⟩ := mem_Icc.mp hr
  obtain ⟨up,ub⟩ := mem_Icc.mp hu
  have th := row_transform s d₀ e₀ ne hi hj (Nat.lcm_pos rp up)
  refine ⟨fun ok => ⟨?_,totient_split s d₀ e₀ ok i,th.1 ok⟩,th.2⟩
  have tb : t ≤ ⌊R⌋₊^2 := by
    rw [sq]
    exact (Nat.lcm_le_mul rp up).trans (Nat.mul_le_mul rb ub)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (modulus_specs (v := (d,e)) d₀ e₀ ok.1).2.1 tb))

theorem main_identity (l : (ι → ℕ) → ℝ) (i j : ι) (P T : ℕ) (R : ℝ) (a L U : ℕ) :
    quad l i j P T R (principal a P L U) =
      mainFactor a P L U * mainForm l i j P T R := by
  unfold mainForm quad
  simp_rw [Finset.mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
  unfold principal density mainFactor
  split_ifs <;> simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv] <;> ring

theorem square_remainder (s : System A P) (l : (ι → ℕ) → ℝ) (ne : i ≠ j)
    (T : ℕ) (R : ℝ) (hLU : L ≤ U) :
    |(∑ n ∈ Icc L U, presieve P n * weight A (marked T P i j) l n *
      prime (form A i n) * (Q P R (form A j n))^2) -
      mainFactor (A i) P L U * mainForm l i j P T R| ≤
      totalCost l i j P T R (A i) L U := by
  rw [square_transform,← main_identity]
  unfold quad totalCost
  simp_rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_))))
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (marked_remainder s ne hd he (Nat.lcm_pos (mem_Icc.mp hr).1 (mem_Icc.mp hu).1) hLU)
    (abs_nonneg _)

theorem pair_bound (s : System A P) (l : (ι → ℕ) → ℝ) (ne : i ≠ j)
    (hT : T ≤ L) (hR : 1 ≤ R) (hL : ⌊R⌋₊ ≤ L) (hLU : L ≤ U) :
    (∑ n ∈ Icc L U, presieve P n * weight A (support T P) l n *
      prime (form A i n) * prime (form A j n)) ≤
      mainFactor (A i) P L U * mainForm l i j P T R +
      totalCost l i j P T R (A i) L U := by
  refine (pair_majorant s l i j hT hR hL).trans ?_
  rw [← sub_le_iff_le_add']
  exact (le_abs_self _).trans (square_remainder s l ne T R hLU)

end
end Erdos287.Scheme12AuxRows
