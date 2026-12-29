import Erdos287.Scheme15Divisor
import Erdos287.Scheme16TypeIIEnergy
namespace Erdos287.Scheme16TypeII
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 500000

/-- Short entries n,m, positive frequency magnitudes h,k and |t₁|.
We work in one sign block, swapping entries to make the determinant positive. -/
@[ext] structure Entry where
  n : ℕ
  m : ℕ
  h : ℕ
  k : ℕ
  t : ℕ
  deriving DecidableEq

def det (x : Entry) := x.h*x.m - x.k*x.n

def key (A r : ℕ) (x : Entry) : ℕ × ℕ × ℕ := (2*A*(x.t*det x), r*(x.n*x.m), 2)

def coarse (x : Entry) := (x.n,x.t)

/-- Common upper box. Extra progression tests may be imposed freely. -/
structure Box (V H T : ℕ) (x : Entry) : Prop where
  np : 0 < x.n
  mp : 0 < x.m
  hp : 0 < x.h
  kp : 0 < x.k
  tp : 0 < x.t
  nv : x.n ≤ V
  mv : x.m ≤ V
  hh : x.h ≤ H
  kh : x.k ≤ H
  tt : x.t ≤ T

structure Off (V H T : ℕ) (x : Entry) : Prop extends Box V H T x where
  pos : x.k*x.n < x.h*x.m
  step : x.t ∣ Nat.dist x.n x.m

structure Budget (V H : ℕ) (D : ℝ) : Prop where
  one : 1 ≤ D
  tau : ∀ d : ℕ, d ≤ V*V → (d.divisors.card:ℝ) ≤ D
  hv : H ≤ V

variable {V H T : ℕ} {D : ℝ}

theorem Budget.nonneg (b : Budget V H D) : 0 ≤ D := zero_le_one.trans b.one

theorem Budget.v (b : Budget V H D) {n : ℕ} (h : n ≤ V) :
    (n.divisors.card:ℝ) ≤ D :=
  b.tau _ (h.trans (Nat.le_mul_self _))

theorem box_card {α β : Type} (S : Finset α) (R : Finset β)
    (f : α → β) (g : α → ℕ) (d : β → ℕ)
    (maps : ∀ x ∈ S, f x ∈ R)
    (dvd : ∀ x ∈ S, g x ∈ (d (f x)).divisors)
    (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y → x = y)
    (bd : ∀ b ∈ R, ((d b).divisors.card : ℝ) ≤ D) :
    (S.card:ℝ) ≤ R.card * D := by
  have h : S.card ≤ (R.sigma fun b => (d b).divisors).card := by
    apply card_le_card_of_injOn (fun x => ⟨f x, g x⟩)
    · exact fun x hx => mem_sigma.mpr ⟨maps _ hx,dvd _ hx⟩
    intro x hx y hy he
    exact inj x hx y hy (congrArg Sigma.fst he)
      (congrArg (fun a : Sigma (fun _ : β => ℕ) => a.2) he)
  refine (Nat.cast_le.mpr h).trans ?_
  rw [card_sigma,Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bd


end
end Erdos287.Scheme16TypeII
