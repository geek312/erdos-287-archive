import Erdos287.Scheme14LogQuantity

/-! The q₀=a=1 specialization of Lichtman, Theorem 1.8.
The sign of a nonzero frequency can be handled by conjugation.
All three short-index cutoffs can be absorbed into the coefficient. -/
namespace Erdos287.Scheme15Spectral
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1400000

structure Packet where
  C : ℝ
  D : ℝ
  U : ℝ
  V : ℝ
  W : ℝ
  g : ℝ → ℂ
  f : ℝ → ℂ
  b : ℕ → ℕ → ℕ → ℂ

def Smooth (A : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  ContDiff ℝ ⊤ g ∧ tsupport g ⊆ Set.Ioc 1 2 ∧
  ∀ n : ℕ, ∀ x : ℝ, ‖iteratedDeriv n g x‖ ≤ A n

def Valid (A : ℕ → ℝ) (t : Packet) : Prop :=
  1 ≤ t.C ∧ 1 ≤ t.D ∧ 1 ≤ t.U ∧ 1 ≤ t.V ∧ 1 ≤ t.W ∧
  Smooth A t.g ∧ Smooth A t.f

def window (x : ℝ) : Finset ℕ := Ioc ⌊x⌋₊ ⌊2*x⌋₊

def phase (w u v c d : ℕ) : ℂ :=
  Complex.exp (2*π*Complex.I*(w:ℂ)*
    ((↑((↑(u*d:ℕ):ZMod (v*c))⁻¹).val):ℂ)/((v*c:ℕ):ℂ))

def form (t : Packet) : ℂ :=
  ∑ w ∈ Icc 1 ⌊t.W⌋₊, ∑ u ∈ window t.U, ∑ v ∈ window t.V,
    t.b w u v * ∑ c ∈ window t.C, ∑ d ∈ window t.D,
      if (u*d).Coprime (v*c) then t.g (c/t.C)*t.f (d/t.D)*phase w u v c d else 0

def normSq (t : Packet) : ℝ :=
  ∑ w ∈ Icc 1 ⌊t.W⌋₊, ∑ u ∈ window t.U, ∑ v ∈ window t.V, ‖t.b w u v‖^2

def θ : ℝ := 7/32

def kernel (t : Packet) : ℝ :=
  t.C*t.V*(t.W+t.U*t.V)*(t.C+t.D*t.U) + t.W*t.U*t.V +
  t.C*t.V*(t.C*t.D*√t.U)^(2*θ)*(t.W+t.U*t.V)^(1-θ)*(t.C+t.D*t.U)^(1-2*θ) +
  t.D^2*t.W*t.U

def scale (t : Packet) := t.C*t.D*t.U*t.V*t.W

/-- Fixed derivative constants and arbitrary small loss, in squared form. -/
def LichtmanQuintilinearBound : Prop :=
  ∀ (A : ℕ → ℝ) (ε : ℝ), 0 < ε → ∃ B : ℝ, 0<B ∧
  ∀ t : Packet, Valid A t → ‖form t‖^2 ≤ B * scale t ^ ε * (kernel t * normSq t)

theorem strict_indices {A : ℕ → ℝ} {t : Packet} {u v : ℕ}
    (h : Valid A t) (hu : u ∈ window t.U) (hv : v ∈ window t.V) :
    2 ≤ u ∧ 2 ≤ v := by
  exact ⟨lt_of_le_of_lt (Nat.le_floor (by simpa using h.2.2.1)) (mem_Ioc.mp hu).1,
    lt_of_le_of_lt (Nat.le_floor (by simpa using h.2.2.2.1)) (mem_Ioc.mp hv).1⟩

def Charge (A : ℕ → ℝ) (δ : ℝ) (X : ℕ) (H : ℝ) : Prop :=
  ∃ (k : ℕ) (t : Fin k → Packet) (w : Fin k → ℝ),
    (∀ j, 0 ≤ w j ∧ Valid A (t j) ∧ scale (t j) ≤ (X:ℝ)^100) ∧
    (∑ j, w j * (kernel (t j) * normSq (t j))) ≤ (X:ℝ)^(-δ) ∧
    H = ∑ j, w j * ‖form (t j)‖^2

theorem savings (li : LichtmanQuintilinearBound) (A : ℕ → ℝ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, 0<B ∧ ∀ X : ℕ, 0<X → ∀ H, Charge A δ X H →
      H ≤ B * (X:ℝ)^(-δ/2) := by
  obtain ⟨B,p,est⟩ := li A (δ/200) (by positivity)
  refine ⟨B,p,?_⟩
  rintro X xp H ⟨n,t,w,g,d,rfl⟩
  have xx : 0 < (X:ℝ) := by positivity
  calc
    _ ≤ ∑ j, (B*(X:ℝ)^(δ/2)) * (w j * (kernel (t j) * normSq (t j))) := by
      apply sum_le_sum
      intro j _
      obtain ⟨v,b,h⟩ := g j
      have big : scale (t j)^(δ/200) ≤ (X:ℝ)^(δ/2) := by
        have a : 0 < scale (t j) := by
          obtain ⟨c,d,u,v,z,_⟩ := b
          unfold scale;positivity
        refine (Real.rpow_le_rpow a.le h (by positivity : (0:ℝ) ≤ δ/200)).trans_eq ?_
        rw [←rpow_natCast_mul xx.le]
        norm_num;ring_nf
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((est _ b).trans ?_) v
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big p.le)
      obtain ⟨c,d,u,v,z,_⟩ := b
      unfold kernel normSq
      positivity
    _ ≤ B*(X:ℝ)^(δ/2)*(X:ℝ)^(-δ) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left d (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add xx];congr 2;ring

end
end Erdos287.Scheme15Spectral
