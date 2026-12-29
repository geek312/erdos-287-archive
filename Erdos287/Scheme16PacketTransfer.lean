import Erdos287.Scheme15SpectralReduction
import Erdos287.Scheme16SmallModuliZ0

namespace Erdos287.Scheme16Dispersion
open Finset Real Filter Scheme15Spectral Scheme15Poly
noncomputable section
set_option maxHeartbeats 1800000

/-- A coefficient is the pushforward of a bounded array on the actual
integer configurations. The sum includes repeated spectral indices. -/
def Generated {ι : Type} (P : Packet) (S : Finset ι) (key : ι → ℕ × ℕ × ℕ)
    (L : ℝ) : Prop :=
  ∃ c : ι → ℂ, (∀ x ∈ S, ‖c x‖ ≤ L) ∧
    ∀ w ∈ Icc 1 ⌊P.W⌋₊, ∀ u ∈ window P.U, ∀ v ∈ window P.V,
      P.b w u v = ∑ x ∈ S with key x = (w,u,v), c x

theorem Generated.bound {ι : Type} {P : Packet} {S : Finset ι} {key : ι → ℕ × ℕ × ℕ}
    {L : ℝ} (h : Generated P S key L) :
    ∀ w ∈ Icc 1 ⌊P.W⌋₊, ∀ u ∈ window P.U, ∀ v ∈ window P.V,
      ‖P.b w u v‖ ≤ L * ((S.filter (fun x => key x = (w,u,v))).card : ℝ) := by
  obtain ⟨c,b,m⟩ := h
  intro w hw u hu v hv
  rw [m w hw u hu v hv]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (fun x hx => b x (mem_filter.mp hx).1)) ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

abbrev Model := Packet → ℝ → ℝ → Prop

/-- The normalized transform cost is independent of both the kernel
and the discrete coefficient norm. -/
def Family (model : Model) (A : ℕ → ℝ) (X : ℕ) (t H : ℝ) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Packet) (w pref mass : Fin k → ℝ),
    (∀ j, 0 ≤ w j ∧ 0 ≤ pref j ∧ Valid A (P j) ∧ scale (P j) ≤ (X:ℝ)^100 ∧
        model (P j) (pref j) (mass j)) ∧
    (∑ j, w j * mass j) ≤ (X:ℝ)^(t/4) ∧
    H = ∑ j, (w j * pref j) * ‖form (P j)‖^2

def Pays (model : Model) (A : ℕ → ℝ) (X : ℕ) (t e : ℝ) : Prop :=
  ∀ P pref mass, Valid A P → model P pref mass →
    pref * (kernel P * normSq P) ≤ mass * (X:ℝ)^(e+t/4)

theorem family_charge {model : Model} {A : ℕ → ℝ} {X : ℕ} {e t H : ℝ}
    (xp : 0 < X) (pays : Pays model A X t e) (h : Family model A X t H) :
    Charge A (-e-t/2) X H := by
  obtain ⟨k,P,w,b,m,r,u,hh⟩ := h
  refine ⟨k,P,fun j => w j * b j,fun j => ⟨mul_nonneg (r j).1 (r j).2.1,
    (r j).2.2.1,(r j).2.2.2.1⟩,?_,hh⟩
  have x : (0:ℝ)<X := by exact_mod_cast xp
  calc
    _ ≤ (∑ j, w j * m j) * (X:ℝ)^(e+t/4) := by
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (pays _ _ _ (r j).2.2.1 (r j).2.2.2.2) (r j).1
    _ ≤ (X:ℝ)^(t/4) * (X:ℝ)^(e+t/4) :=
      mul_le_mul_of_nonneg_right u (by positivity)
    _ = _ := by rw [← Real.rpow_add x];congr 1;ring

def Extraction (models : ℝ → Model) (F : ℕ) [NeZero F] (A : ℕ → ℝ) (β α t δ : ℝ)
    (a d X : ℕ) (z : ℝ) : Prop :=
  ∃ e R S : ℝ, Envelope β α t e ∧ Residual F δ d X R ∧ Family (models e) A X t S ∧
    (|z| * (log X)^a / X)^8 ≤ 1 + (log X)^(8*a+d) * (R + S + (X:ℝ)^(e+t/2))

theorem large_of_extract {models : ℝ → Model} {F : ℕ} [NeZero F] {A : ℕ → ℝ}
    {β α t δ z : ℝ} {a d X : ℕ}
    (xp : 0 < X) (pays : ∀ e, Pays (models e) A X t e)
    (ext : Extraction models F A β α t δ a d X z) : Large F A β α t δ a d X z := by
  obtain ⟨e,R,S,en,r,f,b⟩ := ext
  exact ⟨e,R,S,en,r,family_charge xp (pays e) f,b⟩

end
end Erdos287.Scheme16Dispersion
