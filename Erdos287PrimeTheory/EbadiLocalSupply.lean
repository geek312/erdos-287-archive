import Erdos287PrimeTheory.ShiftedWindow
import Erdos287PrimeTheory.Sieve.TenthCount

/-! Short positive shifts. The available dyadic intervals force h < N. -/
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

def length (N : ℕ) (α : ℝ) := ⌊(N:ℝ)^α⌋₊

def Pairs (N H : ℕ) (A : ℝ) : Prop :=
  ∃ E : Finset ℕ, E ⊆ Icc 1 H ∧ (E.card:ℝ) ≤ H/(log N)^A ∧
    ∀ h ∈ Icc 1 H, Odd h → h ∉ E →
      ErdosSeriesLimit.twinPrimeConstant / 32 * N / (log N)^2 ≤ (pairCount N h:ℝ)

def ShortShiftPrimePairSupply (φ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → φ + ε < 1 → ∀ A : ℝ, 0 < A →
    ∀ᶠ N : ℕ in atTop, Pairs N (length N (φ + ε)) A

theorem odd_offset (E : Finset ℕ) (s : ℕ) :
    ∃ h : ℕ, 2*s < h ∧ h ≤ 2*(s+E.card)+1 ∧ Odd h ∧ h ∉ E := by
  let f := fun i : ℕ => 2*(s+i)+1
  have inj : Function.Injective f := by intro i j e; unfold f at e; omega
  by_contra no
  have sub : (range (E.card+1)).image f ⊆ E := by
    intro h hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    have z := mem_range.mp hi
    exact of_not_not fun b => no ⟨f i,by unfold f;omega,by unfold f;omega,⟨s+i,rfl⟩,b⟩
  have t := card_le_card sub
  rw [card_image_of_injective _ inj,card_range] at t
  omega

theorem positive_window {N H : ℕ} (lp : 8 ≤ log N) (hp : 2 ≤ H) (a : Pairs N H 1) :
    ∃ h : ℕ, 0<h ∧ h ≤ H ∧ (N:ℝ) ≤ 64*(pairCount N h:ℝ)*(log N)^2 := by
  obtain ⟨E,_,b,g⟩ := a
  have l : 0 < log N := by linarith
  rw [rpow_one,le_div_iff₀ l] at b
  have sz : 8*E.card ≤ H := by
    exact_mod_cast (show 8*(E.card:ℝ) ≤ H by
      linarith [mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg (α:=ℝ) E.card)])
  obtain ⟨h,u,v,o,e⟩ := odd_offset E 0
  have t := (div_le_iff₀ (pow_pos l 2)).mp (g h (mem_Icc.mpr (by omega)) o e)
  refine ⟨h,by omega,by omega,?_⟩
  linarith only [t,Nat.cast_nonneg (α:=ℝ) N,mul_le_mul_of_nonneg_right
    RoughSieve.twin_constant_lower (Nat.cast_nonneg (α:=ℝ) N)]

theorem beyond (N h : ℕ) (hN : N ≤ h) : pairCount N h = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨z,v⟩ := mem_filter.mp hu
  obtain ⟨p,q⟩ := mem_product.mp z
  have hi := (mem_Icc.mp (mem_filter.mp p).1).2
  have lo := (mem_Ioc.mp (mem_filter.mp q).1).1
  omega

/-- Taking the exponent equal to two already contradicts unrestricted supply. -/
theorem large_window_impossible {N : ℕ} (np : 4 ≤ N) (lp : 8 ≤ log N) :
    ¬ Pairs N (length N 2) 1 := by
  have x : length N 2 = N^2 := by
    unfold length
    rw [Real.rpow_two,← Nat.cast_pow,Nat.floor_natCast]
  rw [x]
  rintro ⟨E,_,b,g⟩
  have l : 0 < log N := by linarith
  rw [rpow_one,le_div_iff₀ l] at b
  have sz : 8*E.card ≤ N^2 := by
    exact_mod_cast (show 8*(E.card:ℝ) ≤ ↑(N^2:ℕ) by
      linarith [mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg (α:=ℝ) E.card)])
  obtain ⟨h,u,v,o,e⟩ := odd_offset E N
  have big : 4*N ≤ N^2 := by nlinarith
  have t := g h (mem_Icc.mpr (by omega)) o e
  rw [beyond _ _ (by omega),Nat.cast_zero] at t
  have w := RoughSieve.twin_constant_pos
  exact (not_lt_of_ge t) (by positivity)

theorem unrestricted_impossible (φ : ℝ) (u : φ < 1) :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A →
       ∀ᶠ N : ℕ in atTop, Pairs N (length N (φ+ε)) A) := by
  intro h
  have g := h (2-φ) (by linarith) 1 one_pos
  rw [show φ+(2-φ)=2 by ring] at g
  obtain ⟨N,a,b,c⟩ := (g.and ((eventually_ge_atTop 4).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 8))).exists
  exact large_window_impossible b c a

end
end Erdos287PrimeTheory.EbadiLocal

