import Erdos287.Scheme19CartesianAxis
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X j : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}


theorem centered_periodic {n m : ℕ} (np : 0 < n) (mp : 0 < m)
    (w : ℕ × ℕ) (r : ℕ) (eq : n ≡ m [MOD (B none*P)*(w.1*r)]) :
    centeredAt B P X α t n w r = centeredAt B P X α t m w r := by
  have h := eq.of_dvd (dvd_mul_right (B none*P) (w.1*r))
  have k := eq.of_dvd (dvd_mul_left (w.1*r) (B none*P))
  have q := k.of_dvd (dvd_mul_right w.1 r)
  have d := k.of_dvd (dvd_mul_left r w.1)
  have f : n ≡ 1 [MOD B none*P] ↔ m ≡ 1 [MOD B none*P] :=
    ⟨fun e => h.symm.trans e,fun e => h.trans e⟩
  have u : n ≡ w.2 [MOD w.1] ↔ m ≡ w.2 [MOD w.1] :=
    ⟨fun e => q.symm.trans e,fun e => q.trans e⟩
  have z : shifted (B none) (B (some none)) r n ↔ shifted (B none) (B (some none)) r m :=
    let a := (d.mul_left (B (some none))).add_right (B none)
    ⟨fun e => a.symm.trans e,fun e => a.trans e⟩
  simp only [centeredAt,active,Nat.sub_add_cancel np,Nat.sub_add_cancel mp,unitMask,f,u,z,
    Nat.Coprime,k.gcd_eq]

def lineModulus (B : Sites (Fin k) → ℕ) (P : ℕ) (z : LineLabel) :=
  (B none*P)*(z.2.1.1*(z.1.1*z.1.2))

def lineResidue (B : Sites (Fin k) → ℕ) (P X : ℕ) (α t : ℝ)
    (i : Fin 8) (z : LineLabel) (h : ℕ) : ℂ :=
  centeredAt B P X α t ((h+lineModulus B P z)*cofactor i z.2.2) z.2.1 (z.1.1*z.1.2)

def sharp (S : Finset ℕ) (a : ℕ → ℂ) (D h : ℕ) :=
  ∑ m ∈ S, if m ≡ h [MOD D] then a m else 0

theorem line_modulus_pos {z : LineLabel} {i : Fin 8} {b : Tuple} {U : ℕ}
    (good : GoodRoots B none (some none) P X α V g)
    (fix : 2 ≤ B none*P) (hz : z ∈ lineLabels X j b U V i) :
    0 < lineModulus B P z := by
  obtain ⟨rs,wv⟩ := mem_product.mp hz
  have q := (good _ (mem_product.mp wv).1).1.1.ne_zero
  exact Nat.mul_pos (lt_of_lt_of_le (by decide) fix)
    (Nat.mul_pos (Nat.pos_of_ne_zero q) (Nat.mul_pos (mem_Icc.mp (mem_product.mp rs).1).1
      (mem_Icc.mp (mem_product.mp rs).2).1))

theorem line_progressions {z : LineLabel} {i : Fin 8} {b : Tuple}
    (x y : ℕ → ℂ) (hv : z.2.2 ∈ side X j b {i}ᶜ) (dp : 0 < lineModulus B P z) :
    lineValue B P X g α t j b i x y z =
    ∑ h ∈ range (lineModulus B P z), lineResidue B P X α t i z h *
      sharp (lineSites X j b i) (lineWeight X g i x y z) (lineModulus B P z) h := by
  let D := lineModulus B P z
  unfold lineValue sharp
  simp only [mul_sum]
  rw [sum_comm (s:=range _)]
  refine sum_congr rfl fun m hm => ?_
  have pos := line_positive hm hv
  have cp : 0 < cofactor i z.2.2 := Nat.pos_of_ne_zero (by intro h; simp [h] at pos)
  have eq : m ≡ m%D+D [MOD D] := by simp [Nat.ModEq]
  rw [sum_eq_single_of_mem (m%D) (mem_range.mpr (Nat.mod_lt _ dp))]
  · rw [if_pos (show m ≡ m%D [MOD D] by simp [Nat.ModEq]),lineResidue,
      centered_periodic pos (Nat.mul_pos (Nat.add_pos_right _ dp) cp) _ _
        (eq.mul_right (cofactor i z.2.2))]
  · intro h hh he
    have ne : ¬ m ≡ h [MOD D] := by
      intro e
      exact he ((Nat.mod_eq_of_lt (mem_range.mp hh)).symm.trans (Eq.symm e))
    rw [if_neg ne,mul_zero]

end
end Erdos287.Scheme19Rect
