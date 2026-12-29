import Erdos287.Scheme15Boxes

/-! The shifted condition picks out a single reduced progression. -/
namespace Erdos287.Scheme16Small
open Finset Real Filter OAI.LargePrimeGaps
open ArithmeticFunction hiding log
open Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift Scheme13RootReindex
open Scheme13Mertens Scheme15Poly Scheme15Spectral
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

open Erdos287GapTheory.AffineSieve LocalModel

variable {ι : Type*} {A : ι → ℕ} {i j : ι} {P r X : ℕ} {w : ℕ × ℕ}

theorem shifted_reduced (s : System A P) (ne : i ≠ j)
    (hr : 0<r) (cop : r.Coprime P) :
    ∃ z : ℕ, z.Coprime r ∧ ∀ n, shifted (A i) (A j) r n ↔ n ≡ z [MOD r] := by
  have cj := Scheme13RationalShift.unit s j cop
  obtain ⟨v,hv,vr⟩ := Nat.chineseRemainder (cj.mul_right cop).symm 0 (r-1)
  obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hv
  have dv : r ∣ form A j (P*u) := by
    apply Nat.modEq_zero_iff_dvd.mp
    rw [Erdos287GapTheory.AffineSieve.form,← mul_assoc]
    exact (vr.add_right 1).trans (by rw [Nat.sub_add_cancel hr]; exact Nat.modulus_modEq_zero)
  have sz : shifted (A i) (A j) r (form A i (P*u)) :=
    (shift_iff (Scheme13RationalShift.unit s i cop)).mpr dv
  refine ⟨_,(separated s (dvd_mul_right P u) ne).of_dvd_right dv,?_⟩
  intro n
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime cj
      (Nat.ModEq.add_right_cancel' (A i) (Nat.ModEq.trans h (Nat.ModEq.symm sz)))
  exact fun h => ((h.mul_left _).add_right _).trans sz

theorem pair_reduced {a b u v : ℕ} (co : a.Coprime b) (cu : u.Coprime a) (cv : v.Coprime b) :
    ∃ z : ℕ, z.Coprime (a*b) ∧ ∀ n, (n ≡ u [MOD a] ∧ n ≡ v [MOD b]) ↔ n ≡ z [MOD a*b] := by
  obtain ⟨z,ha,hb⟩ := Nat.chineseRemainder co u v
  have za : z.Coprime a := ha.gcd_eq.trans cu
  have zb : z.Coprime b := hb.gcd_eq.trans cv
  refine ⟨z,za.mul_right zb,fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
  exact and_congr ⟨fun h => h.trans ha.symm,fun h => h.trans ha⟩
    ⟨fun h => h.trans hb.symm,fun h => h.trans hb⟩

theorem expanded_bound (s : System A P) (ne : i ≠ j) (root : Root A i j P w)
    (hr : 0<r) :
    |expanded A i j P X w r| ≤ (endpointError X (A i * P * (w.1*r)) : ℝ) := by
  unfold expanded
  split
  next h =>
    have h0 := root.2.1.symm.mul_right h.1.symm
    have rb := h.1.of_dvd_right (dvd_mul_left _ _)
    obtain ⟨z,zr,e⟩ := shifted_reduced s ne hr rb
    obtain ⟨b,bc,d⟩ := pair_reduced h.2.symm root.2.2.2.1 zr
    obtain ⟨a,ac,u⟩ := pair_reduced h0 (Nat.coprime_one_left _) bc
    let m := A i * P * (w.1*r)
    have mp : 0 < m := Nat.mul_pos (Nat.mul_pos (s.slope i) s.pos)
      (Nat.mul_pos (Nat.pos_of_ne_zero root.1.ne_zero) hr)
    have cm : (a%m).Coprime m := (Nat.mod_modEq a m).gcd_eq.trans ac
    refine le_of_eq_of_le ?_ (endpointClassError_le X (Nat.mod_lt a mp) cm)
    congr 2
    · unfold residuePrefix residueSlice
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      have rel : (n ≡ 1 [MOD A i * P] ∧ n ≡ w.2 [MOD w.1] ∧ shifted (A i) (A j) r n) ↔
          n%m=a%m := by rw [e n,d n,u n];rfl
      rw [hb_eq (mem_Ioc.mp hn).2]
      exact if_congr rel rfl rfl
    · rw [Nat.totient_mul h0,Nat.cast_mul]
  rw [abs_zero]
  exact NNReal.coe_nonneg _

end
end Erdos287.Scheme16Small
