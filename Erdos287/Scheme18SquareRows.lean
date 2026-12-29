import Erdos287.Scheme18SquareOccurrences
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme17Double Scheme17Density
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X J U : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t R S : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ} {b : Tuple}

def target (a c U : ℕ) := c+(a*(U*U).factorial-a)

theorem target_mod {a c d : ℕ} (dp : 0 < d) (du : d ≤ U*U) :
    target a c U + a ≡ c [MOD d] := by
  have h : a ≤ a*(U*U).factorial :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have e := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (Nat.dvd_factorial dp du) a)
  rw [target,add_assoc,Nat.sub_add_cancel h]
  simpa only [add_zero] using e.add_left c

theorem slope_unit (sys : System B P) {q c : ℕ} (co : q.Coprime (c*P))
    (a : Sites (Fin k)) : q.Coprime (B a) := by
  apply Nat.coprime_of_dvd
  intro p hp pd pb
  have z := co.of_dvd_left pd
  exact hp.ne_one (z.eq_one_of_dvd (dvd_mul_of_dvd_right (sys.fixed a p hp pb) c))

theorem target_unit (sys : System B P) {r : ℕ} (rp : 0 < r) (ru : r ≤ U*U)
    (co : r.Coprime (B none * P)) :
    r.Coprime (target (B none) (B (some none)) U) := by
  apply Nat.coprime_of_dvd
  intro p hp pd pa
  have h := (target_mod (a:=B none) (c:=B (some none)) rp ru).of_dvd pd
  have d : B (some none) ≡ B none [MOD p] := by
    simpa only [zero_add] using h.symm.trans ((Nat.modEq_zero_iff_dvd.mpr pa).add_right (B none))
  have test {a c : ℕ} (u : c ≤ a) (eq : a ≡ c [MOD p]) : p ∣ a - c := by
    have h := eq.sub u le_rfl (Nat.ModEq.refl c)
    rw [Nat.sub_self] at h
    exact Nat.modEq_zero_iff_dvd.mp h
  have ne : B (some none) ≠ B none := sys.distinct.ne (by simp)
  have pp : p ∣ P := by
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact sys.diff _ _ lt p hp (test lt.le d.symm)
    · exact sys.diff _ _ lt p hp (test lt.le d)
  exact hp.ne_one ((co.of_dvd_left pd).eq_one_of_dvd (dvd_mul_of_dvd_right pp _))

theorem occurrence_row (sys : System B P)
    (good : GoodRoots B none (some none) P X α V g) (G : Group)
    {z : Occ} (hz : z ∈ occurrences B P X U V α t J b) :
    let C := B (some none)
    Row z.2.2.1.1 z.1.2 (target (B none) C U) (C*z.2.2.1.2) z.1.1 (long C G z) (short G z) := by
  intro C
  have activeZ := (mem_filter.mp hz).2
  obtain ⟨hr,hi⟩ := mem_product.mp (mem_filter.mp hz).1
  have hw := (mem_product.mp (mem_sigma.mp hi).2).1
  have rt := (good _ hw).1
  obtain ⟨r,s⟩ := mem_product.mp hr
  have pos := Nat.mul_pos (mem_Icc.mp r).1 (mem_Icc.mp s).1
  have le := Nat.mul_le_mul (mem_Icc.mp r).2 (mem_Icc.mp s).2
  have hc := activeZ.2.1
  have hm := activeZ.2.2.1
  have hh := activeZ.2.2.2.2.2
  unfold shifted at hh
  rw [mul_comm z.1.1 z.1.2] at pos le hc hm hh
  refine ⟨hm.symm,(slope_unit sys rt.2.1 _).mul_right rt.2.2.2.1.symm,
    target_unit sys pos le hc,?_,?_⟩
  · rw [long_short G hz]
    exact activeZ.2.2.2.2.1.mul_left C
  · rw [long_short G hz]
    apply Nat.ModEq.add_right_cancel' (B none)
    exact hh.trans (target_mod pos le).symm

end
end Erdos287.Scheme18Witness

