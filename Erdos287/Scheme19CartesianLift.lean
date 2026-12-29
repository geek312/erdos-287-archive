import Erdos287.Scheme19CartesianRows
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

open Scheme17Double
variable {q s r t A u a b n m h M : ℕ}

/-- A short unit class may have several lifts. A fixed valid row gives
the target, so modular inversion produces its long class for any lift. -/
theorem lift_row (dp : 0 < q*s*r) (dv : h ∣ q*s*r) (base : Row q s A u r a n)
    (co : M.Coprime h) :
    ∃ N c, M ≡ N [MOD h] ∧ Row q s A u r c N := by
  let D := q*s*r
  let _ : NeZero D := ⟨dp.ne'⟩
  obtain ⟨x,hx⟩ := ZMod.unitsMap_surjective (m:=D) dv (ZMod.unitOfCoprime M co)
  let N := (x:ZMod D).val
  have me : M ≡ N [MOD h] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    change (ZMod.unitOfCoprime M co : ZMod h) = _
    rw [←hx,ZMod.unitsMap_val,←ZMod.natCast_val]
  let c := ((a*n:ℕ) * ((x⁻¹ : (ZMod D)ˣ) : ZMod D)).val
  have eq : c*N ≡ a*n [MOD D] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp [c,N,mul_assoc]
  unfold D at eq
  rw [mul_assoc] at eq
  exact ⟨N,c,me,base.split,base.unit_q,base.unit_s,
    (eq.of_dvd (dvd_mul_right q _)).trans base.aux,
    (eq.of_dvd (dvd_mul_left _ q)).trans base.main⟩

theorem period_exists (dp : 0 < q*s*r) (ep : 0 < q*s*t)
    (left : Row q s A u r a n) (right : Row q s A u t b m)
    (x y : ℕ) (cx : x.Coprime (q*s*(r.gcd t))) (cy : y.Coprime (q*s*(r.gcd t))) :
    ∃ c : ℝ, Realizes (q*s*(r.gcd t)) x y c := by
  obtain ⟨N,c,hn,l⟩ := lift_row dp (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left r t)) left cx
  obtain ⟨M,d,hm,g⟩ := lift_row ep (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right r t)) right cy
  exact ⟨_,q,s,r,t,A,u,c,d,N,M,dp,ep,l,g,rfl,hn,hm,rfl⟩

/-- No extra hypothesis on the short values is needed for a full-period
model. The resulting long classes may be outside the original long box. -/
theorem model_from_rows (dp : 0 < q*s*r) (ep : 0 < q*s*t)
    (left : Row q s A u r a n) (right : Row q s A u t b m) :
    ∃ C : ℕ → ℕ → ℝ, ∀ (k F X : ℕ) (f : Fin k → Scheme15Rough.Factor)
      (i j : ℕ) (w : (ZMod F)ˣ),
      PeriodModel X f i j w (q*s*(r.gcd t)) C := by
  let H := q*s*(r.gcd t)
  let C (x y : ℕ) := if h : x.Coprime H ∧ y.Coprime H then
    (period_exists dp ep left right x y h.1 h.2).choose else 0
  refine ⟨C,?_⟩
  intro k F X f i j w z _ y _ _ _ cz cy _ _
  rw [show C _ _ = _ from dif_pos (And.intro cz cy)]
  exact (period_exists dp ep left right _ _ cz cy).choose_spec

end
end Erdos287.Scheme19Rect
