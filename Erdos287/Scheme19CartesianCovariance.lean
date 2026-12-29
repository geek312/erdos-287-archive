import Erdos287.Scheme19CartesianSquare
namespace Erdos287.Scheme19Rect
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme18Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000

open Scheme17Double Scheme17Density

variable {ι : Type*} {F k : ℕ}

/-- Full-period contribution of the four actual and principal products. -/
def period (D E a b : ℕ) :=
  let L := D.lcm E
  joint L a D b E - mixed 0 L D b E - mixed 0 L E a D + comparison 0 L D E

/-- A contributing pair can be represented by simultaneous congruence rows.
Only their classes modulo the common divisor matter. -/
def Realizes (H n m : ℕ) (c : ℝ) : Prop :=
  ∃ (q s r t A u a b N M : ℕ), 0 < q*s*r ∧ 0 < q*s*t ∧
    Row q s A u r a N ∧ Row q s A u t b M ∧ H = q*s*(r.gcd t) ∧
    n ≡ N [MOD H] ∧ m ≡ M [MOD H] ∧ c = period (q*s*r) (q*s*t) a b

theorem period_kernel {h n m : ℕ} {c : ℝ} (e : h ≠ 0)
    (x y : ZMod h) (hx : x = n) (hy : y = m) (hr : Realizes h n m c) :
    (c:ℂ) * (h.totient:ℂ) = (if x = y then (h.totient:ℂ) else 0) - 1 := by
  obtain ⟨q,s,r,t,A,u,a,b,N,M,hd,he,l,rw',rfl,hn,hm,rfl⟩ := hr
  have r1 := centered_zero hd he l rw'
  dsimp only at r1
  have p : ((q*s*r.gcd t).totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero e)).ne'
  rw [period,r1,hx,hy,(ZMod.natCast_eq_natCast_iff ..).mpr hn,
      (ZMod.natCast_eq_natCast_iff ..).mpr hm]
  simp only [ZMod.natCast_eq_natCast_iff]
  split <;> push_cast <;> field_simp
  try ring

def PeriodModel (X : ℕ) (f : Fin k → Scheme15Rough.Factor) (r s : ℕ)
    (a : (ZMod F)ˣ) (h : ℕ) (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ z ∈ Scheme15Rough.terms f, ∀ y ∈ Scheme15Rough.terms f,
    (a : ZMod F) = (Scheme15Rough.value z : ZMod F) →
    (a : ZMod F) = (Scheme15Rough.value y : ZMod F) →
    (Scheme15Rough.value z).Coprime h → (Scheme15Rough.value y).Coprime h →
    Scheme15Rough.weight X r f z ≠ 0 → Scheme15Rough.weight X s f y ≠ 0 →
    Realizes h (Scheme15Rough.value z) (Scheme15Rough.value y)
      (C (Scheme15Rough.value z) (Scheme15Rough.value y))

def periodCov (X : ℕ) (f : Fin k → Scheme15Rough.Factor) (r s : ℕ) (a : (ZMod F)ˣ)
    (h : ℕ) (C : ℕ → ℕ → ℝ) : ℂ :=
  if e : h ≠ 0 then
    letI : NeZero h := ⟨e⟩
    (∑ u : (ZMod h)ˣ, ∑ v : (ZMod h)ˣ,
      ∑ z ∈ Scheme15Rough.terms f, ∑ y ∈ Scheme15Rough.terms f,
      (if (a : ZMod F) = (Scheme15Rough.value z : ZMod F) ∧
          (u : ZMod h) = (Scheme15Rough.value z : ZMod h)
        then Scheme15Rough.weight X r f z else 0) *
      (if (a : ZMod F) = (Scheme15Rough.value y : ZMod F) ∧
          (v : ZMod h) = (Scheme15Rough.value y : ZMod h)
        then Scheme15Rough.weight X s f y else 0) *
      ((C (Scheme15Rough.value z) (Scheme15Rough.value y):ℂ) * (h.totient:ℂ))) / (h.totient:ℂ)
  else 0


theorem periodCov_eq (X : ℕ) (f : Fin k → Scheme15Rough.Factor) (r s : ℕ)
    (a : (ZMod F)ˣ) (h : ℕ) (C : ℕ → ℕ → ℝ) (cert : PeriodModel X f r s a h C) :
    periodCov X f r s a h C = shortCov X f r s a h := by
  unfold periodCov shortCov
  by_cases e : h ≠ 0
  · simp only [dif_pos e]
    let _ : NeZero h := ⟨e⟩
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
      sum_congr rfl fun z hz => sum_congr rfl fun y hy => ?_
    split_ifs with hu hv hEq <;> try simp only [mul_zero,zero_mul]
    all_goals
      by_cases hz' : Scheme15Rough.weight X r f z = 0
      · simp [hz']
      by_cases hy' : Scheme15Rough.weight X s f y = 0
      · simp [hy']
      have cu : (Scheme15Rough.value z).Coprime h :=
        (ZMod.isUnit_iff_coprime ..).mp (hu.2 ▸ u.isUnit)
      have cv : (Scheme15Rough.value y).Coprime h :=
        (ZMod.isUnit_iff_coprime ..).mp (hv.2 ▸ v.isUnit)
      rw [period_kernel e _ _ hu.2 hv.2 (cert z hz y hy hu.1 hv.1 cu cv hz' hy')]
      simp only [hEq,↓reduceIte]
  · simp only [dif_neg e]

theorem period_labels [NeZero F] (rv : Scheme15Rough.RoughShortTwistVariance) {δ : ℝ}
    (dp : 0 < δ) (du : δ < 1) (A C : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (f : Fin k → Scheme15Rough.Factor) (V : ℝ) (H r s : ℕ)
        (a : (ZMod F)ˣ) (I : Finset ι) (h : ι → ℕ) (c : ι → ℂ) (D : ℝ) (Y : ι → ℕ → ℕ → ℝ),
        (∀ i ∈ I, PeriodModel X f r s a (h i) (Y i)) →
        Scheme15Rough.Admissible δ X f V H r s → 0 ≤ D →
        (∀ i ∈ I, h i ∈ Icc 1 H ∧ (h i).Coprime F) →
        (∀ d ∈ Icc 1 H, d.Coprime F →
            ∑ i ∈ I with h i = d, ‖c i‖ ≤ D*(d.divisors.card:ℝ)^C) →
        ‖∑ i ∈ I, c i * periodCov X f r s a (h i) (Y i)‖ ≤ D * (b*V^2/(1+log X)^A) := by
  obtain ⟨b,bp,ev⟩ := variance_labels (F:=F) (ι:=ι) (k:=k) rv dp du A C
  refine ⟨b,bp,?_⟩
  filter_upwards [ev] with X est
  intro f V H r s a I h c D Y cert adm pos inc wt
  rw [sum_congr rfl (fun i hi => congrArg (c i * ·) (periodCov_eq X f r s a (h i) (Y i)
    (cert i hi)))]
  exact est f V H r s a I h c D adm pos inc wt

end
end Erdos287.Scheme19Rect