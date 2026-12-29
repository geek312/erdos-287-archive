import Erdos287.Scheme19CartesianRow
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

open Scheme16Root
def harmonicPower (k : ℕ) := (2:ℕ)^(k+6)

theorem modulus_high (p : Strip β α t) (xp : 1 ≤ X)
    (good : GoodRoots B none (some none) P X α V g)
    {w : ℕ × ℕ} {r : ℕ} (hw : w ∈ V) (hr : r ∈ Icc 1 ⌊level β X⌋₊) :
    0 < w.1*r ∧ w.1*r ≤ X*X := by
  have l {b : ℝ} (h : b ≤ 1) : level b X ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast xp) h).trans_eq (Real.rpow_one _)
  exact ⟨Nat.mul_pos (Nat.pos_of_ne_zero (good _ hw).1.1.ne_zero) (mem_Icc.mp hr).1,
    Nat.mul_le_mul (Nat.cast_le.mp ((good _ hw).2.1.trans (l (by linarith [p.aq]))))
      ((mem_Icc.mp hr).2.trans (Nat.floor_le_of_le (l (by linarith [p.bh]))))⟩

theorem harmonic_roots (sys : System B P) (p : Strip β α t) (xp : 1 ≤ X)
    (good : GoodRoots B none (some none) P X α V g)
    (main : MainWeight (level β X) f) :
    ∑ w ∈ V, ∑ r ∈ Icc 1 ⌊level β X⌋₊, |g w * f r| / ((w.1*r).totient:ℝ)
      ≤ (1+log ((X:ℝ)*X))^(harmonicPower k) := by
  let U := V ×ˢ Icc 1 ⌊level β X⌋₊
  let L (x : Scheme16Root.Index) := |g x.1*f x.2| / ((x.1.1*x.2).totient:ℝ)
  have mem (x : Scheme16Root.Index) (h : x ∈ U) : x.1.1*x.2 ∈ Icc 1 (X*X) :=
    mem_Icc.mpr (modulus_high p xp good (mem_product.mp h).1 (mem_product.mp h).2)
  have z := harmonic (k+6) (X*X) (Nat.mul_pos xp xp)
  rw [Nat.cast_mul] at z
  refine le_trans (b:=∑ x ∈ U, L x) ?_ (le_trans ?_ z)
  · unfold U;rw [sum_product]
  rw [←sum_fiberwise_of_maps_to mem]
  refine sum_le_sum fun m hm => ?_
  let S := U.filter fun x => x.1.1*x.2=m
  have mp := (mem_Icc.mp hm).1
  have countS := Scheme16Root.count (i:=none) (j:=some none) sys (F:=1) (by decide) mp S
    (fun x h => (good _ (mem_product.mp (mem_filter.mp h).1).1).1)
    (fun x h => by rw [total,one_mul];exact (mem_filter.mp h).2)
  have bound (x : Scheme16Root.Index) (h : x ∈ S) : L x ≤ (m.divisors.card:ℝ)^2 / m.totient := by
    obtain ⟨a,e⟩ := mem_filter.mp h
    obtain ⟨u,v⟩ := mem_product.mp a
    unfold L
    rw [e,abs_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have y := weight_one main x.2 (mem_Icc.mp v).1 ((Nat.cast_le.mpr (mem_Icc.mp v).2).trans
      (Nat.floor_le (by unfold level;positivity)))
    apply ((mul_le_of_le_one_right (abs_nonneg _) y).trans (good _ u).2.2).trans
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt mp) (e ▸ dvd_mul_right x.1.1 x.2)))) _
  refine (sum_le_sum bound).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have cs : (S.card:ℝ) ≤ (m.divisors.card:ℝ)^(k+3) := by
    have eq : Fintype.card (Sites (Fin k))+1=k+3 := by simp [Sites]
    rw [eq] at countS;exact_mod_cast countS
  apply (mul_le_mul_of_nonneg_right cs (show (0:ℝ) ≤ (m.divisors.card:ℝ)^2 / m.totient by positivity)).trans
  have h : (m.divisors.card:ℝ)/m.totient ≤ (m.divisors.card:ℝ)^2/m := Scheme17Density.tau_totient mp
  calc
    _ = (m.divisors.card:ℝ)^(k+4)*((m.divisors.card:ℝ)/m.totient) := by
      rw [pow_succ _ (k+3)];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m.divisors.card:ℝ)^(k+4))).trans_eq
      (by rw [show k+6 = (k+4)+2 from rfl,pow_add _ (k+4) 2];ring)

theorem harmonic_absorb (k a : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ X ∧ 1 ≤ log X ∧
      (1+log ((X:ℝ)*X))^(harmonicPower k) * (2 * ((X:ℝ)/(log X)^(a+harmonicPower k+1))) ≤ X/(log X)^a := by
  let H := harmonicPower k
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1, l.eventually_ge_atTop 1, l.eventually_ge_atTop (2*3^H)] with X xp ly hp
  change 1 ≤ log X at ly
  change 2*3^H ≤ log X at hp
  refine ⟨xp,ly,?_⟩
  rw [log_mul (by positivity) (by positivity)]
  have lp : 0 < log X := by linarith
  change (1+(log X+log X))^H * _ ≤ _
  apply le_trans (b:=(3*log X)^H * (2 * ((X:ℝ)/(log X)^(a+H+1))))
  · gcongr;linarith
  rw [mul_pow,pow_succ,pow_add]
  field_simp
  nlinarith

end
end Erdos287.Scheme19Rect
