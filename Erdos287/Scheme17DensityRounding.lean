import Erdos287.Scheme17DensityBox
import Erdos287.Scheme17DoubleCore

/-! Unit residue rows and aggregate comparison budget in the second square. -/
namespace Erdos287.Scheme17Density
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000


open Scheme17Double

theorem actual_row {q s r t A u a b n m : ℕ} (hd : 0 < q*s*r) (he : 0 < q*s*t)
    (h : Row q s A u r a n) (j : Row q s A u t b m) :
    joint ((q*s*r).lcm (q*s*t)) a (q*s*r) b (q*s*t) =
      if n ≡ m [MOD q*s*(r.gcd t)] then 1 else 0 := by
  have ht := (h.restrict (Nat.gcd_dvd_left r t)).product (j.restrict (Nat.gcd_dvd_right r t))
  rw [← Nat.gcd_mul_left] at ht
  simpa only [Nat.gcd_mul_left] using actual_period hd he h.units.1.symm j.units.2.symm ht


theorem full_mixed {d b e : ℕ} (hd : 0 < d) (he : 0 < e) (hb : b.Coprime e) :
    mixed 0 (d.lcm e) d b e = 1 / ((d.gcd e).totient:ℝ) := by
  have hp : (d.lcm e:ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd he).ne'
  have h := mixed_density hd he hb (d.lcm e:ℝ)
  rw [div_self hp,one_mul,baseline,← mul_div_assoc, mul_div_mul_left _ _ hp] at h
  simpa only [mixed,lifts,sum_Ico_eq_sub _ (Nat.zero_le _),range_zero,sum_empty,sub_zero]
    using h

theorem full_comparison {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    comparison 0 (d.lcm e) d e = 1 / ((d.gcd e).totient:ℝ) := by
  have hp : (d.lcm e:ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd he).ne'
  have h := comparison_density hd he (d.lcm e:ℝ)
  rw [div_self hp,one_mul,baseline,← mul_div_assoc, mul_div_mul_left _ _ hp] at h
  simp only [comparison,sum_Ico_eq_sub _ (Nat.zero_le _),range_zero,sum_empty,sub_zero]
  rw [sum_boole]
  exact h

theorem centered_zero {q s r t A u a b n m : ℕ} (hd : 0 < q*s*r) (he : 0 < q*s*t)
    (h : Row q s A u r a n) (j : Row q s A u t b m) :
    let D := q*s*r
    let E := q*s*t
    let L := D.lcm E
    let H := q*s*(r.gcd t)
    joint L a D b E - mixed 0 L D b E - mixed 0 L E a D + comparison 0 L D E =
      (if n ≡ m [MOD H] then 1 else 0) - 1 / (H.totient:ℝ) := by
  dsimp only
  have h' := full_mixed he hd h.units.1.symm
  rw [Nat.lcm_comm,Nat.gcd_comm] at h'
  rw [actual_row hd he h j,full_mixed hd he j.units.1.symm,h',full_comparison hd he,
    Nat.gcd_mul_left]
  ring

structure Cell where
  lo : ℕ
  hi : ℕ
  a : ℕ
  b : ℕ
  A : ℕ
  u : ℕ
  weight : ℝ

def Cell.good (z : Cell) : Index → Prop :=
  fun ⟨q,s,r,t,n,m⟩ => z.lo ≤ z.hi ∧ Row q s z.A z.u r z.a n ∧ Row q s z.A z.u t z.b m

def Cell.round (z : Cell) : Index → ℝ :=
  fun ⟨q,s,r,t,_,_⟩ => |z.weight| * error z.lo z.hi z.a (q*s*r) z.b (q*s*t)

theorem cell_bound {Q S R V : ℕ} {x : Index} (hx : x ∈ box Q S R V)
    {z : Cell} (hz : z.good x) :
    z.round x ≤ |z.weight| * kernel R x := by
  rcases x with ⟨q,s,r,t,n,m⟩
  simp only [box,mem_product] at hx
  obtain ⟨hq,hs,hr,ht,_⟩ := hx
  obtain ⟨xy,h,j⟩ := hz
  exact mul_le_mul_of_nonneg_left (interval_product (mem_Icc.mp hq).1
    (mem_Icc.mp hs).1 hr ht h.units.1.symm j.units.1.symm xy) (abs_nonneg _)

/-- Each index may carry arbitrary root choices or a decomposition of a
bounded-variation weight into intervals. Only the sum of absolute
weights at each index is charged to the divisor envelope. -/
theorem mixed_rounding {ι : Type*} {Q S R V k : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hq : 0 < Q) (hs : 0 < S) (hr : 0 < R) (hv : 0 < V)
    (T : Index → Finset ι) (z : Index → ι → Cell)
    (ok : ∀ x ∈ box Q S R V, ∀ i ∈ T x, (z x i).good x)
    (budget : ∀ x ∈ box Q S R V, ∑ i ∈ T x, |(z x i).weight| ≤ B * divisorWeight k x) :
    ∑ x ∈ box Q S R V, ∑ i ∈ T x, (z x i).round x ≤
      B * (6 * R * (V:ℝ)^2 * (poly (k+4) Q * poly (k+4) S * poly (k+4) R ^ 2 * poly k V ^ 2)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (box_bound k hq hs hr hv) hb)
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hn : 0 ≤ kernel R x := by
    rcases x with ⟨q,s,r,t,n,m⟩
    dsimp [kernel];positivity
  refine (sum_le_sum (fun i hi => cell_bound hx (ok x hx i hi))).trans ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (budget x hx) hn

end
end Erdos287.Scheme17Density

