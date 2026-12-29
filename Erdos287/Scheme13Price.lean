import Erdos287.Scheme11ExplicitRows
import Erdos287.Scheme11PrimePower
import Erdos287.Scheme13Double

/-! Direct progression estimates for theta on the actual pair and single rows.
The unit error in an affine endpoint is charged before summing absolute values. -/
namespace Erdos287.Scheme13Price
open Real Finset ArithmeticFunction Erdos287GapTheory.AffineSieve
open Scheme9Isolation Scheme11ExplicitRows Scheme11Grouped Scheme13BasicRows
open scoped Classical
noncomputable section

variable {C X : ℝ} {x y q a r Q P L U x₀ : ℕ}

def thetaAt (p : ℕ) := prime p * Real.log p

def fee (C X : ℝ) (y : ℕ) := 256*(C+1)*sqrt y*X^2

theorem fee_ge (hc : 0 < C) (hx : 1 ≤ X) (hy : 1 ≤ y) :
    1 ≤ fee C X y := by
  have a : 1 ≤ sqrt y := Real.one_le_sqrt.mpr (by exact_mod_cast hy)
  unfold fee
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) a) (one_le_pow₀ hx)

theorem theta_prefix (g : GRHPrimeDiscrepancyBound C x₀)
    (h : x₀ ≤ x) (hx : 1 ≤ x) (hr : r < q) (hc : r.Coprime q) :
    |Scheme11Rows.term q r x thetaAt - (x:ℝ)/q.totient| ≤
      C*sqrt x*log ((q:ℝ)*x)^2 + 17*sqrt x := by
  let S := (Icc 1 x).filter fun k => k%q=r
  let e := Scheme10Far.tail id
  have eq (k : ℕ) : thetaAt k = vonMangoldt k - e k := by
    unfold thetaAt prime e Scheme10Far.tail
    by_cases pr : k.Prime
    · simp [pr,vonMangoldt_apply_prime pr]
    · simp [pr]
  have lo : 0 ≤ ∑ k ∈ S, e k := by
    refine sum_nonneg fun k _ => ?_
    unfold e Scheme10Far.tail
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg
  have up : (∑ k ∈ S, e k) ≤ 17*sqrt x := by
    have b := Scheme11PrimePower.primePower_cost_sqrt (T:=S) (f:=id) (w:=fun _ => 1)
      hx zero_le_one Function.injective_id.injOn
      (fun _ hk => mem_Icc.mp (mem_filter.mp hk).1) (fun _ _ => le_rfl)
    simpa only [one_mul] using b
  have z := g.2 x h q (Nat.zero_lt_of_lt hr) r hr hc
  change |(∑ k ∈ S, vonMangoldt k) - _| ≤ _ at z
  change |(∑ k ∈ S, thetaAt k) - _| ≤ _
  simp_rw [eq, sum_sub_distrib]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp z).1,up],
    by linarith only [(abs_le.mp z).2,lo,up]⟩

theorem uniform (g : GRHPrimeDiscrepancyBound C x₀)
    (h : x₀ ≤ x) (hx : 1 ≤ x) (hr : r < q) (hc : r.Coprime q)
    (hu : x ≤ y) (hq : q ≤ Q) (hl : log ((Q:ℝ)*y) ≤ 8*X) :
    |Scheme11Rows.term q r x thetaAt - (x:ℝ)/q.totient| ≤
      C*sqrt y*(8*X)^2 + 17*sqrt y := by
  have p : (1:ℝ) ≤ (q:ℝ)*x := by simpa using (show (1:ℝ)*1 ≤ (q:ℝ)*x by exact_mod_cast Nat.mul_le_mul (show 1 ≤ q from Nat.zero_lt_of_lt hr) hx)
  have l := (log_le_log (zero_lt_one.trans_le p)
    (show (q:ℝ)*x ≤ (Q:ℝ)*y by exact_mod_cast Nat.mul_le_mul hq hu)).trans hl
  have s := sqrt_le_sqrt (Nat.cast_le.mpr hu)
  exact (theta_prefix g h hx hr hc).trans (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left s g.1.le)
      (pow_le_pow_left₀ (log_nonneg p) l 2) (sq_nonneg _) (mul_nonneg g.1.le (sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left s (by norm_num)))

theorem interval (g : GRHPrimeDiscrepancyBound C x₀)
    (lo : x₀ ≤ a*L) (hx : 0 < a*L) (hu : L ≤ U) (hr : r < q) (hc : r.Coprime q)
    (hq : q ≤ Q) (hl : log ((Q:ℝ)*(a*U+1:ℕ)) ≤ 8*X) (hX : 1 ≤ X)
    (ha : 1 ≤ a) (hd : a ≤ q.totient) :
    |(∑ k ∈ (Ioc (a*L) (a*U+1)).filter (fun k => k ≡ r [MOD q]), thetaAt k) -
        spanLen L U * (a:ℝ) / q.totient| ≤ fee C X (a*U+1) := by
  let y := a*U+1
  have le : a*L ≤ y := (Nat.mul_le_mul_left _ hu).trans (Nat.le_succ _)
  have t := uniform g lo hx hr hc le hq hl
  have u := uniform g (lo.trans le) (hx.trans_le le) hr hc le_rfl hq hl
  have p : (0:ℝ) < q.totient := Nat.cast_pos.mpr (ha.trans hd)
  have e : spanLen L U * (a:ℝ) / q.totient -
      ((y:ℝ)/q.totient - ((a*L:ℕ):ℝ)/q.totient) = ((a:ℝ)-1)/q.totient := by
    unfold y spanLen
    push_cast
    ring
  have lo' : 0 ≤ ((a:ℝ)-1)/q.totient :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast ha)) p.le
  have hi' : ((a:ℝ)-1)/q.totient ≤ 1 :=
    (div_le_one p).mpr ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hd))
  have hs : 1 ≤ sqrt y := Real.one_le_sqrt.mpr (by exact_mod_cast (hx.trans_le le : 1 ≤ y))
  have b : 2*(C*sqrt y*(8*X)^2 + 17*sqrt y)+1 ≤ fee C X y := by
    have r := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hX) (sqrt_nonneg y)
    unfold fee
    linarith only [hs,r,mul_nonneg g.1.le (mul_nonneg (sqrt_nonneg y) (sq_nonneg X))]
  rw [Scheme11Rows.interval_row hr le]
  refine le_trans ?_ b
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp t).2,(abs_le.mp u).1,e,hi'],
    by linarith only [(abs_le.mp t).1,(abs_le.mp u).2,e,lo']⟩

end
end Erdos287.Scheme13Price
