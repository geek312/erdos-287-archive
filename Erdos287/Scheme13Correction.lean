import Erdos287.Scheme13Mertens

namespace Erdos287.Scheme13Correction
open Finset Filter Real Topology Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel Erdos287WeightNormalization Scheme12Conditioning Scheme13Window Scheme13Limits
open Scheme11Pair (Marks)
open Scheme13Mertens
open scoped Classical
noncomputable section

theorem product_drift {ι : Type*} {f g : ι → ℝ} (s : Finset ι)
    (h : ∀ i, |f i-1| ≤ g i) :
    |(∏ i ∈ s, f i)-1| ≤ (∏ i ∈ s, (1+g i))-1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have hi' := abs_le.mp (h i)
    have hf : |f i| ≤ 1+g i := abs_le.mpr ⟨by linarith,by linarith⟩
    have e : f i * (∏ j ∈ s, f j)-1 = f i * ((∏ j ∈ s, f j)-1)+(f i-1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (mul_le_mul hf ih (abs_nonneg _) ((abs_nonneg _).trans hf))
      (h i)).trans_eq (by ring)

def correction (k p : ℕ) : ℝ :=
  1 + ((k:ℝ)*(p/(p-1:ℝ))-1)/((p:ℝ)-1)^2

def ratio (k T P : ℕ) : ℝ := ∏ p : PrimeIndex T P, correction k p.val

def factor (k T P : ℕ) : ℝ :=
  ∏ p : PrimeIndex T P, (1-((p.val:ℝ)-1-k)/((p.val:ℝ)-1)/((p.val:ℝ)-1))

theorem ratio_bound {k W d T : ℕ} (hw : 0 < W) (hd : 0 < d) (hc : 2*(k:ℝ)+1 ≤ d) :
    |ratio k T (preMod W (d+1))-1| ≤ 2*(2*(k:ℝ)+1)/d := by
  refine le_trans (product_drift univ ?_) (Scheme11Euler.sieve_euler_tail (T:=T)
    hw.ne' hd (by positivity) hc)
  intro p
  have ht : (2:ℝ) ≤ p.val := by exact_mod_cast (mem_filter.mp p.property).2.1.two_le
  have hn : (0:ℝ) < p.val-1 := by linarith
  have huv := (div_le_iff₀ hn).mpr (show (p.val:ℝ) ≤ 2*(p.val-1:ℝ) by linarith)
  rw [correction,add_sub_cancel_left,abs_div,abs_of_nonneg (sq_nonneg ((p.val:ℝ)-1))]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (sq_nonneg _)
  · have h : 0 ≤ (k:ℝ)*(p.val/(p.val-1:ℝ)) := by positivity
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  · linarith [mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg (α:=ℝ) k)]

theorem factor_identity (k T P : ℕ) :
    factor k T P = ratio k T P * ∏ p : PrimeIndex T P, (1-1/(p.val:ℝ)) := by
  rw [factor,ratio,← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  have ht : (2:ℝ) ≤ p.val := by exact_mod_cast (mem_filter.mp p.property).2.1.two_le
  have hp : (0:ℝ) < p.val := by linarith
  have hn : (0:ℝ) < p.val-1 := by linarith
  unfold correction
  field_simp
  ring

theorem factor_zero (T P : ℕ) :
    factor 0 T P = ∏ p : PrimeIndex T P, (1-1/(p.val-1:ℝ)) := by
  refine prod_congr rfl fun p _ => ?_
  have ht : (2:ℝ) ≤ p.val := by exact_mod_cast (mem_filter.mp p.property).2.1.two_le
  simp only [Nat.cast_zero,sub_zero,div_self (by linarith : (p.val:ℝ)-1 ≠ 0)]

theorem volume {ι : Type*} [Fintype ι] {T P : ℕ} {r : Roots ι T P}
    (M : Marks r) (inj : ∀ p, Function.Injective (r p)) :
    V M = factor (Fintype.card ι) T P := by
  exact prod_congr rfl fun p _ => by rw [rate_formula M inj]

def normalized (k W : ℕ) (b : ℝ) (x : Stage) :=
  factor k (edge b x.2) (sieve W x) * mainLog W x

theorem product_limit {W : ℕ} (hw : 0 < W) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (normalized k W b) stages (𝓝 (exp (-eulerMascheroniConstant)/(b/3))) := by
  have h : Tendsto (fun x : Stage => ratio k (edge b x.2) (sieve W x)) stages (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (coeff_small (2*(2*(k:ℝ)+1)))
    filter_upwards [dTop.eventually (eventually_gt_atTop 0),large_d (2*(k:ℝ)+1)] with x hd hc
    rw [Real.norm_eq_abs]
    exact ratio_bound hw hd hc
  have m := h.mul ((universal hb).comp nTop)
  rw [one_mul] at m
  refine m.congr' ?_
  apply at_fixed
  intro d
  filter_upwards [(edge_top hb).eventually_ge_atTop (preMod W (d+1))] with N he
  rw [normalized,mainLog,scale,factor_identity,← mul_assoc,mul_assoc _ _ (residueDensity _),
    remove_presieve (sieve_pos _ _) he]
  exact (mul_assoc _ _ _).symm

theorem V0_limit {W : ℕ} (hw : 0 < W) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : Stage => (∏ p : PrimeIndex (edge b x.2) (sieve W x),
        (1-1/(p.val-1:ℝ))) * mainLog W x) stages
      (𝓝 (exp (-eulerMascheroniConstant)/(b/3))) := by
  exact (product_limit hw 0 hb).congr fun x => by rw [normalized,factor_zero]

end
end Erdos287.Scheme13Correction
