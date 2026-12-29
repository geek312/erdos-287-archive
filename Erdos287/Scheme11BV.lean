import Erdos287.Scheme10Signed
import Erdos287GapTheory.WeightedBV

/-! Distribution with finite rows at every strictly subcritical exponent.
All estimates are for the given rows, including multiplicities. -/
namespace Erdos287.Scheme11BV
open Finset Filter Real Erdos287GapTheory ElliottHalberstamConjecture
open Erdos287GapTheory.AffineSieve Scheme10Signed
open Scheme10Far (Expansion)
open Scheme10Sieve (main primeWeight SignedDispersionInput)
open scoped Topology Classical
noncomputable section

theorem weighted_bv_below_half {θ : ℝ} (hθ : θ < 1/2) (A : ℝ) (hA : 0<A) (k : ℕ) :
    ∃ C>0, ∀ x : ℕ, 2<x → ∀ D Q : ℕ, 0<D → ∀ S : Finset ℕ,
      S ⊆ Icc 1 Q → (∀ q∈S, Squarefree q) →
      (∀ q∈S, D*q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊) →
      (∀ q∈S, D*q ≤ x) →
      (∑ q ∈ S, E x (D*q)*(k:ℝ)^q.primeFactors.card)^2 ≤
        (C*x/(Real.log x)^A)*(3*x*(harmonic Q:ℝ)^(2*k^2)) := by
  obtain ⟨C,hC,hbv⟩ := primeCountingBV θ hθ A hA
  refine ⟨C,hC,?_⟩
  intro x hx D Q hD S hS hs hcut hlen
  have hd := dilated_BV_sum hD hcut (E x) (fun l hl => count_error_minorant (mem_Icc.mp hl).1)
  exact weighted_progression_bound S hS hs _ (by positivity)
    (fun q hq => count_error_minorant (mem_Icc.mp (hcut q hq)).1)
    (fun q hq => prime_progression_pointwise hD (hs q hq) (hlen q hq))
    (hd.trans (hbv x hx))

def bucket (T : Expansion) (x : ℕ) := (T.rows).filter (fun t => T.bound t = x)
def endpoints (T : Expansion) := (T.rows).image T.bound
def envelope (θ : ℝ) (T : Expansion) (V : ℕ → ℝ) : Prop :=
  (∀ t ∈ T.rows, T.modulus t ≤ ⌊(T.bound t:ℝ)^θ⌋₊) ∧
  ∀ x ∈ endpoints T, 2 < x ∧ 0 ≤ V x ∧
    ∀ q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊,
      ∑ t ∈ (bucket T x).filter (fun t => T.modulus t = q), |T.coef t| ≤ V x

def budget (T : Expansion) (V : ℕ → ℝ) (A : ℝ) :=
  ∑ x ∈ endpoints T, V x * (x / (log x)^A)

set_option maxHeartbeats 1200000 in
theorem all_rows_bound {θ A : ℝ} (hθ : θ < 1/2) (ha : 0 < A) :
    ∃ C > (0:ℝ), ∀ T : Expansion, T.valid 0 → ∀ V, envelope θ T V →
      |∑ t ∈ T.rows, row T t| ≤ C * budget T V A := by
  obtain ⟨C,hc,bv⟩ := primeCountingBV θ hθ A ha
  refine ⟨C,hc,?_⟩
  intro T v V hv
  refine (abs_sum_le_sum_abs ..).trans ?_
  have mem : ∀ t ∈ T.rows, T.bound t ∈ endpoints T :=
    fun t ht => mem_image_of_mem _ ht
  rw [← sum_fiberwise_of_maps_to mem, budget,mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨hx2,hvx,hqv⟩ := hv.2 x hx
  let Q := Icc 1 ⌊(x:ℝ)^θ⌋₊
  have mq : ∀ t ∈ bucket T x, T.modulus t ∈ Q := by
    intro t ht
    obtain ⟨l,h⟩ := mem_filter.mp ht
    have s := hv.1 t l
    exact mem_Icc.mpr ⟨(v t l).2.1,by rw [← h]; exact s⟩
  change (∑ t ∈ bucket T x, |row T t|) ≤ _
  rw [← sum_fiberwise_of_maps_to mq]
  calc
    _ ≤ (∑ q ∈ Q, V x * E x q) := by
      apply sum_le_sum
      intro q hq
      have hq1 := (mem_Icc.mp hq).1
      let : NeZero q := ⟨by omega⟩
      have nn : 0 ≤ E x q := (abs_nonneg _).trans (le_ciSup
        (Finite.bddAbove_range (fun z : (ZMod q)ˣ =>
        |(x.primeCountingMod q z:ℝ) - (x.primeCounting:ℝ) / q.totient|)) 1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hqv q hq) nn)
      rw [sum_mul]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨r,s⟩ := mem_filter.mp ht
      obtain ⟨a,b⟩ := mem_filter.mp r
      rw [← b,← s]
      exact row_bound T v a
    _ ≤ V x * (C*x/(log x)^A) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (bv x hx2) hvx
    _ = _ := by ring


theorem bv_signed {θ A : ℝ} {H : ℕ → ℝ} {T : ℕ → Expansion} {V : ℕ → ℕ → ℝ}
    (hθ : θ < 1/2) (ha : 0 < A)
    (ok : ∀ᶠ N in atTop, 0 < H N ∧ (T N).valid 0 ∧ envelope θ (T N) (V N))
    (cost : Tendsto (fun N => budget (T N) (V N) A / H N) atTop (𝓝 0)) :
    SignedDispersionInput H T := by
  obtain ⟨C,_,h⟩ := all_rows_bound hθ ha
  unfold Scheme10Sieve.SignedDispersionInput
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have lim := cost.const_mul C
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ lim
  filter_upwards [ok] with N hn
  simp only [row_sum,abs_div,abs_of_pos hn.1,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h _ hn.2.1 _ hn.2.2) hn.1.le

theorem absorb_fixed_factor {b δ θ : ℝ} (slack : b+2*δ < θ) (D : ℝ) :
    ∀ᶠ x : ℕ in atTop, D * (x:ℝ)^(b+2*δ) ≤ (x:ℝ)^θ := by
  have hl := (tendsto_rpow_atTop (sub_pos.mpr slack)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_ge_atTop D,eventually_gt_atTop 0] with x hx hp
  have hxp : (0:ℝ) < x := by exact_mod_cast hp
  exact (mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ (x:ℝ)^(b+2*δ))).trans
    (by simp only [Function.comp_apply,← Real.rpow_add hxp,sub_add_cancel]; exact le_rfl)

theorem two_scale_slack :
    (9/20:ℝ)+2*(1/50) < 99/200 ∧ (99/200:ℝ)<1/2 ∧
    (999/2000:ℝ)+2*(1/5000) < 9999/20000 ∧ (9999/20000:ℝ)<1/2 := by norm_num

end
end Erdos287.Scheme11BV
