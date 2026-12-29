import Erdos287.EbadiShiftTransfer
namespace Erdos287.EbadiShift
open Finset Real Filter Scheme2 Scheme3 ShiftedParity
open Erdos287PrimeTheory Erdos287PrimeTheory.EbadiLocal Erdos287PrimeTheory.ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

/-- A one-prime input, stated at the precision actually used here. -/
def SparseEmptyIntervals (φ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → φ+δ<1 → ∀ᶠ M : ℕ in atTop,
    AlmostAllShortIntervalPrimes M (2*length M (φ+δ))

/-- The interval nonemptiness consequence of a short-interval PNT. -/
def HuxleyShortPNT : Prop :=
  ∀ α : ℝ, 7/12 < α → α < 1 → ∀ᶠ n : ℕ in atTop,
    ∃ p ∈ Ioc n (n + length n α), Nat.Prime p

theorem one_prime_transfer {φ : ℝ} (fu : φ < 1) (h : SparseEmptyIntervals φ) : Gains φ := by
  apply raw_gains fu
  intro δ dp du
  let α := φ+δ
  have xp := tendsto_natCast_atTop_atTop (R:=ℝ)
  have s := (tendsto_rpow_atTop (show 0 < 1-α by unfold α;linarith)).comp xp
  filter_upwards [h δ dp du,eventually_ge_atTop 1000,s.eventually_ge_atTop 40,
    (tendsto_log_atTop.comp xp).eventually_ge_atTop 1] with M good b z lg A hA eq
  change 40 ≤ (M:ℝ)^(1-α) at z
  change 1 ≤ log M at lg
  let D := 2*length M α
  let U := highUnitSteps A hA.nonempty
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have cap : (D:ℝ) ≤ 2*(M:ℝ)^α := by
    unfold D length
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  have fit : 20*D ≤ M := by
    have a := mul_le_mul_of_nonneg_right z (rpow_nonneg mp.le α)
    rw [← rpow_add mp,sub_add_cancel,rpow_one] at a
    exact_mod_cast (show 20*(D:ℝ) ≤ M by linarith)
  have dd : 2 ≤ D := good.1
  have gain : M / (5*D) ≤ U := by
    rw [← eq]
    exact highUnitSteps_ge_of_almost_all_short_primes hA (by omega) (δ:=D) (by omega)
      (by rw [eq]; exact good)
  have up : 1 ≤ U := le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < 5*D)).mpr
    (by omega)) gain
  have raw : M ≤ 10*U*D := by
    have a := Nat.lt_mul_div_succ M (by omega : 0 < 5*D)
    exact a.le.trans (by nlinarith [Nat.mul_le_mul_left (5*D) gain])
  change (M:ℝ) ≤ 192*(U:ℝ)*(M:ℝ)^α*(log M)^2
  calc
    _ ≤ 10*(U:ℝ)*D := by exact_mod_cast raw
    _ ≤ 10*(U:ℝ)*(2*(M:ℝ)^α) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ ≤ 192*(U:ℝ)*(M:ℝ)^α := by linarith [show 0 ≤ (U:ℝ)*(M:ℝ)^α by positivity]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ lg)

theorem empty_of_huxley (h : HuxleyShortPNT) : SparseEmptyIntervals (7/12) := by
  intro δ dp du
  let α : ℝ := 7/12 + δ
  have an : 0 ≤ α := by unfold α;linarith
  obtain ⟨B,a⟩ := eventually_atTop.mp (h α (by unfold α;linarith) du)
  filter_upwards [eventually_ge_atTop (5*B+1)] with M b
  have low : 1 ≤ length M α := Nat.le_floor (by
    push_cast; exact one_le_rpow (by exact_mod_cast (show 1≤M by omega)) an)
  refine ⟨by change 2 ≤ 2*length M α;omega,?_⟩
  rw [show 2*length M (7/12+δ)/2 = length M α by change 2*length M α/2=_; omega]
  apply le_trans _ (Nat.zero_le (M/40))
  apply Nat.le_zero.mpr
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  let P := fun x : ℕ => ∀ p ∈ Ioc x (x+length M α), ¬ Nat.Prime p
  have get : ∀ [d : DecidablePred P], n ∈ (Icc (M/5) M).filter P → n ∈ Icc (M/5) M ∧ P n :=
    fun [_] z => mem_filter.mp z
  obtain ⟨x,y⟩ := @get (fun a => Classical.propDecidable (P a)) hn
  obtain ⟨l,u⟩ := mem_Icc.mp x
  obtain ⟨p,hp,q⟩ := a n (by omega)
  have m : length n α ≤ length M α :=
    Nat.floor_mono (rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr u) an)
  obtain ⟨a,c⟩ := mem_Ioc.mp hp
  exact y p (mem_Ioc.mpr ⟨a,by omega⟩) q

theorem five_twelfths_of_huxley (h : HuxleyShortPNT) : Gains (7/12) :=
  one_prime_transfer (by norm_num) (empty_of_huxley h)

theorem gains_mono {α β : ℝ} (h : Gains α) (ab : α ≤ β) : Gains β := by
  intro ε ep
  have r := h (β-α+ε) (by linarith)
  rw [show 1-α-(β-α+ε)=1-β-ε by ring,show -α-(β-α+ε)= -β-ε by ring] at r
  exact r

theorem three_fourteenths_of_huxley (h : HuxleyShortPNT) : Gains (11/14) :=
  gains_mono (five_twelfths_of_huxley h) (by norm_num)

end
end Erdos287.EbadiShift

