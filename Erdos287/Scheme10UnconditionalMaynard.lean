import Erdos287.Scheme10Maxima
import Erdos287.Scheme10MaynardGap
import Erdos287.Scheme10MaynardMass
import Erdos287.Scheme10MaynardRemainder
import Erdos287.Scheme10MaynardModel
import Erdos287PrimeTheory.AritySpaceSynthesis

/-! Uniformity in the varying tree is required before the arity-space argument. -/
namespace Erdos287.Scheme10
open Finset Filter Erdos287GapTheory Erdos287PrimeTheory Erdos287GapTheory.Constellation
open Erdos287GapTheory.AffineSieve Erdos287GapTheory.Maynard.Cube
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem eventual_sieve_aux (k : ℕ) (hk : k=399) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ → ℕ) (W : ℕ), (∀ i, 100 ≤ q i) →
      0 < W → (W:ℝ) ≤ (Real.log N)^4 → lcmSet (D q k) ∣ W →
      ∃ w : ℕ → ℝ, (∀ n ∈ window N, 0 ≤ w n) ∧
        S₁ N w < S₂ N (fun i : D q k => W / i.val) w := by
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lt := Real.tendsto_log_atTop.comp nt
  filter_upwards [models_for_indices tol_pos, aux_ordinary_remainder_400 k hk 2006, aux_prime_remainder_400 k hk 2006,
    Scheme10Mass.normalized_prime_mass (c:=599/1000) (by norm_num) (by norm_num),
    lt.eventually_ge_atTop 10,lt.eventually_ge_atTop (1/tol),eventually_ge_atTop (1:ℕ)]
    with N model ord prime mass logN large pos
  intro q W hq hw cap div
  change 10 ≤ Real.log N at logN
  have one : 1 ≤ Real.log N := by linarith
  let P := preMod W (smallCut N)
  let R := (N:ℝ)^(489/2000:ℝ)
  let T := ⌊R⌋₊
  let L := residueDensity P * Real.log R
  let H := (N:ℝ)/P * L^400
  have pp : 0 < P := Nat.mul_pos (prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp) (primorial_pos _)
  have hb : (P:ℝ) ≤ (Real.log N)^5 := by
    apply (preMod_bound hw one cap).2.trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  obtain ⟨lp,ph,he,hc⟩ := common_scale pp pos logN large hb
  have card : Fintype.card ↥(D q k) = 400 :=
    (Fintype.card_coe _).trans ((card_D hq k).trans (by omega))
  let e : Fin 400 ≃ ↥(D q k) := Fintype.equivOfCardEq ((Fintype.card_fin 400).trans card.symm)
  let y := fun r : D q k → ℕ => Transfer.testF (Transfer.logPoint R (r ∘ e))
  let l := coefficients T P y
  let f := fun i : D q k => W/i.val
  let w := weight f (support T P) l
  let w₀ := fun n => (if P ∣ n then (1:ℝ) else 0) * w n
  obtain ⟨yb, mi, mj⟩ := model k q W hw div cap e
  refine ⟨w₀, fun n _ => ?_, ?_⟩
  · dsimp only [w₀, w, weight]
    split <;> positivity
  have high : S₁ N w₀ < (6001/10000:ℝ)*realI*H := by
    exact ordinary_comparison (by exact_mod_cast pp : (0:ℝ)<P) lp rfl ph he mi
      (ord q W hq hw cap div y yb)
  refine high.trans_le (sum_marked f N P w _ card ?_)
  intro m
  obtain ⟨i,rfl⟩ := e.surjective m
  have md := (member_dvd (e i).property).trans div
  exact marked_comparison i lp ph hc (mass W (f (e i)) hw cap (Nat.div_dvd_of_dvd md))
    he (mj i) (prime q W hq hw cap div (e i) y yb)

theorem eventual_sieve_400 :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ → ℕ) (W : ℕ), (∀ i, 100 ≤ q i) →
      0 < W → (W:ℝ) ≤ (Real.log N)^4 → lcmSet (D q 399) ∣ W →
      ∃ w : ℕ → ℝ, (∀ n ∈ window N, 0 ≤ w n) ∧
        S₁ N w < S₂ N (fun i : D q 399 => W / i.val) w :=
  eventual_sieve_aux 399 rfl

theorem unconditional_constellation_supply_400 : ConstellationSupply400 := by
  obtain ⟨N₀,hs⟩ := eventually_atTop.1 eventual_sieve_400
  refine ⟨N₀,?_⟩
  intro N hn q hq small
  obtain ⟨w, hw, good⟩ := hs N hn q _ hq (canonicalW_pos _ q hq) small (treeW_divisible _ q)
  exact pairAt_of_sieve (S:=D q 399) (W:=treeW 399 q) w hw good

theorem erdos287_arity_space_unconditional : AritySpaceConclusion :=
  arity_space_synthesis unconditional_constellation_supply_400

theorem erdos287_maxima_unconditional : Scheme10Maxima.MaximaConclusion :=
  Scheme10Maxima.maxima_of_supply unconditional_constellation_supply_400

theorem joint_porosity_unconditional : Scheme10Maxima.JointPorosity :=
  Scheme10Maxima.joint_of_arity (arity_log_holes_of_supply 399 unconditional_constellation_supply_400)
end
end Erdos287.Scheme10
