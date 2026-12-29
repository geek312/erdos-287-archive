import Erdos287.Scheme13Window

/-! The two limits are taken in order. No uniformity in the presieve is required. -/
namespace Erdos287.Scheme13Limits
open Finset Filter Topology Real Erdos287GapTheory.AffineSieve Transfer
open Scheme13Window Scheme12PairCost
open scoped Classical
noncomputable section

abbrev Stage := ℕ × ℕ
def stages : Filter Stage := (atTop : Filter ℕ).curry (atTop : Filter ℕ)
def sieve (W : ℕ) (x : Stage) := preMod W (x.1+1)
def mainLog (W : ℕ) (x : Stage) := scale (sieve W x) x.2
def cut (δ : ℝ) (N : ℕ) := ⌊(N:ℝ)^δ⌋₊
def radius (b : ℝ) (N : ℕ) : ℝ := (N:ℝ)^(b/2)

theorem sieve_pos (W : ℕ) (x : Stage) : 0 < sieve W x :=
  Nat.mul_pos (prod_pos fun _ h => Nat.pos_of_mem_primeFactors h) (primorial_pos _)

theorem dTop : Tendsto (fun x : Stage => x.1) stages atTop :=
  tendsto_fst.mono_left curry_le_prod
theorem nTop : Tendsto (fun x : Stage => x.2) stages atTop :=
  tendsto_snd.mono_left curry_le_prod

theorem fixed {α : Type*} {f : Stage → α} {u : Filter α}
    (h : ∀ d, Tendsto (fun N => f (d,N)) atTop u) : Tendsto f stages u :=
  Tendsto.curry (f:=fun d N => f (d,N)) (Eventually.of_forall h)

theorem at_fixed {p : Stage → Prop} (h : ∀ d, ∀ᶠ N in atTop, p (d,N)) :
    ∀ᶠ x in stages, p x := eventually_curry_iff.mpr (Eventually.of_forall h)

set_option maxHeartbeats 1200000 in
theorem mainLogTop (W : ℕ) : Tendsto (mainLog W) stages atTop :=
  by
    refine fixed (f:=mainLog W) (u:=atTop) ?_
    intro d
    simp only [mainLog,sieve]
    have hp : 0 < preMod W (d+1) := sieve_pos W (d,0)
    exact scaleTop hp

theorem coeff_small (c : ℝ) :
    Tendsto (fun x : Stage => c/(x.1:ℝ)) stages (𝓝 0) :=
  (castTop.comp dTop).const_div_atTop _

theorem large_d (c : ℝ) : ∀ᶠ x : Stage in stages, c ≤ (x.1:ℝ) :=
  (castTop.comp dTop).eventually_ge_atTop _

theorem big_log : ∀ᶠ x : Stage in stages, 1 < (x.2:ℝ) :=
  (castTop.comp nTop).eventually (eventually_gt_atTop 1)

theorem ratio_radius (W : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun x => sieveMass (sieve W x) (radius b x.2)/mainLog W x) stages (𝓝 (b/2)) := by
  apply fixed
  intro d
  exact Scheme12DoubleBox.sieveMass_limit (P:=fun _ => preMod W (d+1)) hb
    (Eventually.of_forall fun _ => sieve_pos W (d,0)) (logTop.const_div_atTop _)

theorem ratio_limit (W : ℕ) :
    Tendsto (fun x => sieveMass (sieve W x) x.2/mainLog W x) stages (𝓝 1) := by
  simpa [radius] using ratio_radius W (by norm_num : (0:ℝ) ≤ 2)

theorem abel_limit (W k : ℕ) (C : ℝ) :
    Tendsto (fun x => abelError k (sieve W x) x.2 C) stages (𝓝 0) := by
  have haux : Tendsto (fun x : Stage => ((2+log (sieve W x))*exp 4)*
      (1+log (sieve W x))^2/log x.2*C) stages (𝓝 0) := by
    apply fixed
    intro d
    simpa only [zero_mul,sieve] using (logTop.const_div_atTop
      (((2+log (preMod W (d+1)))*exp 4)*(1+log (preMod W (d+1)))^2)).mul_const C
  have hs := tendsto_finsetSum (range k) (fun j _ => (ratio_limit W).pow j)
  have m := hs.mul haux
  rw [mul_zero] at m
  refine m.congr ?_
  intro x
  have eq : (∑ a : sieveAtoms (sieve W x) x.2, (a.val.totient:ℝ)⁻¹) =
      sieveMass (sieve W x) x.2 :=
    Finset.sum_attach (sieveAtoms (sieve W x) x.2) (fun n => (n.totient:ℝ)⁻¹)
  simp only [abelError,mainLog,scale,← sum_div,eq]

theorem box_error_limit (W k : ℕ) (c C : ℝ) :
    Tendsto (fun x => (sieveMass (sieve W x) x.2 / mainLog W x)^k *
        (c/(x.1:ℝ)) + abelError k (sieve W x) x.2 C) stages (𝓝 0) := by
  simpa only [mul_zero,zero_add] using
    (((ratio_limit W).pow k).mul (coeff_small c)).add (abel_limit W k C)

theorem cut_bounds {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) {n : ℕ} (hn : 1 ≤ (n:ℝ)) :
    1 ≤ cut δ n ∧ cut δ n ≤ n := by
  refine ⟨Nat.le_floor (by simpa using Real.one_le_rpow hn hd),?_⟩
  have h : (n:ℝ)^δ ≤ n := (rpow_le_rpow_of_exponent_le hn hu).trans_eq (rpow_one _)
  simpa [cut] using Nat.floor_mono h

theorem radius_bounds {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 2) {n : ℕ} (hn : 1 ≤ (n:ℝ)) :
    1 ≤ radius b n ∧ ⌊radius b n⌋₊ ≤ n :=
  ⟨one_le_rpow hn (by positivity), (cut_bounds (δ:=b/2) (by positivity) (by linarith) hn).2⟩

theorem endpoints {θ δ b : ℝ} (hd : 0 < δ) (hb : 0 ≤ b) (hlt : b + 2*δ < θ)
    (a P : ℕ) {x : ℕ → ℕ} (h : ∀ᶠ n in atTop, n ≤ x n) :
    ∀ᶠ n in atTop, Endpoint θ a P (cut δ n) (radius b n) (x n) := by
  have t := (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp castTop
  filter_upwards [h,t.eventually_ge_atTop ((a:ℝ)*P),eventually_gt_atTop 2,
    logTop.eventually_ge_atTop 2] with n hn he hp hl
  have e : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have en : (n:ℝ) ≤ (x n:ℝ) := by exact_mod_cast hn
  refine ⟨hp.trans_le hn,hl.trans (log_le_log e en),Nat.le_floor ?_⟩
  have hθ : 0 ≤ θ := by linarith
  refine le_trans ?_ (rpow_le_rpow e.le en hθ)
  push_cast
  change (a:ℝ)*P ≤ (n:ℝ)^(θ-(b+2*δ)) at he
  have eq : (n:ℝ)^(b+2*δ) = ((n:ℝ)^δ)^2 * ((n:ℝ)^(b/2))^2 := by
    rw [← rpow_mul_natCast e.le,← rpow_mul_natCast e.le,← rpow_add e]
    congr 1; push_cast; ring
  have bound := (le_div_iff₀ (rpow_pos_of_pos e (b+2*δ))).mp
    (show (a:ℝ)*P ≤ (n:ℝ)^θ/(n:ℝ)^(b+2*δ) by rw [← rpow_sub e]; exact he)
  rw [eq] at bound
  refine le_trans ?_ bound
  have h₁ : (cut δ n:ℝ) ≤ (n:ℝ)^δ := Nat.floor_le (by positivity)
  have h₂ : (⌊radius b n⌋₊:ℝ) ≤ (n:ℝ)^(b/2) := Nat.floor_le (by unfold radius; positivity)
  gcongr

end
end Erdos287.Scheme13Limits
