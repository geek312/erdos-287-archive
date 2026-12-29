import Erdos287.Scheme17ThirteenBudget
import Erdos287.Scheme14RetentionRatio
import Erdos287.Scheme13Growth

/-! Effective squared-weight ratio on a discrete product box. -/
namespace Erdos287.Scheme17ThirteenSupply
open Scheme15Trial
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme11Grouped Scheme13BasicRows Scheme5 Scheme12FarCDF Scheme12Relative Scheme13BoxLaw Scheme13Frame
open Scheme13Normalizers Scheme13System Scheme13Limits Scheme13Growth
open Scheme14 Scheme14FourthMoment
open private compare doubled from Erdos287.Scheme14RetentionRatio
noncomputable section
set_option maxHeartbeats 1400000

variable {K N P : ℕ} {h W δ : ℝ}

theorem mass_floor {x y L B b : ℝ} (hp : 0 < P)
    (hl : log P ≤ dy 82000) (hk : (K:ℝ) ≤ dy 12000)
    (hx : 0 < x) (hy : x/10000 ≤ y) (hL : 0 < L) (hs : 1/dy 12000 ≤ h)
    (hb : 99/100 ≤ B/(L*h)) (hw : (1-e₀)*(y*B^K/P) ≤ b) :
    floorMass*x*L^K ≤ b := by
  have hp' : (0:ℝ)<P := Nat.cast_pos.mpr hp
  have hh := (one_div_pos.mpr (dy_pos _)).trans_le hs
  have b₀ := (le_div_iff₀ (mul_pos hL hh)).mp hb
  have b₁ : L/dy 12001 ≤ B := by
    rw [show dy 12001 = dy 12000 + dy 12000 from (Scheme13FarPresieve.dy_double 12000).symm,
      ← two_mul, mul_comm (2:ℝ), div_mul_eq_div_div]
    have h₁ := mul_le_mul_of_nonneg_left hs hL.le
    rw [mul_one_div] at h₁
    linarith only [b₀,h₁, mul_pos hL hh]
  have dp := dy_pos 12001
  have y₀ := (div_pos hx (by norm_num : (0:ℝ)<10000)).trans_le hy
  calc
    _ ≤ 1 / (20000 * (P:ℝ) * dy 12001^K) * x * L^K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (floorMass_le hk hp hl)
        hx.le) (pow_nonneg hL.le _)
    _ = 1/2*(x/10000*(L/dy 12001)^K/P) := by
      rw [div_pow]
      have dp' := (pow_pos dp K).ne'
      field_simp
      ring
    _ ≤ (1-e₀)*(y*B^K/P) := by
      have t : 0 ≤ L/dy 12001 := (div_pos hL dp).le
      have bp := t.trans b₁
      exact mul_le_mul (by norm_num [e₀]) (div_le_div_of_nonneg_right
        (mul_le_mul hy (pow_le_pow_left₀ t b₁ K) (pow_nonneg t K) y₀.le) hp'.le)
        (div_nonneg (mul_nonneg (by positivity) (pow_nonneg t K)) hp'.le) (by norm_num [e₀])
    _ ≤ _ := hw

theorem effective_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ}
    (s : System A P) (he : Fintype.card ι = K)
    (hp : 0 < P) (hl : log P ≤ dy 82000) (hk : (K:ℝ) ≤ dy 12000)
    (hn : 1 < (N:ℝ)) (hs : 1/dy 12000 ≤ h)
    (hb : 99/100 ≤ second P N h W/(residueDensity P*log N*h))
    (herr : err P N ≤ 1/2) (hd : 0 ≤ δ) (hd' : 4*δ ≤ 1)
    (hw : (1-e₀)*(spanLen N (lengthEnd N)*second P N h W^K/P) ≤
      ∑ n ∈ sampleWindow N, common A (Scheme13Limits.cut δ N) P (tensor (value N h W)) n) :
    let w := common A (Scheme13Limits.cut δ N) P (tensor (value N h W))
    (N:ℝ) * (∑ n ∈ sampleWindow N, w n ^ 2) ≤
      ratioCost K * (∑ n ∈ sampleWindow N, w n)^2 * loss N^(17*K) := by
  intro w
  have hp' : (0:ℝ) < P := Nat.cast_pos.mpr hp
  have ht : (0:ℝ) < P.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)
  have hx := log_pos hn
  have hN := zero_lt_one.trans hn
  have hlp : 0 < residueDensity P * log N := mul_pos (div_pos ht hp') hx
  have lm := mass_floor hp hl hk hN (length_props N).2.2 hlp hs hb hw
  have m : sieveMass P (Scheme13Limits.cut δ N) ≤ residueDensity P * log N := by
    have bound := (abs_le.mp ((sieve_cdf hp hn hd).trans herr)).2
    have u := (div_le_iff₀ hlp).mp
      (show sieveMass P ((N:ℝ)^δ)/(residueDensity P*log N) ≤ 1 by linarith only [bound, hd'])
    rw [one_mul] at u
    simpa only [sieveMass, Scheme13Limits.cut, Nat.floor_natCast] using u
  have xl : residueDensity P * log N ≤ loss N := by
    have d : residueDensity P ≤ 1 :=
      (div_le_one hp').mpr (by exact_mod_cast Nat.totient_le P)
    exact (mul_le_of_le_one_left hx.le d).trans (le_add_of_nonneg_left zero_le_one)
  have hu : 0 ≤ 1 + log (2*(N:ℝ)) := add_nonneg zero_le_one (log_nonneg (by linarith))
  have hy : 0 ≤ sieveMass P (Scheme13Limits.cut δ N) := sum_nonneg (fun _ _ => by positivity)
  have hY : ∀ r ∈ support (ι:=ι) (Scheme13Limits.cut δ N) P, |tensor (value N h W) r| ≤ 1 := by
    intro r _
    have vv (i : ι) := value_bounds (W:=W) hn ((one_div_pos.mpr (dy_pos _)).trans_le hs) (r i)
    unfold tensor
    rw [abs_of_nonneg (prod_nonneg (fun i _ => (vv i).1))]
    exact prod_le_one (fun i _ => (vv i).1) (fun i _ => (vv i).2)
  have height : ∀ n ∈ sampleWindow N, (n:ℝ) ≤ 2*N := by
    intro n hh
    exact_mod_cast ((mem_Icc.mp hh).2.trans (length_props N).2.1)
  have upper := fourth_moment_common s (show (1:ℝ) ≤ 2*N by linarith)
    ((support_four hn.le hd').trans (by linarith : (N:ℝ) ≤ 2*N)) hY height
  rw [he] at upper
  exact compare hN floorMass_pos hy hlp hu m xl (doubled hn) lm upper

end
end Erdos287.Scheme17ThirteenSupply
