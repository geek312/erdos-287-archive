import Erdos287.Scheme14Retention
import Erdos287.Scheme14FourthMoment

/-!
# Uniform normalized second moment of the Selberg square

For a fixed presieve the sieve mass at the divisor cutoff is eventually at
most the main logarithm. Comparing with the square of the lower mass thus
costs two powers of the logarithm per site, beyond the fifteen powers in
the fourth moment. No assumption on the pair distribution is needed.
-/
namespace Erdos287.Scheme14Retention
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open Maynard.Cube Transfer Scheme11Grouped
open Scheme13System Scheme13Window Scheme13Limits Scheme13Remainders Scheme13Models
open Scheme14FourthMoment
noncomputable section

private theorem mass_upper {P : ℕ} (hp : 0 < P) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    ∀ᶠ N : ℕ in atTop, sieveMass P (cut δ N) ≤ scale P N := by
  have lim : Tendsto (fun N : ℕ => sieveMass P (cut δ N) / scale P N)
      atTop (𝓝 δ) := by
    simpa [scale,sieveMass,cut,show 2*δ/2 = δ by ring] using
      Scheme12DoubleBox.sieveMass_limit (P:=fun _ => P) (b:=2*δ)
        (by positivity) (Eventually.of_forall fun _ => hp) (logTop.const_div_atTop _)
  filter_upwards [lim.eventually_lt_const hu, (scaleTop hp).eventually (eventually_gt_atTop 0)]
    with N hn hs
  exact (div_lt_one hs).mp hn |>.le

private theorem log_upper {P : ℕ} (hp : 0 < P) {N : ℕ} (hn : 1 < (N:ℝ)) :
    scale P N ≤ 1 + log N := by
  have d : residueDensity P ≤ 1 := (div_le_one (by positivity : 0 < (P:ℝ))).mpr
    (by exact_mod_cast Nat.totient_le P)
  exact (mul_le_of_le_one_left (log_pos hn).le d).trans (le_add_of_nonneg_left zero_le_one)

private theorem doubled {x : ℝ} (hx : 1 < x) :
    1 + log (2 * x) ≤ 2 * (1 + log x) := by
  rw [log_mul (by norm_num) (by linarith)]
  linarith [log_pos hx, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem compare {x y l u L b B p : ℝ} {k : ℕ}
    (hx : 0 < x) (hp : 0 < p) (hy : 0 ≤ y) (hl : 0 < l) (hu : 0 ≤ u)
    (hy' : y ≤ l) (hl' : l ≤ L) (hu' : u ≤ 2*L)
    (he : p*x*l^k ≤ b) (hB : B ≤ 2*(2*x)*(y^k)^4*u^(15*k)) :
    x * B ≤ (4*2^(15*k)/p^2) * b^2 * L^(17*k) := by
  have hL := hl.trans_le hl'
  have hpow : l^(2*k)*L^(15*k) ≤ L^(17*k) := by
    rw [show 17*k = 2*k + 15*k by omega, pow_add]
    gcongr
  calc
    x * B ≤ x * (2*(2*x)*(l^k)^4*(2*L)^(15*k)) := by
      refine (mul_le_mul_of_nonneg_left hB hx.le).trans ?_
      gcongr
    _ = (4*2^(15*k)/p^2) * (p*x*l^k)^2 * (l^(2*k)*L^(15*k)) := by
      rw [mul_pow (2:ℝ) L, mul_comm 2 k, pow_mul l k 2]
      field_simp
      ring
    _ ≤ _ := by gcongr

/-- A fourth-moment bound normalized by the square of the actual mass.
Only a one-sided lower bound on this mass is required. -/
theorem ratio (k : ℕ) {W : ℕ} {δ : ℝ} (hd : 0 < δ) (hv : 2*δ < 1/2)
    {A : Fin k → ℕ} (sys : ∀ D, System A (preMod W D)) (s : Span)
    {f : V k → ℝ} (t : Test f δ) {I : ℝ} (hi : 0 < I) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let w := wgt W δ A f (D,N)
      let H := base k W (D,N) * (frac s * I)
      H / 2 ≤ ∑ n ∈ win s N, w n →
        (N:ℝ) * (∑ n ∈ win s N, w n ^ 2) ≤
          C * (∑ n ∈ win s N, w n)^2 * (1+log N)^(17*k) := by
  let P := preMod W (D+1)
  let p := frac s * I / (2*(P:ℝ))
  have hP : 0 < P := sieve_pos W (D,0)
  have hp : 0 < p := by
    have := frac_pos s
    unfold p
    positivity
  refine ⟨4*2^(15*k)/p^2, by positivity, ?_⟩
  filter_upwards [mass_upper hP hd (by linarith), castTop.eventually (eventually_gt_atTop 1)]
    with N hsys hn
  intro w H h
  have hq := fourth_moment_window (W:=W) (x:=(D,N)) s (sys (D+1)) t (by linarith) hn.le
  have hl : 0 < scale P N := mul_pos (density_pos hP) (log_pos hn)
  have Hdef : p * (N:ℝ) * scale P N ^ k = H / 2 := by
    change (frac s * I / (2*(P:ℝ))) * N * scale P N ^ k =
      ((N:ℝ) * scale P N ^ k / P * (frac s * I)) / 2
    ring
  have hy : 0 ≤ sieveMass P (cut δ N) := by
    unfold sieveMass; exact sum_nonneg (fun _ _ => by positivity)
  have hu : 0 ≤ 1 + log (2 * (N:ℝ)) :=
    add_nonneg zero_le_one (log_nonneg (by linarith))
  exact compare (zero_lt_one.trans hn) hp hy hl hu hsys (log_upper hP hn)
    (doubled hn) (Hdef.le.trans h) hq

end
end Erdos287.Scheme14Retention
