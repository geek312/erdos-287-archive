import Erdos287GapTheory.BoundedGapFree
import Erdos287GapTheory.CubeMarginal
import Erdos287GapTheory.PreSieveCRT
import Erdos287GapTheory.PeriodicHarmonic

/-! A common scale for the ordinary mass and each of the 400 marked masses. -/
namespace Erdos287.Scheme10
open Filter Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve
open Erdos287GapTheory.Maynard.Cube
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem marginal_margin (i : Fin 400) :
    (20049/20000:ℝ)*realI < (489/2000:ℝ)*400*realJ i := by
  have same (j : Fin 400) : realJ j = realJ i := by
    apply mul_left_cancel₀ (show (400:ℝ)*((400:ℕ).factorial:ℝ) ≠ 0 by positivity)
    rw [normalized_real_J, normalized_real_J]
  have hsum : (∑ j, realJ j) = (400:ℝ)*realJ i := by
    calc
      _ = ∑ _ : Fin 400, realJ i := sum_congr rfl fun j _ => same j
      _ = _ := by simp
  rw [mul_assoc, ← hsum]
  exact continuous_margin.2

def tol := realI / 10000000

theorem tol_pos : 0 < tol := div_pos continuous_margin.1 (by norm_num)

theorem common_scale {N P : ℕ} (hp : 0 < P) (hn : 0 < N)
    (lt : 10 ≤ Real.log N) (big : 1 / tol ≤ Real.log N)
    (hb : (P:ℝ) ≤ (Real.log N)^5) :
    let L := residueDensity P * Real.log ((N:ℝ)^(489/2000:ℝ))
    let H := (N:ℝ)/P * L^400
    0 < L ∧ 0 < H ∧ (N:ℝ)/(Real.log N)^2006 ≤ tol*H ∧
    (599/1000:ℝ)*N/Real.log N/P.totient * L^401 = (599/1000:ℝ)*(489/2000)*H := by
  intro L H
  have pp : (0:ℝ) < P := by exact_mod_cast hp
  have pn : (0:ℝ) < N := by exact_mod_cast hn
  have q : (1:ℝ) ≤ P.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  have pq : (0:ℝ) < P.totient := by linarith
  have ll : 0 < Real.log N := by linarith
  have le : L = ((P.totient:ℝ)/P) * (489/2000 * Real.log N) := by
    dsimp [L,residueDensity]; rw [Real.log_rpow pn]
  have low : 1/(P:ℝ) ≤ L := by
    rw [le]
    exact (div_le_div_of_nonneg_right q pp.le).trans (le_mul_of_one_le_right
      (by positivity) (by linarith))
  have lp := lt_of_lt_of_le (by positivity) low
  have ht := tol_pos
  refine ⟨lp, by unfold H; positivity, ?_, ?_⟩
  · have small : 1 ≤ tol*Real.log N := by
      rw [mul_comm]; exact (div_le_iff₀ ht).mp big
    have x := pow_le_pow_left₀ pp.le hb 401
    rw [←pow_mul] at x
    have x' : (P:ℝ)^401 ≤ tol * (Real.log N)^2006 := by
      calc
        _ ≤ (Real.log N)^2005 := x
        _ ≤ (Real.log N)^2005 * (tol * Real.log N) := le_mul_of_one_le_right (by positivity) small
        _ = _ := by rw [show 2006=2005+1 by rfl,pow_succ]; ring
    calc
      _ ≤ tol * ((N:ℝ) / P * (1/(P:ℝ))^400) := by
        rw [one_div,inv_pow,← div_eq_mul_inv]
        field_simp
        linarith only [x']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) low _) (by positivity)) ht.le
  · rw [show 401=400+1 by rfl, pow_succ]
    have e : (599/1000:ℝ)*N/Real.log N/P.totient * L =
        (599/1000:ℝ)*(489/2000)*((N:ℝ)/P) := by
      rw [le]; field_simp
    unfold H
    rw [mul_comm (L^400) L, ←mul_assoc, e]
    ring

theorem ordinary_comparison {M X N P L H E : ℝ} (hp : 0 < P) (lp : 0 < L)
    (hh : H = N/P * L^400) (ph : 0 < H)
    (he : E ≤ tol * H)
    (hm : |X / L^400 - realI| ≤ tol)
    (hr : |M - 3*N/(5*P)*X| ≤ E) :
    M < (6001/10000:ℝ)*realI*H := by
  have scale : 3*N/(5*P)*X = (3/5:ℝ) * (X/L^400) * H := by
    rw [hh]; field_simp
  rw [scale] at hr
  have a := mul_le_mul_of_nonneg_right (abs_le.mp hm).2 ph.le
  have b := (abs_le.mp hr).2.trans he
  unfold tol at a b
  linarith only [a,b,mul_pos continuous_margin.1 ph]

theorem marked_comparison (i : Fin 400) {M X c b L H E : ℝ}
    (lp : 0 < L) (ph : 0 < H)
    (hc : b * L^401 = (599/1000:ℝ)*(489/2000)*H) (hb : b ≤ c)
    (he : E ≤ tol * H)
    (hm : |X / L^401 - realJ i| ≤ tol)
    (hr : |M - c*X| ≤ E) :
    (6001/10000:ℝ)*realI*H / 400 ≤ M := by
  have a := (abs_le.mp hm).1
  have margin := marginal_margin i
  unfold tol at a he
  have x : 0 < X := by
    have m : 0 < X/L^401 := by linarith only [a,margin,continuous_margin.1]
    simpa only [zero_mul] using (lt_div_iff₀ (pow_pos lp 401)).mp m
  have cost := mul_le_mul_of_nonneg_right hb x.le
  have scale : b*X = (599/1000:ℝ)*(489/2000)*H * (X/L^401) := by
    rw [←hc]; field_simp
  rw [scale] at cost
  have low : (6001/10000:ℝ)*realI/400 + realI/10000000 ≤
      599/1000*(489/2000)*(X/L^401) := by
    linarith only [a,margin,continuous_margin.1]
  linarith only [mul_le_mul_of_nonneg_right low ph.le, cost,he,(abs_le.mp hr).1]
theorem sum_marked {ι : Type} [Fintype ι] (A : ι → ℕ) (N P : ℕ)
    (w : ℕ → ℝ) (B : ℝ) (hc : Fintype.card ι = 400)
    (h : ∀ m, B/400 ≤ ∑ n ∈ window N,
      (if P ∣ n then (if (form A m n).Prime then (1:ℝ) else 0) else 0) * w n) :
    B ≤ S₂ N A (fun n => (if P ∣ n then (1:ℝ) else 0) * w n) := by
  classical
  calc
    B = ∑ _ : ι, B/400 := by simp [hc]; ring
    _ ≤ ∑ m : ι, ∑ n ∈ window N,
        (if P ∣ n then (if (form A m n).Prime then (1:ℝ) else 0) else 0) * w n :=
      sum_le_sum (fun i _ => h i)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      rw [← sum_mul]
      by_cases hd : P ∣ n
      · simp [hd,hits]
      · simp [hd]
end
end Erdos287.Scheme10
