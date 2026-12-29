import Erdos287.Scheme14FourthCoefficients
import Erdos287.Scheme14FourthBound
import Erdos287.Scheme13Models

/-! Fourth moments for the common Selberg square, and a direct interval
version for all divisible templates including the unpresieved case. -/
namespace Erdos287.Scheme14FourthMoment
open Finset Erdos287GapTheory.AffineSieve
open Scheme11Grouped Scheme13System Scheme13Window Scheme13Limits Scheme13Models
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000

variable {ι : Type*} [Fintype ι] {A : ι → ℕ} {T P : ℕ} {y : (ι → ℕ) → ℝ}
  {X δ : ℝ} {t : Finset ℕ}

theorem fourth_moment_common [DecidableEq ι]
    (s : System A P) (hX : 1 ≤ X) (hr : (T:ℝ)^4 ≤ X)
    (hy : ∀ r ∈ support T P, |y r| ≤ 1) (ht : ∀ n ∈ t, (n:ℝ) ≤ X) :
    (∑ n ∈ t, (common A T P y n)^2) ≤
      2 * X * (sieveMass P T ^ Fintype.card ι)^4 * (1 + Real.log X)^(15*Fintype.card ι) := by
  exact fourth_moment_15K (P:=P) (D:=support T P) (l:=coefficients T P y)
    (fun n _ h => separated s h) hX hr
    (fun d hd => Nat.cast_le.mpr (mem_filter.mp hd).2.1) (fun d hd => coeff_sharp hy hd) ht

theorem support_four {N : ℕ} (hn : 1 ≤ (N:ℝ)) (hδ : 4*δ ≤ 1) :
    (cut δ N:ℝ)^4 ≤ N := by
  refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
    (Real.rpow_nonneg (Nat.cast_nonneg N) δ)) 4) ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith : δ*(4:ℕ) ≤ 1)).trans
    (Real.rpow_one _).le

theorem fourth_moment_window {k W : ℕ} {a : Fin k → ℕ}
    {f : Erdos287GapTheory.Maynard.Cube.V k → ℝ} {x : Stage}
    (σ : Span) (s : System a (sieve W x)) (test : Test f δ) (hδ : 4*δ ≤ 1)
    (hn : 1 ≤ (x.2:ℝ)) :
    (∑ n ∈ win σ x.2, (wgt W δ a f x n)^2) ≤
      2 * (2*(x.2:ℝ)) * (sieveMass (sieve W x) (cut δ x.2) ^ k)^4 *
        (1 + Real.log (2*(x.2:ℝ)))^(15*k) := by
  have b : ∀ n ∈ win σ x.2, (n:ℝ) ≤ 2 * x.2 := by
    intro n h
    have p := σ.pos
    have upper : n ≤ 2 * x.2 := by
      refine (mem_Icc.mp h).2.trans ?_
      exact Nat.div_le_of_le_mul <| by
        rw [show σ.D * (2*x.2) = (σ.D*2)*x.2 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast upper
  simpa only [Fintype.card_fin,wgt] using fourth_moment_common s
    (show (1:ℝ) ≤ 2*x.2 by linarith)
    ((support_four hn hδ).trans (by linarith : (x.2:ℝ) ≤ 2*x.2))
    (y:=valAt f x) (fun r _ => test.abs _) b

omit [Fintype ι] in
theorem divisible_separation {D : ℕ} {v : ι → ℕ}
    (inj : Function.Injective v) (mult : ∀ i, v i ∣ D)
    (pair : ∀ i j, v i < v j → v j - v i ∣ v i) (n : ℕ) :
    Pairwise fun i j => (form (fun i => D / v i) i n).Coprime
      (form (fun i => D / v i) j n) := by
  have left (i j : ι) (h : v i < v j) :
      (D / v i * n + 1).Coprime (D / v j * n + 1) := by
    let u := v j - v i
    have hu : 0 < u := Nat.sub_pos_of_lt h
    have di : u ∣ v i := pair i j h
    have dj : u ∣ v j := by
      rw [show v j = u + v i by exact (Nat.sub_add_cancel h.le).symm]
      exact dvd_add (dvd_refl _) di
    let z := v i / u * (D / v i * n + 1)
    have eq : z + 1 = v j / u * (D / v j * n + 1) := by
      apply Nat.eq_of_mul_eq_mul_left hu
      unfold z
      rw [mul_add u,← mul_assoc u,← mul_assoc u (v j / u),Nat.mul_div_cancel' di,
        Nat.mul_div_cancel' dj, mul_add (v i),mul_add (v j), ← mul_assoc (v i),
        ← mul_assoc (v j),Nat.mul_div_cancel' (mult i),Nat.mul_div_cancel' (mult j)]
      unfold u;omega
    have next : z.Coprime (z+1) := by rw [Nat.add_comm z,Nat.coprime_add_self_right];simp
    exact Nat.Coprime.of_dvd (dvd_mul_left _ _) (eq.symm ▸ dvd_mul_left _ _) next
  intro i j h
  rcases lt_or_gt_of_ne (inj.ne h) with h|h
  · exact left i j h
  · exact (left j i h).symm

theorem fourth_moment_interval {D N : ℕ} {v : ι → ℕ} {U : Finset (ι → ℕ)}
    {l : (ι → ℕ) → ℝ} {B : ℝ}
    (inj : Function.Injective v) (mult : ∀ i, v i ∣ D)
    (pair : ∀ i j, v i < v j → v j - v i ∣ v i)
    (hn : 1 ≤ (N:ℝ)) (hx : (N:ℝ) ≤ X) (hδ : 4*δ ≤ 1)
    (hs : ∀ d ∈ U, ((∏ i, d i:ℕ):ℝ) ≤ (N:ℝ)^δ)
    (hl : ∀ d ∈ U, |l d| ≤ B) :
    (∑ n ∈ Icc N ⌊X⌋₊, (presieve P n * weight (fun i => D/v i) U l n)^2) ≤
      2 * X * B^4 * (1 + Real.log X)^(15*Fintype.card ι) :=
  fourth_moment_15K (fun n _ _ => divisible_separation inj mult pair n)
    (hn.trans hx) ((support_four hn hδ).trans hx)
    (fun d h => Nat.cast_le.mpr (Nat.le_floor (hs d h))) hl
    (fun _ h => (Nat.cast_le.mpr (mem_Icc.mp h).2).trans
      (Nat.floor_le (zero_le_one.trans (hn.trans hx))))

end
end Erdos287.Scheme14FourthMoment
