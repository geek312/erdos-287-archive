import Erdos287.Scheme12WellFactorableCollapse
import Erdos287.Scheme11EulerTail

/-! The scalar cost of retaining each sieving prime with a contracted
weight, separated from all distribution and factorability estimates. -/
namespace Erdos287.Scheme12RosserCost
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned
  Scheme12WellFactorableCollapse Scheme11Euler
open scoped Classical
noncomputable section

variable {W d K T : ℕ}

def Vr (K P T : ℕ) : ℝ :=
  ∏ p : PrimeIndex T P, (1 - retain K p.val / ((p.val:ℝ)-1))

private theorem large (hW : W ≠ 0) (_hk : 2 ≤ K) (hd : 2*K ≤ d)
    (p : PrimeIndex T (preMod W (d+1))) : K < p.val := by
  obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
  by_contra! hn
  exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm

def V (P T : ℕ) : ℝ :=
  ∏ p : PrimeIndex T P, (1 - 1 / ((p.val:ℝ)-1))

def charge (K p : ℕ) : ℝ :=
  1 + ((K:ℝ)-2)/(((p:ℝ)-1)*(p-2:ℝ))

theorem local_ratio {p : ℕ} (hk : 2 ≤ K) (hp : K < p) :
    (1 - retain K p / ((p:ℝ)-1)) / (1 - 1 / ((p:ℝ)-1)) = charge K p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have he : 1 - 1 / ((p:ℝ)-1) = ((p:ℝ)-2)/(p-1:ℝ) := by field_simp; ring
  rw [he,retain,if_pos ⟨hk,hp⟩,charge]
  field_simp
  ring

theorem charge_bounds {p : ℕ} (hk : 2 ≤ K) (hp : K < p) :
    1 ≤ charge K p ∧ charge K p ≤ 1 + 2*(K:ℝ)/((p:ℝ)-1)^2 := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  unfold charge
  refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hk') (by positivity)),?_⟩
  apply add_le_add_right
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (sub_nonneg.mpr h)]

theorem volume_pos (T : ℕ) (hW : W ≠ 0) (hd : 0 < d) :
    0 < V (preMod W (d+1)) T := by
  apply prod_pos
  intro p _
  have hp : 3 ≤ p.val := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  have ht : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (p.val:ℝ)-1)).mpr (by linarith))

theorem volume_ratio (T : ℕ) (hW : W ≠ 0) (hk : 2 ≤ K) (hd : 2*K ≤ d) :
    Vr K (preMod W (d+1)) T / V (preMod W (d+1)) T =
      ∏ p : PrimeIndex T (preMod W (d+1)), charge K p.val := by
  rw [Vr,V,← prod_div_distrib]
  exact prod_congr rfl fun p _ => local_ratio hk (large hW hk hd p)

theorem volume_cost (T : ℕ) (hW : W ≠ 0) (hk : 2 ≤ K) (hd : 2*K ≤ d) :
    let P := preMod W (d+1)
    1 ≤ Vr K P T / V P T ∧ |Vr K P T / V P T - 1| ≤ 4*(K:ℝ)/d := by
  dsimp only
  rw [volume_ratio T hW hk hd]
  have hb (p : PrimeIndex T (preMod W (d+1))) := charge_bounds hk (large hW hk hd p)
  have hlo : 1 ≤ ∏ p : PrimeIndex T (preMod W (d+1)), charge K p.val := by
    simpa only [prod_const_one] using
      (prod_le_prod (s:=univ) (fun _ _ => zero_le_one) (fun p _ => (hb p).1))
  refine ⟨hlo,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  have ht := sieve_euler_tail (T:=T) hW (by omega : 0 < d)
    (by positivity : (0:ℝ) ≤ 2*K) (by exact_mod_cast hd)
  refine (sub_le_sub_right ?_ 1).trans (ht.trans_eq (by ring))
  exact prod_le_prod (fun p _ => zero_le_one.trans (hb p).1) (fun p _ => (hb p).2)

end
end Erdos287.Scheme12RosserCost

