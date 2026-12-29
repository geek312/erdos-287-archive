import Erdos287PrimeTheory.EbadiLocalSupply
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

open TauCeti

/-- Outside arcs of radius R/H about all reduced fractions with denominator ≤ R. -/
def Minor (H : ℕ) (R α : ℝ) : Prop :=
  ∀ r : ℚ, (r.den:ℝ) ≤ R → R/H < |α-r|

theorem approximation {H : ℕ} {R α : ℝ} (rp : 1 ≤ R) (cap : R ≤ H)
    (m : Minor H R α) :
    ∃ (a : ℤ) (q : ℕ), 0 < q ∧ Int.gcd a q = 1 ∧
      |α-a/q| ≤ 1/(q:ℝ)^2 ∧ R ≤ q ∧ (q:ℝ) ≤ H/R := by
  have r₀ : 0 < R := by linarith
  have h₀ : 0 < (H:ℝ) := by linarith
  let n := ⌊(H:ℝ)/R⌋₊
  have np : 0 < n := Nat.floor_pos.mpr ((one_le_div r₀).mpr cap)
  obtain ⟨r,a,b⟩ := Real.exists_rat_abs_sub_le_and_den_le α np
  have q₀ : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have q₁ : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.pos
  have qn : (r.den:ℝ) ≤ n := by exact_mod_cast b
  refine ⟨r.num,r.den,r.pos,?_,?_,?_,qn.trans (Nat.floor_le (by positivity))⟩
  · simpa only [Int.gcd,Int.natAbs_natCast] using r.reduced
  · rw [Rat.cast_def] at a
    exact a.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  · by_contra! z
    have hi : (H:ℝ)/R < n+1 := Nat.lt_floor_add_one _
    have e : R/H < 1/(((n:ℝ)+1)*r.den) := (m r z.le).trans_le a
    rw [div_lt_div_iff₀ h₀ (by positivity)] at e
    rw [div_lt_iff₀ r₀] at hi
    nlinarith [mul_le_mul_of_nonneg_left q₁ (show 0 ≤ R*((n:ℝ)+1) by positivity)]

def divisorBlock (D u v : ℕ) (w : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ d ∈ Icc 1 D, w d • ∑ k ∈ Ioc (u/d) (v/d), expTwoPiI (k*(d*α))

theorem block_length {H u v d : ℕ} (p : 0 < d) (b : d ≤ H) (c : v ≤ u+3*H) :
    ((v/d-u/d : ℕ) : ℝ) ≤ 4*H/(d:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  have a := Nat.div_mul_le_self v d
  have e := Nat.lt_div_mul_add (a:=u) p
  have z : (v/d-u/d)*d ≤ 4*H := by rw [Nat.sub_mul];omega
  exact_mod_cast z

theorem approx_bound {D H u v q : ℕ} {α : ℝ} {a : ℤ} (hq : 0 < q)
    (hcop : Int.gcd a q = 1) (hα : |α-a/q| ≤ 1/(q:ℝ)^2)
    (dH : D ≤ H) (uv : v ≤ u+3*H) (w : ℕ → ℝ) (hw : ∀ d ∈ Icc 1 D, |w d| ≤ 1) :
    ‖divisorBlock D u v w α‖ ≤ 16*(4*(H:ℝ)/q+D+q)*log (2*(D:ℝ)*q) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
    (sum_min_inv_distInt_le hq hcop hα D (by positivity : 0 ≤ 4*(H:ℝ))))
  intro d hd
  obtain ⟨p,b⟩ := mem_Icc.mp hd
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw d hd)).trans
    (norm_sum_Ioc_expTwoPiI_le_ite_min_inv_distInt (block_length p (b.trans dH) uv) _)

theorem minor_bound {D H N u v : ℕ} {R α : ℝ} (dp : 1 ≤ D) (rp : 1 ≤ R)
    (dR : (D:ℝ) ≤ H/R) (hN : H ≤ N) (n₂ : 2 ≤ N)
    (uv : v ≤ u+3*H) (w : ℕ → ℝ) (hw : ∀ d ∈ Icc 1 D, |w d| ≤ 1) (m : Minor H R α) :
    ‖divisorBlock D u v w α‖ ≤ 288*((H:ℝ)/R)*log N := by
  have r₀ : 0 < R := by linarith
  have d₁ : 1 ≤ (D:ℝ) := by exact_mod_cast dp
  have h : (H:ℝ) ≤ N := by exact_mod_cast hN
  have n : 2 ≤ (N:ℝ) := by exact_mod_cast n₂
  have f : (H:ℝ)/R ≤ H := div_le_self (by positivity) rp
  obtain ⟨a,q,p,c,z,l,u'⟩ := approximation rp ((one_le_div r₀).mp (d₁.trans dR)) m
  refine (approx_bound p c z (by exact_mod_cast dR.trans f) uv w hw).trans ?_
  have E : 4*(H:ℝ)/q+D+q ≤ 6*((H:ℝ)/R) := by
    linarith [div_le_div_of_nonneg_left (show 0 ≤ 4*(H:ℝ) by positivity) r₀ l,
      mul_div_assoc (4:ℝ) H R]
  have G : log (2*(D:ℝ)*q) ≤ 3*log N := by
    have y : 2*(D:ℝ)*q ≤ (N:ℝ)^3 := by
      rw [pow_succ,sq]
      exact mul_le_mul (mul_le_mul n (by linarith) (by positivity) (by positivity))
        (by linarith) (by positivity) (by positivity)
    simpa using log_le_log (by positivity) y
  have lp := log_nonneg (show 1 ≤ 2*(D:ℝ)*q by
    have : 1 ≤ (q:ℝ) := by exact_mod_cast p
    nlinarith)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ) ≤ 16)) G lp
    (by positivity)).trans_eq (by ring)

end
end Erdos287PrimeTheory.EbadiLocal

