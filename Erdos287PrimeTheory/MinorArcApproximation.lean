import Erdos287PrimeTheory.ShiftedPairVariance
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Dirichlet approximation off the rational major arcs on the circle. -/

open Filter Finset AddCircle
open scoped Topology
namespace Erdos287PrimeTheory.ShiftedPairVariance

/-- The Dirichlet rational for a representative in the fundamental interval
has its numerator between zero and its denominator. Thus the same fraction
also occurs among the centers in the definition of the major arcs. -/
private theorem dirichlet_unit_interval {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    {D : ℕ} (hD : 0 < D) :
    ∃ a q : ℕ, 0 < q ∧ q ≤ D ∧ a.Coprime q ∧ a ≤ q ∧
      |α - (a:ℝ)/q| ≤ 1/(((D:ℝ)+1)*q) := by
  obtain ⟨r,herr,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hD
  rw [Rat.cast_def] at herr
  have hq : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hscale : |α*r.den-r.num| < 1 := by
    have he : |α-(r.num:ℝ)/r.den| < 1/(r.den:ℝ) :=
      herr.trans_lt (div_lt_div_of_pos_left zero_lt_one hq (by nlinarith))
    calc
      _ = |(α - (r.num:ℝ)/r.den) * r.den| := by
        rw [sub_mul, div_mul_cancel₀ _ hq.ne']
      _ < 1 := by rw [abs_mul,abs_of_pos hq]; exact (lt_div_iff₀ hq).mp he
  have lb : 0 ≤ r.num := by
    by_contra! h
    have hh : (r.num:ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    linarith [(abs_lt.mp hscale).2, mul_nonneg hα.1 hq.le]
  have ub : r.num ≤ (r.den:ℤ) := by
    by_contra! h
    have hh : (r.den:ℝ)+1 ≤ r.num := by
      exact_mod_cast (show (r.den:ℤ)+1 ≤ r.num by omega)
    linarith [(abs_lt.mp hscale).1, mul_lt_mul_of_pos_right hα.2 hq]
  have ha : (r.num.natAbs:ℤ) = r.num := (Int.natCast_natAbs _).trans (abs_of_nonneg lb)
  refine ⟨r.num.natAbs,r.den,r.pos,hd,r.reduced,?_,?_⟩
  · exact_mod_cast (ha.trans_le ub)
  · have hc := congrArg (fun z : ℤ => (z : ℝ)) ha
    change ((r.num.natAbs : ℤ) : ℝ) = (r.num : ℝ) at hc
    rw [Int.cast_natCast] at hc
    simpa only [hc] using herr

/-- A minor-arc representative has a reduced approximation in the
intermediate denominator range used by the exponential-sum estimate. -/
theorem minor_arc_approximation (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Circle₁, x ∉ majorArcs N (K+2) →
      ∃ (α : ℝ) (a : ℤ) (q : ℕ), (α : Circle₁) = x ∧
        0 < q ∧ a.natAbs.Coprime q ∧
        (Real.log N)^K ≤ q ∧ (q:ℝ) ≤ N/(Real.log N)^K ∧
        |α - (a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := hn.eventually ((Real.isLittleO_pow_log_id_atTop (n:=K)).bound (by norm_num : (0:ℝ)<1))
  filter_upwards [hs, (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
      eventually_ge_atTop (1:ℕ)] with N small hL hN
  change 1 ≤ Real.log N at hL
  have Lpos : 0 < Real.log N := by linarith
  have Npos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsize : (Real.log N)^K ≤ (N:ℝ) := by
    simpa [Real.norm_eq_abs,abs_of_pos Lpos,abs_of_pos (pow_pos Lpos K),abs_of_pos Npos] using small
  let D := ⌊(N:ℝ)/(Real.log N)^K⌋₊
  have hD : 0 < D := Nat.floor_pos.mpr ((one_le_div (pow_pos Lpos K)).mpr hsize)
  have hfloor : (D:ℝ) ≤ (N:ℝ)/(Real.log N)^K := Nat.floor_le (by positivity)
  have hnext : (N:ℝ)/(Real.log N)^K < (D:ℝ)+1 := Nat.lt_floor_add_one _
  intro x hx
  obtain ⟨α,hα,heq⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨a,q,hq,qD,hcop,aq,herr⟩ := dirichlet_unit_interval hα hD
  have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
  have qone : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have rqD : (q:ℝ) ≤ D := by exact_mod_cast qD
  have dp : 0 < (D:ℝ)+1 := by positivity
  have lpow := pow_le_pow_right₀ hL (show K ≤ K+2 by omega)
  have qlarge : (Real.log N)^K ≤ (q:ℝ) := by
    by_contra! qt
    apply hx
    simp only [majorArcs, Set.mem_iUnion]
    refine ⟨q, mem_Icc.mpr ⟨hq,Nat.le_floor (qt.le.trans lpow)⟩,
      a, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,aq⟩,hcop⟩, ?_⟩
    rw [Metric.mem_closedBall, ← heq, dist_eq_norm]
    change ‖((α - (a:ℝ)/q : ℝ) : Circle₁)‖ ≤ _
    calc
      _ ≤ |α-(a:ℝ)/q| := QuotientAddGroup.norm_mk_le_norm
      _ ≤ 1/(((D:ℝ)+1)*q) := herr
      _ ≤ 1/((D:ℝ)+1) := div_le_div_of_nonneg_left zero_le_one dp
        (by simpa using mul_le_mul_of_nonneg_left qone dp.le)
      _ ≤ (Real.log N)^K / N := by
        rw [div_le_div_iff₀ dp Npos, one_mul]
        simpa only [mul_comm] using ((div_lt_iff₀ (pow_pos Lpos K)).mp hnext).le
      _ ≤ (Real.log N)^(K+2) / N := div_le_div_of_nonneg_right lpow Npos.le
  refine ⟨α,(a:ℤ),q,heq,hq,by simpa using hcop,qlarge,rqD.trans hfloor,?_⟩
  push_cast
  apply herr.trans
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) qpos.le

end Erdos287PrimeTheory.ShiftedPairVariance
