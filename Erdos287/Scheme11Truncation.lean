import Erdos287.Scheme9PropagationPaths
import Erdos287GapTheory.GrowingCap

/-! A logarithmic truncation where the entire exceptional list is empty. -/
namespace Erdos287.Scheme11Truncation
open Finset Filter Real Scheme9Paths Scheme4
open scoped Topology
noncomputable section

private theorem lcmUpTo_eq (C : ℕ) : lcmUpTo C = Nat.lcmUpto C := by
  induction C with
  | zero => simp [lcmUpTo, Nat.lcmUpto]
  | succ C ih =>
    have hs : Finset.Icc 1 (C+1) = insert (C+1) (Finset.Icc 1 C) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    change (List.range (C+1)).foldl _ 1 = _
    rw [List.range_succ, List.foldl_append]
    change Nat.lcm (lcmUpTo C) (C+1) = _
    rw [ih]
    change Nat.lcm (Nat.lcmUpto C) (C+1) = (Finset.Icc 1 (C+1)).lcm id
    rw [hs, Finset.lcm_insert]
    exact Nat.lcm_comm _ _


theorem entropy_empty {M t : ℕ} (hm : 0 < M) (ht : 0 < t) (h : 4*(t:ℝ) ≤ log M) :
    entropyList M t = ∅ := by
  have cap : (t+1)*BThreshold t < M := by
    simpa only [BThreshold,lcmUpTo_eq,Erdos287GapTheory.B] using
      Erdos287GapTheory.growing_cap hm h
  ext p
  simp only [notMem_empty,iff_false]
  intro hp
  obtain ⟨S,s,hs⟩ := mem_biUnion.mp hp
  obtain ⟨ne,hS⟩ := mem_erase.mp s
  have sub := mem_powerset.mp hS
  obtain ⟨pr,large⟩ := mem_filter.mp hs
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp pr
  let r : ℚ := ∑ j ∈ S, (1 : ℚ) / j
  have clear : (lcmUpTo t : ℚ) * r = cofactorNumerator t S := by
    unfold r cofactorNumerator
    rw [mul_sum,Nat.cast_sum]
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨l,u⟩ := mem_Icc.mp (sub hj)
    obtain ⟨dvd,_⟩ := dvd_lcmUpTo l u
    rw [Nat.cast_div dvd (by exact_mod_cast (show j ≠ 0 by omega)),mul_one_div]
  have eq : (lcmUpTo t : ℤ) * r.num = (cofactorNumerator t S : ℤ) * (r.den : ℤ) := by
    have e : (lcmUpTo t : ℚ) * r.num = (cofactorNumerator t S : ℚ) * r.den := by
      rw [← clear, mul_assoc, ← Rat.num_div_den r]
      simp
    exact_mod_cast e
  have ab := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at ab
  have dd : p ∣ cofactorNumerator t S * r.den := ab ▸ dvd_mul_of_dvd_right hd _
  have no : ¬p ∣ r.den := fun d => pp.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd hd d)
  have t1 := cofactorNumerator_bounds (nonempty_iff_ne_empty.mpr ne) sub
  have pc := (Nat.le_of_dvd t1.1 ((pp.dvd_mul.mp dd).resolve_right no)).trans t1.2
  have lm := (Nat.div_lt_iff_lt_mul ht).mp large
  exact cap.not_ge (lm.le.trans ((Nat.mul_le_mul_right t pc).trans
    (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_succ t))))

def trunc (M : ℕ) := ⌊log (M:ℝ)/20⌋₊
def rate (M : ℕ) := log (log M) / log M

theorem scales (N : ℕ) : ∀ᶠ M : ℕ in atTop,
    0 < trunc M ∧ N*trunc M ≤ M ∧ (3*trunc M)^2 < M ∧
    entropyList M (3*trunc M) = ∅ ∧
    0 < rate M ∧ rate M ≤ 1/100 ∧ 1000 ≤ (M:ℝ)*rate M ∧
    (53:ℝ) * log (log M) ≤ 54 * log (trunc M + 1:ℝ) := by
  have mt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lt := tendsto_log_atTop.comp mt
  have ll := tendsto_log_atTop.comp lt
  have q : Tendsto (fun n : ℕ => rate n) atTop (𝓝 0) := by
    simpa [Function.comp_def,rate] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp lt
  have v : Tendsto (fun n : ℕ => log (n:ℝ)^2 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp mt
  filter_upwards [eventually_gt_atTop 0,lt.eventually_ge_atTop 20,
    lt.eventually_ge_atTop (N:ℝ), ll.eventually_ge_atTop 1100,
    q.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    v.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with M hm t n y u z
  change 20 ≤ log (M:ℝ) at t
  change (N:ℝ) ≤ log M at n
  change 1100 ≤ log (log M) at y
  have hpos : (0:ℝ) < M := by exact_mod_cast hm
  have lpos : 0 < log (M:ℝ) := by linarith
  have sqM : log (M:ℝ)^2 < M := by
    simpa using (div_lt_iff₀ hpos).mp (show log (M:ℝ)^2 / M < 1 from z)
  have tl : (trunc M : ℝ) ≤ log M/20 := Nat.floor_le (by positivity)
  have tu : log M/20 < (trunc M:ℝ)+1 := Nat.lt_floor_add_one _
  have tc : 0 < trunc M := Nat.floor_pos.mpr (by linarith)
  have ub : 4*((3*trunc M:ℕ):ℝ) ≤ log M := by push_cast; linarith
  refine ⟨tc,?_,?_,entropy_empty hm (by omega) ub,
    div_pos (by linarith) lpos,le_of_lt u,?_,?_⟩
  · have e : (N:ℝ)*trunc M ≤ (M:ℝ) :=
      (mul_le_mul n (show (trunc M:ℝ) ≤ log M by linarith) (by positivity) lpos.le).trans
        (by rw [← sq]; exact sqM.le)
    exact_mod_cast e
  · have e := (pow_le_pow_left₀ (by positivity)
      (show (3:ℝ)*trunc M ≤ log M by linarith) 2).trans_lt sqM
    exact_mod_cast e
  · unfold rate
    rw [← mul_div_assoc,le_div_iff₀ lpos]
    exact (mul_comm _ _).le.trans (mul_le_mul ((log_le_sub_one_of_pos hpos).trans
      (by linarith : (M:ℝ)-1 ≤ M)) (by linarith only [y]) (by norm_num) hpos.le)
  · have a := log_le_log (by positivity) tu.le
    rw [log_div lpos.ne' (by norm_num)] at a
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20)]

end
end Erdos287.Scheme11Truncation
