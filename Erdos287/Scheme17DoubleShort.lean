import Erdos287.Scheme17DoubleCore
import Erdos287.Scheme17PruneRough

/-! Diagonal and common rough primes at fixed long variable.
Short entries are counted once, independent of the number of witnesses r. -/
namespace Erdos287.Scheme17Double
open Finset Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {q s A b m W V i j w : ℕ}

def positions (q s A b m W V : ℕ) :=
  (range V).filter fun i => ∃ r, Row q s A b r m (W+i)

theorem base_short (hi : i ∈ positions q s A b m W V)
    (hj : j ∈ positions q s A b m W V) : W+i ≡ W+j [MOD q*s] := by
  obtain ⟨r,h⟩ := (mem_filter.mp hi).2
  obtain ⟨u,g⟩ := (mem_filter.mp hj).2
  simpa only [mul_one] using h.short g (one_dvd r) (one_dvd u)

theorem position_bound (qp : 0 < q*s) (room : q*s ≤ V) :
    ((positions q s A b m W V).card:ℝ) ≤ 2*V/(q*s:ℕ) := by
  refine class_bound qp room (filter_subset _ _) ?_
  intro i hi j hj
  exact Nat.ModEq.add_left_cancel' W (base_short hi hj)

theorem short_diagonal (qp : 0 < q*s) (room : q*s ≤ V) :
    (((positions q s A b m W V ×ˢ positions q s A b m W V).filter
      fun x => x.1 = x.2).card:ℝ) ≤ 2*V/(q*s:ℕ) := by
  rw [repeated_short_entry]
  exact position_bound qp room

theorem common_short (qp : 0 < q*s) (wp : 0 < w)
    (hi : i ∈ positions q s A b m W V)
    (rough : ∀ p ∈ (W+i).primeFactors, w < p)
    {T : Finset ℕ} (sub : T ⊆ positions q s A b m W V)
    (shared : ∀ j ∈ T, ∃ p ∈ (W+i).primeFactors, p ∣ W+j) :
    (T.card:ℝ) ≤ (W+i).primeFactors.card * ((V:ℝ)/(q*s*w:ℕ)+1) := by
  have key : T ⊆ (W+i).primeFactors.biUnion (fun p => hits V (q*s*p) (-(i:ℤ)) 1) := by
    intro j hj
    obtain ⟨p,hp,pj⟩ := shared j hj
    have pi := (Nat.mem_primeFactors.mp hp).2.1
    obtain ⟨r,h⟩ := (mem_filter.mp hi).2
    have cp : (q*s).Coprime p :=
      (h.units.2.of_dvd_left (dvd_mul_right _ _)).of_dvd_right pi
    have modp : W+i ≡ W+j [MOD p] := by
      show (W+i)%p = (W+j)%p
      rw [Nat.mod_eq_zero_of_dvd pi,Nat.mod_eq_zero_of_dvd pj]
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨base_short hi (sub hj),modp⟩
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨(mem_filter.mp (sub hj)).1,?_⟩⟩
    rw [← Int.natCast_dvd,one_mul,add_comm,← sub_eq_add_neg]
    exact (Nat.ModEq.add_left_cancel' W eq).dvd
  apply (Nat.cast_le.mpr ((card_le_card key).trans card_biUnion_le)).trans
  rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p hp
  have pos := Nat.mul_pos qp (wp.trans (rough p hp))
  exact (hits_le pos (by simp)).trans
    (add_le_add_left (div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr (Nat.mul_pos qp wp)) (Nat.cast_le.mpr
        (Nat.mul_le_mul_left _ (rough p hp).le))) _)

/-- Off the diagonal only primes with q*s*p < V can occur. Consequently
the endpoint term disappears even if the entries also have small factors. -/
theorem off_short (qp : 0 < q*s) (wp : 1 < w) (Wp : 0 < W)
    (hi : i ∈ positions q s A b m W V)
    {T : Finset ℕ} (sub : T ⊆ positions q s A b m W V)
    (dis : i ∉ T)
    (shared : ∀ j ∈ T, ∃ p ∈ (W+i).primeFactors, w < p ∧ p ∣ W+j) :
    (T.card:ℝ) ≤ (Real.log (↑(W+V):ℝ)/Real.log w) * (2*V/(q*s*w:ℕ)) := by
  let P := (W+i).primeFactors.filter (fun p => w < p ∧ q*s*p ≤ V)
  have il := mem_range.mp (mem_filter.mp hi).1
  have key : T ⊆ P.biUnion (fun p => shortSet W V (W+i) (q*s*p)) := by
    intro j hj
    obtain ⟨p,hp,pl,pj⟩ := shared j hj
    have pi := (Nat.mem_primeFactors.mp hp).2.1
    obtain ⟨r,h⟩ := (mem_filter.mp hi).2
    have cp : (q*s).Coprime p :=
      (h.units.2.of_dvd_left (dvd_mul_right _ _)).of_dvd_right pi
    have modp : W+i ≡ W+j [MOD p] := by
      show (W+i)%p = (W+j)%p
      rw [Nat.mod_eq_zero_of_dvd pi,Nat.mod_eq_zero_of_dvd pj]
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨base_short hi (sub hj),modp⟩
    have jl := (mem_filter.mp (sub hj)).1
    have dv : q*s*p ≤ V := by
      by_contra! large
      have id := (Nat.ModEq.add_left_cancel' W eq).eq_of_lt_of_lt (il.trans large)
        ((mem_range.mp jl).trans large)
      exact dis (id.symm ▸ hj)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,pl,dv⟩,mem_filter.mpr ⟨jl,eq⟩⟩
  have prod : w^P.card ≤ W+V := calc
    _ = ∏ _p ∈ P, w := (prod_const w).symm
    _ ≤ ∏ p ∈ P, p := prod_le_prod' fun p hp => (mem_filter.mp hp).2.1.le
    _ ≤ W+i := Nat.le_of_dvd (by positivity)
      ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))
    _ ≤ W+V := Nat.add_le_add_left il.le _
  have cnt : (P.card:ℝ) ≤ Real.log (↑(W+V):ℝ)/Real.log w := by
    apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast wp))).mpr
    rw [←Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast prod)
  apply (Nat.cast_le.mpr ((card_le_card key).trans card_biUnion_le)).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cnt (by positivity))
  rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨pl,dv⟩ := (mem_filter.mp hp).2
  have hw : 0 < w := by omega
  exact (short_bound (Nat.mul_pos qp (hw.trans pl)) dv).trans
    (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.mul_pos qp hw))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ pl.le)))

theorem off_short_all (qp : 0 < q*s) (room : q*s ≤ V) (wp : 1 < w) (Wp : 0 < W)
    (T : ℕ → Finset ℕ)
    (sub : ∀ i ∈ positions q s A b m W V, T i ⊆ positions q s A b m W V)
    (dis : ∀ i ∈ positions q s A b m W V, i ∉ T i)
    (shared : ∀ i ∈ positions q s A b m W V, ∀ j ∈ T i,
      ∃ p ∈ (W+i).primeFactors, w < p ∧ p ∣ W+j) :
    (∑ i ∈ positions q s A b m W V, ((T i).card:ℝ)) ≤
      2*V/(q*s:ℕ) * (Real.log (↑(W+V):ℝ)/Real.log w * (2*V/(q*s*w:ℕ))) := by
  apply (sum_le_sum fun i hi => off_short qp wp Wp hi (sub i hi) (dis i hi) (shared i hi)).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right (position_bound qp room)
  have pos : 0 < Real.log w := Real.log_pos (by exact_mod_cast wp)
  have h : 0 ≤ Real.log (↑(W+V):ℝ) := Real.log_nonneg (by exact_mod_cast show 1 ≤ W+V by omega)
  positivity

end
end Erdos287.Scheme17Double
