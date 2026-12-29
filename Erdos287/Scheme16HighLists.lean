import Erdos287.Scheme16HighSparse

namespace Erdos287.Scheme16High
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Band Scheme15Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {M t a p b T : ℕ}

def topList (M t : ℕ) := row ((M:ℝ)/t) t

/-- Only availability of the sites will be used in this descent. Their
neighbours belong to the original interval, but need not be smooth. -/
theorem high_lists (ha : 2*a ≤ M) : Lists (Icc a M) M (Nat.sqrt M) T (topList M) := by
  intro t lt _ p b hp e
  have tp : 0 < t := (Nat.zero_le _).trans_lt lt
  have tr : 0 < (t:ℝ) := Nat.cast_pos.mpr tp
  have major : (M:ℝ) / t < t := by
    rw [div_lt_iff₀ tr]
    exact_mod_cast Nat.sqrt_lt.mp lt
  constructor
  · intro j hj
    obtain ⟨l,u,_,d⟩ := row_iff.mp hj
    have pos : 0 < j := Nat.cast_pos (α:=ℝ) |>.mp (by
      linarith only [l,div_nonneg (Nat.cast_nonneg M) tr.le])
    have small : j < t := Nat.cast_lt.mp (u.trans major)
    exact ⟨(unit_iff hp e j).mp d,member_lcm pos (by omega)⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  obtain ⟨l,u,ev,_⟩ := row_iff.mp hj
  have low : M < 2*(t*j) := by
    have : (M:ℝ) < 2*((t:ℝ)*j) := by linarith only [(div_lt_iff₀ tr).mp l]
    exact_mod_cast this
  have high : t*j < M := by
    have k := (lt_div_iff₀ tr).mp u
    rw [mul_comm] at k
    exact_mod_cast k
  refine ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_,mem_Icc.mpr ?_,ev,low,high⟩ <;> omega

/-- Dense rows include small prime powers, so the sparse coverage
threshold needs to be uniform only for p > M/t. -/
theorem cover_top : ∀ᶠ M : ℕ in atTop,
    ∀ t : ℕ, 0<t → t ≤ ⌊(M:ℝ)/(2*F₀ M)⌋₊ → ∀ p b : ℕ, p.Prime →
      t = p^(b+1) → Covers p (topList M t) ⌊F₀ M⌋₊ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (fourth_cutoff.and monotone_cutoff)
  have grow := growth.2.2.1.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually_ge_atTop N,grow.eventually_ge_atTop
    (4*16*(budget 16+1):ℕ)] with M mn ml t tp ht p b hp e
  change (N:ℝ) ≤ F₀ M/4 at mn
  change (↑(4*16*(budget 16+1):ℕ):ℝ) ≤ F₀ M/4 at ml
  push_cast at ml
  have big : 1 ≤ F₀ M := by linarith only [ml,Nat.cast_nonneg (α:=ℝ) (budget 16)]
  have fp := zero_lt_one.trans_le big
  have tr := Nat.cast_pos (α:=ℝ) |>.mpr tp
  have bound := (Nat.cast_le.mpr ht).trans
    (Nat.floor_le (show 0 ≤ (M:ℝ)/(2*F₀ M) by positivity))
  have len : 2*F₀ M ≤ (M:ℝ)/t := by
    rw [le_div_iff₀ tr,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp bound
  rcases le_or_gt (p:ℝ) ((M:ℝ)/t) with small|large
  · have room : (4*16*(budget 16+1):ℕ) ≤ (M:ℝ)/t := by
      push_cast
      linarith only [ml,len,fp]
    have cost : budget 16 ≤ ⌊F₀ M⌋₊ := Nat.le_floor (by linarith only [ml,fp])
    intro x
    obtain ⟨S,s,c,eq⟩ := dense_fill hp e small room x
    exact ⟨S,s,c.trans cost,eq⟩
  have pm : p ≤ M := by
    have um : (t:ℝ) ≤ M :=
      bound.trans (div_le_self (Nat.cast_nonneg _) (by linarith only [big]))
    exact (Nat.le_of_dvd tp (show p ∣ t by rw [e];exact dvd_pow_self _ (by omega))).trans
      (Nat.cast_le.mp um)
  have np : N ≤ p := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [mn,len,fp,large])
  obtain ⟨cov,mono⟩ := hN p np
  exact sparse_fill hp e large big len
    (fun W h => cov hp W ((div_le_div_of_nonneg_right (mono M pm) (by norm_num)).trans h))

end
end Erdos287.Scheme16High
