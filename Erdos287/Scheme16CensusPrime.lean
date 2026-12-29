import Erdos287.Scheme16CensusDefs

/-! Reciprocal weights for the interval of large prime divisors. -/
namespace Erdos287.Scheme16Census
open Filter Finset Real Scheme15Band
noncomputable section
set_option maxHeartbeats 1200000

def P (M : ℕ) (Y : ℝ) := Scheme15Neighbor.ps M \ Scheme15Neighbor.ps Y
def weight (M : ℕ) (Y : ℝ) := ∑ p ∈ P M Y, (1:ℝ)/p

variable {M p n : ℕ} {Y T : ℝ}

theorem P_iff (hy : 0≤Y) : p ∈ P M Y ↔ p.Prime ∧ Y < p ∧ p≤M := by
  constructor
  · intro h
    obtain ⟨j,bad⟩ := mem_sdiff.mp h
    obtain ⟨k,pr⟩ := mem_filter.mp j
    refine ⟨pr,lt_of_not_ge (fun z => bad (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨pr.pos,Nat.le_floor z⟩,pr⟩)),?_⟩
    simpa using (mem_Ioc.mp k).2
  · rintro ⟨pr,l,g⟩
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,by simpa using g⟩,pr⟩,?_⟩
    intro bad
    exact ((Nat.floor_lt hy).mpr l).not_ge (mem_Ioc.mp (mem_filter.mp bad).1).2

theorem four_log : log 4 ≤ 2 := by
  rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt_d9]

theorem P_count (mp : 1 < (M:ℝ)) (y : √(M:ℝ) ≤ Y) :
    ((P M Y).card:ℝ) ≤ 4*M/log M := by
  have p0 := zero_lt_one.trans mp
  have sp := sqrt_pos.mpr p0
  have ypos := (sp.trans_le y).le
  have ub := Chebyshev.theta_le_log4_mul_x p0.le
  have b : (∑ p ∈ P M Y, log p) ≤ Chebyshev.theta M := by
    rw [Chebyshev.theta_eq_sum_Icc]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨pr,_,h⟩ := (P_iff ypos).mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, by simpa using h⟩,pr⟩
    · intro p hp _
      exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  rw [le_div_iff₀ (log_pos mp)]
  calc
    _ = ∑ _p ∈ P M Y, log M := by simp
    _ ≤ ∑ p ∈ P M Y, 2*log p := by
      refine sum_le_sum fun p h => ?_
      have l := log_le_log sp (y.trans ((P_iff ypos).mp h).2.1.le)
      rw [log_sqrt p0.le] at l
      linarith only [l]
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [b,ub,mul_le_mul_of_nonneg_right four_log p0.le]

theorem freq_estimate (mp : 1 < (M:ℝ)) (sq : 2 ≤ √(M:ℝ)) (y : √(M:ℝ) ≤ Y)
    (ym : Y ≤ M) :
    |weight M Y - (log (log M) - log (log Y))| ≤ 30/log M := by
  have lp := log_pos mp
  have pos := zero_lt_one.trans mp
  have yl := sq.trans y
  have ml := yl.trans ym
  have yp := log_pos (show 1<Y by linarith)
  have hy := log_le_log (sqrt_pos.mpr pos) y
  rw [log_sqrt pos.le] at hy
  have eb : log 4 + 6 + Mertens.E₁ ≤ 10 := by
    linarith [Mertens.E₁.le,four_log,log_two_lt_d9]
  have b := Mertens.E₂p.abs_le ml
  have c := Mertens.E₂p.abs_le yl
  have d : |Mertens.E₂p Y| ≤ 20/log M := c.trans (by
    rw [div_le_div_iff₀ yp lp]
    linarith only [hy,mul_le_mul_of_nonneg_right eb lp.le])
  have e : |Mertens.E₂p M| ≤ 10/log M := b.trans (div_le_div_of_nonneg_right eb lp.le)
  have sub : Scheme15Neighbor.ps Y ⊆ Scheme15Neighbor.ps M :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono ym))
  rw [weight,P,sum_sdiff_eq_sub sub, Scheme15Neighbor.ps,Scheme15Neighbor.ps,
    Mertens.sum_prime_div_eq,Mertens.sum_prime_div_eq]
  rw [show log (log M)+Mertens.M+Mertens.E₂p M -
           (log (log Y)+Mertens.M+Mertens.E₂p Y) -
           (log (log M)-log (log Y)) = Mertens.E₂p M - Mertens.E₂p Y by ring]
  exact (abs_sub _ _).trans ((add_le_add e d).trans_eq (by ring))

end
end Erdos287.Scheme16Census
