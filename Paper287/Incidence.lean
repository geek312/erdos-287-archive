import Paper287.Radius
import Paper287.Isolation

/-! Only counts of simultaneous prime-power multiples are required to
supply both width and high-frequency control. -/

namespace Paper287.Incidence

open Finset Filter Topology Real Paper287.Completion Paper287.Rounded

/-- Parameters in Lemma 3.3. E accounts for excluded candidates and t is a
divisor bound. The second size test is used for the mass of the reservoir. -/
def Counts (L M Y : ℕ) (R : Finset ℕ) (κ : ℝ) : Prop :=
  ∃ (D : ℝ) (t K : ℕ) (E T : Finset ℕ), 0 < D ∧ 0 < t ∧
    (∀ m ∈ T, 0 < m ∧ m ≤ L) ∧
    (∀ m ∈ T, ∀ q : ℕ, q.Prime → Odd q → q ≤ Y →
      K ≤ (candidates (R ∪ E) D (oddLcm Y) m q).card) ∧
    (∀ n ∈ R ∪ E, n ≠ 0 ∧ n.divisors.card ≤ t) ∧
    (E.card + 16 * D ^ 2 * (log (oddLcm Y) / (4 * κ))) * t ≤ (T.card : ℝ) * K ∧
    (E.card + √(M : ℝ) * log M) * t ≤ (T.card : ℝ) * K

variable {L M Y : ℕ} {R : Finset ℕ} {κ : ℝ}

theorem high (h : Counts L M Y R κ) :
    SmoothHit.High L (oddLcm Y) R κ := by
  obtain ⟨D,t,K,E,T,hD,ht,hT,hs,hd,hsize,_⟩ := h
  exact SmoothHit.high_of_supply hD ht hT hs hd hsize

/-- Fixing just q=3 and double-counting suffices for the width. -/
theorem cardinal (hY : 3 ≤ Y) (h : Counts L M Y R κ) :
    √(M : ℝ) * log M ≤ R.card := by
  obtain ⟨D,t,K,E,T,_,ht,_,hs,hd,_,hsize⟩ := h
  have lower (m : ℕ) (hm : m ∈ T) : K ≤ ((R ∪ E).filter (m ∣ ·)).card := by
    refine (hs m hm 3 (by decide) (by decide) hY).trans (card_le_card ?_)
    intro n hn
    obtain ⟨hu,_,hdiv,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hu,hdiv⟩
  have bound : T.card * K ≤ (R.card + E.card) * t := by
    calc
      _ = ∑ _m ∈ T, K := by simp
      _ ≤ ∑ m ∈ T, ((R ∪ E).filter (m ∣ ·)).card := sum_le_sum lower
      _ = ∑ n ∈ R ∪ E, (T.filter (· ∣ n)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun m n : ℕ => m ∣ n)
      _ ≤ ∑ _n ∈ R ∪ E, t := by
        refine sum_le_sum fun n hn => (card_le_card ?_).trans (hd n hn).2
        exact fun m hm => Nat.mem_divisors.mpr ⟨(mem_filter.mp hm).2,(hd n hn).1⟩
      _ ≤ _ := by simpa using Nat.mul_le_mul_right t (card_union_le R E)
  have hb : (T.card : ℝ)*K ≤ ((R.card : ℝ) + E.card) * t := by exact_mod_cast bound
  have le := le_of_mul_le_mul_right (hsize.trans hb) (by positivity : (0:ℝ) < t)
  linarith

theorem width (hM : 1 < M) (hY : 3 ≤ Y) (hR : R ⊆ Ioc L M)
    (h : Counts L M Y R κ) : log M ^ 2 ≤ (M : ℝ) * (Layers.mass R : ℝ)^2 := by
  have hm : 0 < (M : ℝ) := by positivity
  have h0 := log_pos (show (1:ℝ) < M by exact_mod_cast hM)
  have hc := (div_le_iff₀ hm).mp (Isolation.from_mass hR)
  have hb := (cardinal hY h).trans hc
  have hv := pow_le_pow_left₀ (show 0 ≤ √(M : ℝ) * log M by positivity) hb 2
  rw [mul_pow,sq_sqrt hm.le,mul_pow] at hv
  apply le_of_mul_le_mul_left _ hm
  convert hv using 1
  ring

theorem wide {ρ : ℝ} (R : ℕ → Finset ℕ)
    (hY : ∀ᶠ M in atTop, 3 ≤ paperY M)
    (hR : ∀ᶠ M in atTop, R M ⊆ Ioc (lower ρ M) M)
    (counts : ∀ᶠ M in atTop, Counts (lower ρ M) M (paperY M) (R M) κ) :
    Tendsto (fun M : ℕ => (M : ℝ)*(Layers.mass (R M) : ℝ)^2) atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop_mono' atTop ?_ hl
  filter_upwards [eventually_gt_atTop 1,hY,hR,counts,hl.eventually (eventually_ge_atTop 1)] with M hm hy hr hs h
  change 1 ≤ log M at h
  exact le_trans (by change log M ≤ log M ^ 2; nlinarith) (width hm hy hr hs)

end Paper287.Incidence
