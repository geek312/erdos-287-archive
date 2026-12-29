import Erdos287.Scheme18SquareMultiplicity
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune Scheme17Double Scheme17Density
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X J U : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t R S : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ} {b : Tuple}


variable {q u s m W L w n : ℕ} {G : Group} {T : Finset Pair}

theorem weighted_row_common (sys : System B P) (good : GoodRoots B none (some none) P X α V g)
    (sub : T ⊆ tied B P X U V α t J b G)
    (loc : ∀ p ∈ T, LocalRow (B (some none)) G p q u s m W L)
    (fix : ∀ p ∈ T, short G p.1 = n) (qp : 0 < q*s) (wp : 0 < w)
    (rough : ∀ d ∈ n.primeFactors, w < d)
    (share : ∀ p ∈ T, ∃ d ∈ n.primeFactors, d ∣ short G p.2)
    (F : Pair → ℝ) :
    (∑ p ∈ T, F p)^2 ≤
      (n.primeFactors.card * ((L:ℝ)/(q*s*w:ℕ)+1)) *
      energy T (fun p => short G p.2-W) F := by
  apply fiber_cauchy
  by_cases ht : T.Nonempty
  · obtain ⟨p,hp⟩ := ht
    have eq : W + (short G p.1-W) = n :=
      (Nat.add_sub_of_le (loc p hp).2.1.1).trans (fix p hp)
    have set := pair_positions sys good sub loc
    have elem := (mem_product.mp (set (mem_image_of_mem _ hp))).1
    change short G p.1 - W ∈ _ at elem
    rw [←eq] at rough ⊢
    apply common_short qp wp elem rough
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (mem_product.mp (set (mem_image_of_mem _ hz))).2
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      rw [eq,Nat.add_sub_of_le (loc z hz).2.2.1]
      exact share z hz
  · rw [not_nonempty_iff_eq_empty.mp ht,image_empty,card_empty,Nat.cast_zero]
    positivity

abbrev Triple := Σ _ : ℕ, ℕ × ℕ
def tri (D S R : ℕ) : Finset Triple :=
  (Ioc D (2*S)).sigma fun d => band S d ×ˢ Icc 1 (R/d)

def sharedKey (p : Pair) : Triple :=
  let d := p.1.1.1.gcd p.1.1.2
  ⟨d,p.1.1.2,p.1.1.1/d⟩

theorem shared_mass {D Y R C : ℕ} {A : ℝ}
    (dp : 0 < D) (dt : D ≤ 2*Y) (rp : 0 < R) (ap : 0 ≤ A)
    (range : ∀ p ∈ T, p.1.1.2 ∈ Ioc Y (2*Y) ∧ p.1.1.1 ∈ Icc 1 R ∧
      D < p.1.1.1.gcd p.1.1.2)
    (F : Pair → ℝ) (mass : ∀ z ∈ tri D Y R,
      ∑ p ∈ T with sharedKey p = z, |F p| ≤ A*((z.1*z.2.2).divisors.card:ℝ)^C) :
    ∑ p ∈ T, |F p| / p.1.1.1 ≤
      A * (2*Y*(1+Real.log R)^(2^C:ℕ)*(1+Real.log (2*Y:ℕ))^(2^C:ℕ)/D) := by
  have incl : ∀ p ∈ T, sharedKey p ∈ tri D Y R := by
    intro p hp
    obtain ⟨ss,rr,hi⟩ := range p hp
    have sr := mem_Ioc.mp ss
    have rl := mem_Icc.mp rr
    refine mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hi,(Nat.gcd_le_right _
      (Nat.zero_lt_of_lt sr.1)).trans sr.2⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨ss,Nat.gcd_dvd_right _ _⟩,mem_Icc.mpr ⟨?_,Nat.div_le_div_right rl.2⟩⟩⟩
    exact Nat.div_pos (Nat.gcd_le_left _ rl.1) (dp.trans hi)
  have ch : ∑ z ∈ tri D Y R,
      ((z.1*z.2.2).divisors.card:ℝ)^C/(z.1*z.2.2:ℕ) ≤
      2*Y*(1+Real.log R)^(2^C:ℕ)*(1+Real.log (2*Y:ℕ))^(2^C:ℕ)/D := by
    simp only [tri,sum_sigma,sum_product]
    exact weighted_shared_zero C dp dt rp
  apply le_trans _ (mul_le_mul_of_nonneg_left ch ap)
  rw [←sum_fiberwise_of_maps_to incl (fun p => |F p| / p.1.1.1),mul_sum]
  apply sum_le_sum
  intro z hz
  rw [←mul_div_assoc]
  apply le_trans _ (div_le_div_of_nonneg_right (mass z hz) (by positivity))
  rw [sum_div]
  exact sum_le_sum fun p hp => by
    have h : z.1*z.2.2 = p.1.1.1 := by
      rw [←(mem_filter.mp hp).2]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [h]

end
end Erdos287.Scheme18Witness

