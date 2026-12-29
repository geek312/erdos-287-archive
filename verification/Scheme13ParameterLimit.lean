import verification.Scheme13FlexibleSupply
import verification.Scheme13FlexibleGeometry

/-! The dimension can depend on the two levels. It never depends on X. -/
namespace Erdos287.Scheme13ParameterLimit
open Filter Topology Real Scheme13EndpointAssumption Scheme13FlexibleSupply
open Scheme13FlexibleGeometry Scheme13RootControl
noncomputable section
set_option maxHeartbeats 1500000

variable {G d m : ℕ} {θ α c U : ℝ}

def Critical := 2/(1+exp 1)

/-- Only arbitrarily large multiples of each fixed group count are needed. -/
def Family (θ α : ℝ) : Prop :=
  ∀ G : ℕ, 2 ≤ G → ∃ᶠ m in atTop, Distribution (G*m) θ α

theorem counts (hp : 0 < θ) (hu : θ ≤ 1) (h : 2/θ < U) :
    ∃ G d : ℕ, 0 < d ∧ 2*d ≤ G ∧ 2*(d:ℝ) < G*θ ∧ (G:ℝ) < U*d := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/(U-2/θ))
  have pos := sub_pos.mpr h
  have dp : 0 < (d:ℝ) := lt_trans (by positivity) hd
  let G := ⌊2/θ*d⌋₊+1
  have lo : 2/θ*d < (G:ℝ) := by simpa [G] using Nat.lt_floor_add_one (2/θ*d)
  have hi : (G:ℝ) ≤ 2/θ*d+1 := by
    simpa [G] using add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 2/θ*d)) 1
  have l : 2*(d:ℝ) < G*θ := by
    rw [div_mul_eq_mul_div] at lo
    exact (div_lt_iff₀ hp).mp lo
  refine ⟨G,d,by exact_mod_cast dp,?_,l,?_⟩
  · have v := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) G) hu
    exact_mod_cast (l.le.trans v)
  · linarith only [hi,(div_lt_iff₀ pos).mp hd]

theorem at_counts (hd : 0 < d) (hg : 2*d ≤ G)
    (h : (G:ℝ) < (1+exp 1)*d) (ht : 2*(d:ℝ) < G*θ)
    (hu : θ ≤ 1) (hp : 0 < α) (ha : α ≤ 1) :
    ∀ᶠ m in atTop, Distribution (G*m) θ α →
      {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  filter_upwards [eventual_supply hd hg ht hu hp ha] with m hm dsp
  exact Scheme13FlexibleGeometry.finite (by omega) h hm.1 (hm.2 dsp)

theorem threshold (ht : Critical < θ) (hu : θ ≤ 1) (hp : 0 < α) (ha : α ≤ 1) :
    ∃ G d : ℕ, 0 < d ∧ 2*d ≤ G ∧ 2*(d:ℝ) < G*θ ∧ (G:ℝ) < (1+exp 1)*d ∧
      ∀ᶠ m in atTop, Distribution (G*m) θ α →
        {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have pos : 0 < θ := lt_trans (by unfold Critical; positivity) ht
  have lt : 2/θ < 1+exp 1 := by
    rw [div_lt_iff₀ pos,mul_comm _ θ]
    exact (div_lt_iff₀ (by positivity)).mp ht
  obtain ⟨G,d,hd,hg,lo,hi⟩ := counts pos hu lt
  exact ⟨G,d,hd,hg,lo,hi,at_counts hd hg hi lo hu hp ha⟩

theorem finite_of_family (ht : Critical < θ) (hu : θ ≤ 1) (hp : 0 < α) (ha : α ≤ 1)
    (h : Family θ α) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨G,d,hd,hg,_,_,lim⟩ := threshold ht hu hp ha
  obtain ⟨m,dsp,z⟩ := ((h G (by omega)).and_eventually lim).exists
  exact z dsp

end
end Erdos287.Scheme13ParameterLimit
