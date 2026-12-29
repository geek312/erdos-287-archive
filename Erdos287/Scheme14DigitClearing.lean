import Erdos287.Scheme14DigitDescent

/-!
Descending prime-power correction on safe even sites. The finite row
coverage is an input. The second version allows arbitrary coverage
without a prescribed cardinality budget.
-/
namespace Erdos287.Scheme14Digit
open Finset Scheme14
noncomputable section
set_option maxHeartbeats 1200000

variable {A₀ A₁ R : Finset ℕ} {M Y : ℕ} {U : ℕ → Finset ℕ} {B : ℕ → ℕ}

/-- Every adjacent omission in the new set was already present. -/
def NoNew (A₀ A₁ : Finset ℕ) : Prop :=
  ∀ z : ℕ, z ∉ A₁ → z+1 ∉ A₁ → z ∉ A₀ ∧ z+1 ∉ A₀

theorem no_new (s : ∀ z ∈ A₀ \ A₁, Safe M A₀ z) : NoNew A₀ A₁ := by
  intro z a b
  constructor
  · intro hz
    obtain ⟨_,_,hn,he,_⟩ := s z (mem_sdiff.mpr ⟨hz,a⟩)
    exact (Nat.even_add_one.mp (s (z+1) (mem_sdiff.mpr ⟨hn,b⟩)).2.2.2.1) he
  · intro hz
    obtain ⟨_,hn,_,he,_⟩ := s (z+1) (mem_sdiff.mpr ⟨hz,b⟩)
    exact (Nat.even_add_one.mp he) (s z (mem_sdiff.mpr ⟨hn,a⟩)).2.2.2.1

theorem lost_mass (s : ∀ z ∈ R, Safe M A₀ z) :
    0 ≤ mass R ∧ (M:ℚ) * mass R ≤ 2*R.card := by
  unfold mass
  refine ⟨sum_nonneg (fun _ _ => by positivity),?_⟩
  rw [mul_sum]
  calc
    _ ≤ ∑ _z ∈ R, (2:ℚ) := by
      apply sum_le_sum
      intro z hz
      have v := (s z hz).2.2.2.2.1
      have p : 0 < z := by omega
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      exact_mod_cast v.le
    _ = _ := by simp [mul_comm]

/-- The numerator of the excess above one on the final Fourier grid. -/
theorem excess_grid (h : (mass A₁).den ∣ Nat.lcmUpto Y) :
    ∃ m : ℤ, (Nat.lcmUpto Y:ℚ)*(mass A₁ - 1) = m := by
  obtain ⟨n,e⟩ := (grid (Nat.lcmUpto_pos Y)).mp h
  refine ⟨n-Nat.lcmUpto Y,?_⟩
  rw [mul_sub,e,mul_one,Int.cast_sub,Int.cast_natCast]

/-- With a size budget B(t) on each realization, both the number of
deleted sites and the reciprocal mass lost are controlled. -/
theorem descending_digit_clearing_bounded (u : Lists A₀ M Y (Nat.sqrt M) U)
    (cov : Coverage Y (Nat.sqrt M) U B)
    (h : (mass A₀).den ∣ Nat.lcmUpto (Nat.sqrt M)) :
    ∃ A₁ ⊆ A₀, (mass A₁).den ∣ Nat.lcmUpto Y ∧ NoNew A₀ A₁ ∧
      (∀ z ∈ A₀, z ∣ Nat.lcmUpto Y → z ∈ A₁) ∧
      (∀ z ∈ A₀ \ A₁, Selected Y (Nat.sqrt M) U z ∧ Safe M A₀ z) ∧
      (A₀ \ A₁).card ≤ ∑ t ∈ Ioc Y (Nat.sqrt M), B t ∧
      0 ≤ mass A₀ - mass A₁ ∧
      (M:ℚ) * (mass A₀ - mass A₁) ≤ 2 * ((∑ t ∈ Ioc Y (Nat.sqrt M), B t : ℕ):ℚ) := by
  obtain ⟨R,sub,sel,cost,out⟩ := descent u cov (fun _ hz _ => hz) h
  have eq : A₀ \ (A₀ \ R) = R := by
    ext z
    simp only [mem_sdiff]
    exact ⟨fun f => by tauto,fun hz => ⟨sub hz,fun bad => bad.2 hz⟩⟩
  have s : ∀ z ∈ R, Safe M A₀ z := fun z hz => (selected_safe u (sel z hz)).1
  have m : mass A₀ - mass (A₀ \ R) = mass R := by
    unfold mass
    rw [sum_sdiff_eq_sub sub,sub_sub_cancel]
  refine ⟨A₀ \ R,sdiff_subset,out,no_new (by rw [eq]; exact s),?_,?_,?_,?_,?_⟩
  · exact fun z hz dv => mem_sdiff.mpr ⟨hz,fun bad => (selected_safe u (sel z bad)).2 dv⟩
  · rw [eq]
    exact fun z hz => ⟨sel z hz,s z hz⟩
  · rw [eq]
    exact cost
  · rw [m]
    exact (lost_mass s).1
  · rw [m]
    exact (lost_mass s).2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cost) (by norm_num))

/-- Coverage alone suffices when no quantitative cost is requested.
Y is the integer cutoff, typically the floor of a real smoothness level. -/
theorem descending_digit_clearing (u : Lists A₀ M Y (Nat.sqrt M) U)
    (cov : ∀ t : ℕ, Y < t → t ≤ Nat.sqrt M → ∀ p b : ℕ, p.Prime → t = p^(b+1) →
      ∀ x : ZMod p, ∃ V ⊆ U t, ∑ j ∈ V, (j : ZMod p)⁻¹ = x)
    (h : (mass A₀).den ∣ Nat.lcmUpto (Nat.sqrt M)) :
    ∃ A₁ ⊆ A₀, (mass A₁).den ∣ Nat.lcmUpto Y ∧ NoNew A₀ A₁ ∧
      (∀ z ∈ A₀, z ∣ Nat.lcmUpto Y → z ∈ A₁) ∧
      (∀ z ∈ A₀ \ A₁, Selected Y (Nat.sqrt M) U z ∧ Safe M A₀ z) := by
  have full : Coverage Y (Nat.sqrt M) U (fun t => (U t).card) := by
    intro t l r p b hp e x
    obtain ⟨V,v,w⟩ := cov t l r p b hp e x
    exact ⟨V,v,card_le_card v,w⟩
  obtain ⟨A₁,sub,d,nn,k,s,_⟩ := descending_digit_clearing_bounded u full h
  exact ⟨A₁,sub,d,nn,k,s⟩

end
end Erdos287.Scheme14Digit
