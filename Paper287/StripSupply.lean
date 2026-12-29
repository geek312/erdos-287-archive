import Paper287.Manuscript
import Paper287.PrimeBand

/-! Top-strip costs and the cofactor conditions still needed from the
distribution estimates. -/

namespace Paper287.StripSupply

open Finset Paper287.Manuscript Paper287.Rounded Paper287.Schedule
open scoped Classical

variable {M X Y Z : ℕ} {ρ C : ℝ} {J V : Finset ℕ}

theorem strip_card (h : 0 ≤ width ρ M) :
    ((strip ρ C M V).card : ℝ) ≤ width ρ M * M := by
  have sub : (strip ρ C M V).image (M - ·) ⊆ Icc 1 ⌊width ρ M * M⌋₊ := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,hl,_⟩ := mem_filter.mp hn
    have lt := (mem_Ioo.mp hi).2
    refine mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
    rw [Nat.cast_sub lt.le]
    linarith
  have inj : Set.InjOn (M - ·) (↑(strip ρ C M V) : Set ℕ) := by
    intro a ha b hb eq
    have := (mem_Ioo.mp (mem_filter.mp ha).1).2
    have := (mem_Ioo.mp (mem_filter.mp hb).1).2
    change M - a = M - b at eq
    omega
  have e := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Icc] at e
  simp only [Nat.add_sub_cancel] at e
  exact (Nat.cast_le.mpr e).trans (Nat.floor_le (by positivity))

/-- The half-open strip costs at most twice its relative width, with
no endpoint error. -/
theorem strip_cost (hm : 0 < M) (h : 0 ≤ width ρ M) (hw : width ρ M ≤ 1/2) :
    (Layers.mass (strip ρ C M V) : ℝ) ≤ 2 * width ρ M := by
  have hM : (0 : ℝ) < M := by positivity
  unfold Layers.mass
  push_cast
  calc
    _ ≤ (strip ρ C M V).card • ((2 : ℝ) / M) := by
      apply sum_le_card_nsmul
      intro n hn
      obtain ⟨hi,hl,_⟩ := mem_filter.mp hn
      have lo := (mem_Ioo.mp hi).1
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [div_le_div_iff₀ hn' hM]
      nlinarith [mul_le_mul_of_nonneg_right hw hM.le]
    _ ≤ _ := by
      rw [nsmul_eq_mul, ← mul_div_assoc,div_le_iff₀ hM]
      nlinarith [strip_card (V := V) (C := C) h]

theorem cost {H : ℚ} (hm : 0 < M) (h : 0 ≤ width ρ M) (hs : H < 1)
    (hw : 40 * width ρ M ≤ (H : ℝ)) (hv : Layers.mass V ≤ H / 40) :
    Layers.mass (strip ρ C M V ∪ V) ≤ 3*H/40 := by
  have hs' : (H : ℝ) < 1 := by exact_mod_cast hs
  have h1 := strip_cost (V := V) (C := C) hm h (by linarith)
  have h2 : Layers.mass (strip ρ C M V) ≤ H/20 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    linarith
  have h3 : Layers.mass (strip ρ C M V ∪ V) + Layers.mass (strip ρ C M V ∩ V) =
      Layers.mass (strip ρ C M V) + Layers.mass V := sum_union_inter
  have h4 : 0 ≤ Layers.mass (strip ρ C M V ∩ V) := sum_nonneg fun _ _ => by positivity
  linarith

/-- No target residue or prescribed subset sum is part of these conditions.
For large primes, divisibility by the remaining denominator is automatic. -/
structure OddPools (M X Y Z : ℕ) (J : Finset ℕ) : Prop where
  first : ∀ q ∈ Ioc Z X, ∀ hq : q.Prime,
    letI : Fact q.Prime := ⟨hq⟩
    ∃ D : Finset ℕ, (∀ m ∈ D, q*m ∈ J) ∧ PrimeSupply.Separated q D
  second : ∀ q ∈ Ioc Y Z, q.Prime → ∀ f, 1 ≤ f → f ≤ cap M q →
    ∃ D : Finset ℕ, (∀ m ∈ D, m ∣ oddLcm Y ∧ q^f*m ∈ J) ∧ PrimeSupply.Enough q D
  third : ∀ q ∈ Ioc 2 Y, q.Prime → ∀ f, Nat.log q Y < f → f ≤ cap M q →
    ∃ D : Finset ℕ, (∀ m ∈ D, m ∣ oddLcm Y ∧ ¬ q ∣ m ∧ q^f*m ∈ J) ∧ q - 1 ≤ D.card

theorem supply (hy : 2 ≤ paperY M) (hs : paperY M ^ 2 ≤ M)
    (p : OddPools M (paperX M) (paperY M) (paperZ M) (strip ρ C M V))
    (binary : ∀ i, 1 ≤ i → i ≤ cap M 2 → ∃ u, u ∣ oddLcm (paperY M) ∧ 2^i * u ∈ V) :
    PrimeSupply.Supply M (paperX M) (paperY M) (paperZ M) (strip ρ C M V ∪ V) := by
  have yz : paperY M ≤ paperZ M := by
    by_contra! bad
    have h2 : (paperZ M + 1)^2 ≤ paperY M ^ 2 := by gcongr; omega
    exact (cutoff M).not_ge (h2.trans hs)
  have sub : strip ρ C M V ⊆ Ioc (lower ρ M) M := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Ioo.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr (by omega)
  have he : ∀ n ∈ strip ρ C M V, ExactSite M (paperX M) n :=
    fun _ hn => (mem_filter.mp hn).2.2.2.1
  refine ⟨hy,yz,?_,?_,?_,?_⟩
  · intro q hq hp
    obtain ⟨D,hd,hsep⟩ := p.first q hq hp
    exact ⟨D,fun m hm => ⟨PrimeSupply.cofactor_dvd_belowLarge hq (cutoff M) sub he (hd m hm),
      mem_union_left _ (hd m hm)⟩,hsep⟩
  · intro q hq hp f fl fu
    obtain ⟨D,hd,hc⟩ := p.second q hq hp f fl fu
    exact ⟨D,fun m hm => ⟨(hd m hm).1,mem_union_left _ (hd m hm).2⟩,hc⟩
  · intro q hq hp f fl fu
    obtain ⟨D,hd,hc⟩ := p.third q hq hp f fl fu
    exact ⟨D,fun m hm => ⟨(hd m hm).1,(hd m hm).2.1,mem_union_left _ (hd m hm).2.2⟩,hc⟩
  · intro i hi hj
    obtain ⟨u,hu,hv⟩ := binary i hi hj
    exact ⟨u,hu,mem_union_right _ hv⟩

end Paper287.StripSupply
