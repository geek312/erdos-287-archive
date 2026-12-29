import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Divisors

/-! The harmonic moment of the divisor function by repeated Dirichlet convolution. -/
namespace Erdos287.Scheme16Div
open Finset

theorem card_mul (m n : ℕ) :
    (m*n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  rw [← card_product]
  apply card_le_card_of_surjOn (fun x : ℕ × ℕ => x.1*x.2)
  intro k hk
  obtain ⟨dvd,nz⟩ := Nat.mem_divisors.mp hk
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp dvd
  obtain ⟨hm,hn⟩ := mul_ne_zero_iff.mp nz
  exact ⟨(i,j),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hi,hm⟩,
    Nat.mem_divisors.mpr ⟨hj,hn⟩⟩,rfl⟩

theorem card_mul_real (m n : ℕ) :
    ((m*n).divisors.card : ℝ) ≤ (m.divisors.card : ℝ) * n.divisors.card := by
  exact_mod_cast card_mul m n

theorem pairs (X : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f d * f (n / d) ≤ (∑ n ∈ Icc 1 X, f n)^2 := by
  let s := (Icc 1 X).sigma Nat.divisors
  let t := Icc 1 X ×ˢ Icc 1 X
  let a : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  let g : ℕ × ℕ → ℝ := fun z => f z.1 * f z.2
  have valid (p : Σ _ : ℕ, ℕ) (hp : p ∈ s) :
      a p ∈ t ∧ (a p).1 * (a p).2 = p.1 := by
    obtain ⟨hx,hd⟩ := mem_sigma.mp hp
    have dvd := Nat.dvd_of_mem_divisors hd
    have eq := Nat.mul_div_cancel' dvd
    obtain ⟨pos,le⟩ := mem_Icc.mp hx
    have pd := Nat.le_of_dvd pos dvd
    exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,pd.trans le⟩,
      mem_Icc.mpr ⟨Nat.div_pos pd (Nat.pos_of_mem_divisors hd),
        (Nat.div_le_self _ _).trans le⟩⟩,eq⟩
  have inj : Set.InjOn a s := by
    rintro ⟨n,d⟩ h ⟨m,e⟩ k eq
    have hn : n = m := (valid _ h).2.symm.trans (by rw [eq,(valid _ k).2])
    have he : d = e := congrArg Prod.fst eq
    rw [hn,he]
  calc
    _ = ∑ x ∈ s.image a, g x := by
      rw [sum_image inj]
      unfold s
      rw [sum_sigma]
    _ ≤ ∑ x ∈ t, g x := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        exact (valid p hp).1
      · exact fun _ _ _ => mul_nonneg (hf _) (hf _)
    _ = _ := by
      simp only [t,g,sum_product,sq,sum_mul_sum]

theorem harmonic (k X : ℕ) (_hX : 0 < X) :
    ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^k / n ≤ (1 + Real.log X)^(2^k : ℕ) := by
  induction k with
  | zero =>
    simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log X
  | succ k ih =>
    let f := fun n : ℕ => (n.divisors.card : ℝ)^k / n
    have hf : ∀ n, 0 ≤ f n := by intro n; unfold f; positivity
    rw [pow_succ (2:ℕ) k,pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg (fun i _ => hf i)) ih 2)
    apply le_trans _ (pairs X f hf)
    apply sum_le_sum
    intro n hn
    calc
      _ = ∑ _ ∈ n.divisors, (n.divisors.card : ℝ)^k / n := by
        rw [sum_const,nsmul_eq_mul,pow_succ,mul_comm _ (n.divisors.card:ℝ),mul_div_assoc]
      _ ≤ _ := by
        apply sum_le_sum
        intro d hd
        have m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have h := card_mul_real d (n/d)
        rw [m] at h
        apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
          (Nat.cast_nonneg _) h k) (Nat.cast_nonneg _))
        unfold f
        rw [mul_pow,div_mul_div_comm,← Nat.cast_mul,m]

end Erdos287.Scheme16Div

