import Erdos287.Scheme11BV

/-! Divisor multiplicity in a signed expansion. The common factor D need
not be squarefree. Only the varying part of the modulus is squarefree. -/
namespace Erdos287.Scheme11Weights
open Finset Filter Real Erdos287GapTheory ElliottHalberstamConjecture
open Erdos287GapTheory.AffineSieve Scheme10Signed Scheme11BV
open Scheme10Far (Expansion)
open Scheme10Sieve (main primeWeight)
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 900000 in
theorem log_saving {θ : ℝ} (hθ : θ < 1/2) (k a : ℕ) :
    ∃ c > (0:ℝ), ∀ x : ℕ, 2 < x → 2 ≤ log x → ∀ D : ℕ, 0 < D → ∀ S : Finset ℕ,
      S ⊆ Icc 1 x → (∀ q ∈ S, Squarefree q) →
      (∀ q ∈ S, D*q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊) → (∀ q ∈ S, D*q ≤ x) →
      (∑ q ∈ S, E x (D*q)*(k:ℝ)^q.primeFactors.card) ≤ c*(x/(log x)^a) := by
  let A := 2*(a+1)+4*k^2
  have ap : 0 < (A:ℝ) := by unfold A; positivity
  obtain ⟨C,hC,bv⟩ := weighted_bv_below_half hθ A ap k
  refine ⟨√(3*C),by positivity,?_⟩
  intro x hx hL D hd S hs sf hc hl
  have hp : 0 < log x := by linarith
  have hn : (0:ℝ) ≤ harmonic x := (Real.log_nonneg (show 1≤((x+1:ℕ):ℝ) by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) x])).trans (log_add_one_le_harmonic x)
  have hu : (harmonic x : ℝ) ≤ log x ^ 2 := (harmonic_le_one_add_log x).trans (by nlinarith)
  have r := bv x hx D x hd S hs sf hc hl
  rw [rpow_natCast] at r
  apply le_of_sq_le_sq _ (by positivity)
  refine r.trans ?_
  calc
    _ ≤ (C*x/log x^A) * (3*x*(log x^2)^(2*k^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hn hu _) (by positivity)) (by positivity)
    _ = (√(3*C) * (x/(log x)^(a+1)))^2 := by
      unfold A
      rw [mul_pow, Real.sq_sqrt (by positivity),pow_add,
        Nat.mul_comm 2 (a+1),pow_mul,← pow_mul (log x) 2 (2*k^2),show 2*(2*k^2)=4*k^2 by ring]
      field_simp
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ (by linarith) (by omega)

structure Profile (θ : ℝ) (k : ℕ) (T : Expansion) (V : ℕ → ℝ) where
  base : ℕ → ℕ
  part : ℕ → ℕ
  valid : T.valid 0
  pos : ∀ x ∈ T.rows.image T.bound, 2 < x ∧ 2 ≤ log x ∧ 0 < base x ∧ 0 ≤ V x
  shape : ∀ t ∈ T.rows, T.modulus t = base (T.bound t) * part t ∧
    Squarefree (part t) ∧ T.modulus t ≤ ⌊(T.bound t:ℝ)^θ⌋₊ ∧ T.modulus t ≤ T.bound t
  cost : ∀ x q, ∑ t ∈ (T.rows.filter (fun t => T.bound t = x)).filter (fun t => part t = q),
    |T.coef t| ≤ V x * (k:ℝ)^q.primeFactors.card

def charge (T : Expansion) (V : ℕ → ℝ) (a : ℕ) :=
  ∑ x ∈ T.rows.image T.bound, V x * (x / (log x)^a)

set_option maxHeartbeats 1200000 in
theorem signed_log_saving {θ : ℝ} (hθ : θ < 1/2) (k a : ℕ) :
    ∃ c > (0:ℝ), ∀ T : Expansion, ∀ V, Profile θ k T V →
      |T.eval primeWeight - main T| ≤ c * charge T V a := by
  obtain ⟨c,hc,bv⟩ := log_saving hθ k a
  refine ⟨c,hc,?_⟩
  intro T V p
  rw [row_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have mem : ∀ t ∈ T.rows, T.bound t ∈ T.rows.image T.bound :=
    fun t ht => mem_image_of_mem _ ht
  rw [← sum_fiberwise_of_maps_to mem, charge,mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨hx2,hL,hd,hv⟩ := p.pos x hx
  let R := T.rows.filter (fun t => T.bound t = x)
  let S := R.image p.part
  have facts (q : ℕ) (hq : q ∈ S) :
      Squarefree q ∧ p.base x * q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊ ∧ p.base x * q ≤ x := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    obtain ⟨l,rfl⟩ := mem_filter.mp ht
    obtain ⟨e,s,h,u⟩ := p.shape t l
    exact ⟨s,by rw [← e]; exact mem_Icc.mpr ⟨(p.valid _ l).2.1,h⟩,e ▸ u⟩
  have sub : S ⊆ Icc 1 x := by
    intro q hq
    obtain ⟨a,_,c⟩ := facts q hq
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero a.ne_zero, (Nat.le_mul_of_pos_left q hd).trans c⟩
  have b := bv x hx2 hL _ hd S sub (fun q hq => (facts q hq).1)
    (fun q hq => (facts q hq).2.1) (fun q hq => (facts q hq).2.2)
  have mq : ∀ t ∈ R, p.part t ∈ S := fun _ ht => mem_image_of_mem _ ht
  rw [← sum_fiberwise_of_maps_to mq]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left b hv).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have hn := count_error_minorant (x:=x) (mem_Icc.mp (facts q hq).2.1).1
  rw [mul_comm (E x _),← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.cost x q) hn)
  rw [sum_mul]
  apply sum_le_sum
  intro t ht
  obtain ⟨r,hq'⟩ := mem_filter.mp ht
  obtain ⟨a1,a2⟩ := mem_filter.mp r
  have m := (p.shape t a1).1
  rw [a2,hq'] at m
  have h := row_bound T p.valid a1
  rw [m,a2] at h
  exact h

theorem weighted_dispersion {θ : ℝ} {k a : ℕ} {T : ℕ → Expansion}
    {V : ℕ → ℕ → ℝ} {H : ℕ → ℝ} (hθ : θ < 1/2)
    (data : ∀ᶠ N in atTop, 0 < H N ∧ Nonempty (Profile θ k (T N) (V N)))
    (budget : Tendsto (fun N => charge (T N) (V N) a / H N) atTop (𝓝 0)) :
    Scheme10Sieve.SignedDispersionInput H T := by
  obtain ⟨c,_,h⟩ := signed_log_saving hθ k a
  unfold Scheme10Sieve.SignedDispersionInput
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have lim := budget.const_mul c
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ lim
  filter_upwards [data] with N hn
  simp only [abs_div,abs_of_pos hn.1,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h _ _ hn.2.some) hn.1.le

end
end Erdos287.Scheme11Weights
