import Paper287.Descent
import Paper287.Fourier
import Paper287.Residues

/-! Sufficient selection criteria for each of the four stages in §5.3. -/

namespace Paper287.Pools

open Finset Paper287.Descent Paper287.Rounded
open scoped Classical
variable {q d r k Q Y j : ℕ} {U D : Finset ℕ}

/-- A pool of sites r*m, generally r=q^f. The remaining part k of the
current denominator is a unit mod q and is divisible by each cofactor. -/
structure Pool (q d r k : ℕ) (D U : Finset ℕ) : Prop where
  pos : 0 < r
  eq : q*d = r*k
  unit : ¬ q ∣ k
  part : ∀ m ∈ D, m ∣ k
  sites : ∀ m ∈ D, r*m ∈ U

theorem unit_cofactor (h : Pool q d r k D U) {m : ℕ} (hm : m ∈ D) :
    (m : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hv => h.unit (dvd_trans hv (h.part m hm))

theorem full_site (h : Pool q d r k D U) {m : ℕ} (hm : m ∈ D) :
    Full q d (r*m) := by
  unfold Full
  rw [h.eq, Nat.mul_div_mul_left _ _ h.pos]
  exact ⟨mul_dvd_mul_left _ (h.part m hm), fun ht =>
    h.unit (dvd_trans ht (Nat.div_dvd_of_dvd (h.part m hm)))⟩

/-- A cofactor solution at b/k solves the integer-grid congruence at b. -/
theorem cofactor (hp : q.Prime) (h : Pool q d r k D U)
    (all : ∀ b : ZMod q, ∃ E ⊆ D, ∑ m ∈ E, (m : ZMod q)⁻¹ = b) :
    Layer q d U := by
  let : Fact q.Prime := ⟨hp⟩
  have hk : (k : ZMod q) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff]; exact h.unit
  intro b
  obtain ⟨E,hE,hs⟩ := all (b / k)
  refine ⟨E.image (r * ·), image_subset_iff.mpr (fun m hm => h.sites m (hE hm)), ?_, ?_⟩
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact full_site h (hE hm)
  · have inj : Set.InjOn (r * ·) (↑E : Set ℕ) := fun _ _ _ _ he => Nat.mul_left_cancel h.pos he
    rw [Tilted.grid, Nat.cast_sum, sum_image inj]
    calc
      _ = ∑ m ∈ E, (k : ZMod q) * (m : ZMod q)⁻¹ := by
        refine sum_congr rfl fun m hm => ?_
        rw [h.eq, Nat.mul_div_mul_left _ _ h.pos, eq_mul_inv_iff_mul_eq₀ (unit_cofactor h (hE hm)),
          ← Nat.cast_mul, Nat.div_mul_cancel (h.part m (hE hm))]
      _ = b := by rw [← mul_sum, hs, mul_div_cancel₀ _ hk]

def Large (q d : ℕ) (U : Finset ℕ) : Prop :=
  ∃ (k : ℕ) (D : Finset ℕ) (τ K : ℝ), Pool q d q k D U ∧ 0 ≤ τ ∧
    (∀ h ≠ (0 : ZMod q), ∃ G ⊆ D, K ≤ (G.card : ℝ) ∧
      ∀ m ∈ G, τ ≤ Fourier.distance (h * (m : ZMod q)⁻¹)) ∧
    Real.log q < 2 * (K * τ^2)

theorem phase_layer (hp : q.Prime) (h : Large q d U) : Layer q d U := by
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨k,D,τ,K,pool,ht,many,large⟩ := h
  exact cofactor hp pool (Fourier.inverse_subset_sums ht many large)

def Long (q d : ℕ) (U : Finset ℕ) : Prop :=
  ∃ (r k : ℕ) (D : Finset ℕ), Pool q d r k D U ∧ q-1 ≤ D.card

theorem long_layer (hp : q.Prime) (h : Long q d U) : Layer q d U := by
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨r,k,D,pool,hk⟩ := h
  exact cofactor hp pool (Residues.cover hp _ (fun _ hm => inv_ne_zero (unit_cofactor pool hm)) hk)

theorem odd_grid (Y : ℕ) : ¬ 2 ∣ oddLcm Y := by
  suffices ∀ A : Finset ℕ, (∀ n ∈ A, Odd n) → ¬ 2 ∣ A.lcm id from
    this _ (fun n hn => (mem_filter.mp hn).2)
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert n A _ ih =>
    intro ho
    rw [lcm_insert]
    apply Nat.prime_two.not_dvd_lcm
    · exact fun h => Nat.not_even_iff_odd.mpr (ho n (mem_insert_self _ _)) (even_iff_two_dvd.mpr h)
    · exact ih fun m hm => ho m (mem_insert_of_mem hm)

/-- One reserved cofactor per binary digit suffices, including when
the target digit vanishes. -/
theorem binary (odd : ¬ 2 ∣ Q)
    (h : ∀ i, 1 ≤ i → i ≤ j → ∃ u, u ∣ Q ∧ 2^i * u ∈ U) :
    Along Layer Q U (List.replicate j 2) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    obtain ⟨u,hu,hs⟩ := h (j+1) (by omega) le_rfl
    rw [List.replicate_succ]
    refine ⟨Nat.prime_two,long_layer Nat.prime_two ?_,ih (fun i h1 h2 => h i h1 (by omega))⟩
    refine ⟨2^(j+1), Q, {u}, ⟨by positivity, ?_,odd,?_,?_⟩,by simp⟩
    · rw [List.prod_replicate, pow_succ']
      ring
    · simpa using hu
    · simpa using hs

end Paper287.Pools
