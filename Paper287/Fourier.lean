import Mathlib

/-! The finite Fourier argument in §5.2, Proposition 5.3. -/

namespace Paper287.Fourier
open Finset
open scoped Real
noncomputable section

variable {q : ℕ} [NeZero q]

/-- The frequency response for arbitrary choices of residues. -/
def term (D : Finset ℕ) (v : ℕ → ZMod q) (b h : ZMod q) : ℂ :=
  ZMod.stdAddChar (h * (-b)) * ∏ n ∈ D, (1 + ZMod.stdAddChar (h * v n))

def count (D : Finset ℕ) (v : ℕ → ZMod q) (b : ZMod q) :=
  (D.powerset.filter fun S => ∑ n ∈ S, v n = b).card

def response (D : Finset ℕ) (v : ℕ → ZMod q) (h : ZMod q) : ℝ :=
  ∏ n ∈ D, |Real.cos (π * ((h * v n).val : ℝ) / q)|

def leakage (D : Finset ℕ) (v : ℕ → ZMod q) : ℝ :=
  ∑ h ∈ (univ : Finset (ZMod q)).erase 0, response D v h

private theorem expand (D : Finset ℕ) (v : ℕ → ZMod q) (b h : ZMod q) :
    term D v b h = ∑ S ∈ D.powerset, ZMod.stdAddChar (h * ((∑ n ∈ S, v n) - b)) := by
  rw [term, prod_one_add, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  clear hS
  have eq : (∏ n ∈ S, ZMod.stdAddChar (h * v n)) =
      ZMod.stdAddChar (h * ∑ n ∈ S, v n) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [prod_insert ha, sum_insert ha, mul_add, AddChar.map_add_eq_mul, ih]
  rw [eq, ← AddChar.map_add_eq_mul, ← mul_add, sub_eq_add_neg, add_comm (-b)]

/-- Exact inversion, including the main frequency. -/
theorem inversion (D : Finset ℕ) (v : ℕ → ZMod q) (b : ZMod q) :
    ∑ h, term D v b h = (q : ℂ) * count D v b := by
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [fun a : ZMod q => AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar q)]
  simp only [ZMod.card, sub_eq_zero]
  unfold count
  rw [mul_comm (q : ℂ), ← nsmul_eq_mul, ← sum_const, sum_filter]
  simp [apply_ite (Nat.cast : ℕ → ℂ)]

private theorem norm_factor (z : ZMod q) :
    ‖1 + ZMod.stdAddChar z‖ = 2 * |Real.cos (π * (z.val : ℝ) / q)| := by
  let x := π * (z.val : ℝ) / q
  have iden : ZMod.stdAddChar z =
      Complex.exp (x * Complex.I + x * Complex.I) := by
    have c := ZMod.stdAddChar_coe (N := q) (z.val : ℤ)
    push_cast at c
    rw [ZMod.natCast_zmod_val] at c
    rw [c]
    congr 1
    unfold x
    push_cast
    ring
  have e : 1 + ZMod.stdAddChar z =
      Complex.exp (x * Complex.I) * (2 * Complex.cos x) := by
    rw [iden, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      neg_mul, add_neg_cancel, Complex.exp_zero, add_comm]
  rw [e,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,
    ← Complex.ofReal_cos,Complex.norm_real,Real.norm_eq_abs]
  simp [x]

theorem norm_term (D : Finset ℕ) (v : ℕ → ZMod q) (b h : ZMod q) :
    ‖term D v b h‖ = 2 ^ D.card * response D v h := by
  rw [term,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul,norm_prod]
  simp only [norm_factor, prod_mul_distrib,prod_const,response]

/-- The relative error in the subset-sum count is at most the sum of the
absolute cosine products over nonzero frequencies. -/
theorem discrepancy (D : Finset ℕ) (v : ℕ → ZMod q) (b : ZMod q) :
    |(q : ℝ) * count D v b - 2 ^ D.card| ≤ 2 ^ D.card * leakage D v := by
  have zero : term D v b 0 = 2 ^ D.card := by simp [term, one_add_one_eq_two]
  have goal := norm_sum_le ((univ : Finset (ZMod q)).erase 0) (term D v b)
  rw [sum_erase_eq_sub (mem_univ _),inversion,zero] at goal
  simp_rw [norm_term] at goal
  rw [← mul_sum] at goal
  have cx : ((q : ℂ) * count D v b - 2 ^ D.card) =
      (((q : ℝ) * count D v b - 2 ^ D.card : ℝ) : ℂ) := by push_cast; rfl
  rw [cx, Complex.norm_real,Real.norm_eq_abs] at goal
  exact goal

/-- A single strict leakage bound covers every residue, with no randomness. -/
theorem all_targets (D : Finset ℕ) (v : ℕ → ZMod q) (small : leakage D v < 1)
    (b : ZMod q) : ∃ E ⊆ D, ∑ n ∈ E, v n = b := by
  have pos : 0 < count D v b := by
    by_contra! h
    have eq : count D v b = 0 := by omega
    have d := discrepancy D v b
    rw [eq,Nat.cast_zero,mul_zero,zero_sub,abs_neg,abs_of_pos (by positivity)] at d
    have lo := mul_lt_mul_of_pos_left small (show (0:ℝ) < 2 ^ D.card by positivity)
    rw [mul_one] at lo
    exact (not_lt_of_ge d) lo
  obtain ⟨E,hE⟩ := card_pos.mp pos
  exact ⟨E, mem_powerset.mp (mem_filter.mp hE).1, (mem_filter.mp hE).2⟩


private theorem cos_half {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |Real.cos (π*x)| ≤ Real.exp (-2 * x^2) := by
  have up : π * x ≤ π / 2 := by nlinarith [Real.pi_pos]
  have lo : 0 ≤ π * x := by positivity
  rw [abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) up)]
  have g := Real.mul_le_sin (by positivity : 0 ≤ π*x/2) (by linarith [Real.pi_pos])
  rw [show 2 / π * (π*x/2) = x by field_simp] at g
  have e := Real.cos_two_mul_eq_one_sub (π*x/2)
  rw [show 2*(π*x/2)=π*x by ring] at e
  nlinarith [Real.add_one_le_exp (-2*x^2), pow_le_pow_left₀ hx g 2]

theorem cosine_decay {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    |Real.cos (π*x)| ≤ Real.exp (-2 * (min x (1-x)) ^ 2) := by
  by_cases h : x ≤ 1-x
  · rw [min_eq_left h]
    exact cos_half lo (by linarith)
  rw [min_eq_right (le_of_not_ge h)]
  have g := cos_half (sub_nonneg.mpr hi) (by linarith)
  rwa [mul_sub, mul_one, Real.cos_pi_sub, abs_neg] at g

/-- Circular distance of the canonical representative of z/q from an integer. -/
def distance (z : ZMod q) : ℝ := min ((z.val : ℝ) / q) (1 - (z.val : ℝ) / q)

def energy (D : Finset ℕ) (v : ℕ → ZMod q) (h : ZMod q) : ℝ :=
  ∑ n ∈ D, distance (h * v n) ^ 2

theorem response_le (D : Finset ℕ) (v : ℕ → ZMod q) (h : ZMod q) :
    response D v h ≤ Real.exp (-2 * energy D v h) := by
  rw [energy,mul_sum,Real.exp_sum]
  refine prod_le_prod (fun _ _ => abs_nonneg _) fun n _ => ?_
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have u : ((h * v n).val : ℝ) / q ≤ 1 := (div_le_one hq).mpr
    (by exact_mod_cast (h * v n).val_lt.le)
  rw [mul_div_assoc]
  exact cosine_decay (by positivity) u

/-- Quantitative coverage criterion. It also works over a composite modulus. -/
theorem leakage_le {D : Finset ℕ} {v : ℕ → ZMod q} {E : ℝ}
    (bound : ∀ h ≠ (0 : ZMod q), E ≤ energy D v h) :
    leakage D v ≤ (q : ℝ) * Real.exp (-2*E) := by
  let T : Finset (ZMod q) := univ.erase 0
  calc
    _ ≤ ∑ _h ∈ T, Real.exp (-2*E) := by
      refine sum_le_sum fun h hh => (response_le D v h).trans (Real.exp_le_exp.mpr ?_)
      linarith only [bound h (mem_erase.mp hh).1]
    _ = (T.card : ℝ) * Real.exp (-2*E) := by simp
    _ ≤ _ := by
      have ht : T.card ≤ q := by simpa only [card_univ,ZMod.card] using
        (card_le_card (show T ⊆ univ from subset_univ _))
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (Real.exp_pos _).le

/-- The last step of Proposition 5.3. A count of separated phases suffices. -/
theorem inverse_subset_sums {D : Finset ℕ} {τ K : ℝ} (ht : 0 ≤ τ)
    (many : ∀ h ≠ (0 : ZMod q), ∃ G ⊆ D, K ≤ (G.card : ℝ) ∧
      ∀ m ∈ G, τ ≤ distance (h * (m : ZMod q)⁻¹))
    (large : Real.log q < 2 * (K * τ^2)) (b : ZMod q) :
    ∃ E ⊆ D, ∑ m ∈ E, (m : ZMod q)⁻¹ = b := by
  apply all_targets
  apply lt_of_le_of_lt (leakage_le (E := K * τ^2) ?_)
  · have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.exp_log hq, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  · intro h hn
    obtain ⟨G,hG,size,far⟩ := many h hn
    calc
      _ ≤ (G.card : ℝ) * τ^2 := mul_le_mul_of_nonneg_right size (sq_nonneg _)
      _ = ∑ _m ∈ G, τ^2 := by simp
      _ ≤ ∑ m ∈ G, distance (h * (m : ZMod q)⁻¹) ^ 2 :=
        sum_le_sum fun m hm => pow_le_pow_left₀ ht (far m hm) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => sq_nonneg _)

end
end Paper287.Fourier
