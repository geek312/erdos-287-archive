import Paper287.Layers

/-! Exact tilted Fourier inversion in §3. The members of the reciprocal
grid are represented by integers before reduction to ZMod Q. -/

namespace Paper287.Tilted

open Finset Paper287.Layers
noncomputable section

variable {Q : ℕ} [NeZero Q] {S U : Finset ℕ} {T : ℚ} {b : ℕ}

/-- Numerator on the common lattice. -/
def grid (Q : ℕ) (U : Finset ℕ) := ∑ n ∈ U, Q / n

omit [NeZero Q] in
theorem grid_mass (hdiv : ∀ n ∈ U, n ∣ Q) :
    (grid Q U : ℚ) = Q * mass U := by
  rw [grid, Nat.cast_sum, mass, Finset.mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [Nat.cast_div_charZero (hdiv n hn), mul_one_div]

theorem no_wrap (hdiv : ∀ n ∈ S, n ∣ Q) (hsmall : mass S < 1)
    (hT : T ≤ mass S) (hb : (b : ℚ) = Q * T) (hU : U ⊆ S) :
    (grid Q U : ZMod Q) = (b : ZMod Q) ↔ mass U = T := by
  have hp : 0 < (Q : ℚ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hu : mass U ≤ mass S :=
    sum_le_sum_of_subset_of_nonneg hU (fun n _ _ => by positivity)
  have hg := grid_mass (Q := Q) (fun n hn => hdiv n (hU hn))
  have hl : grid Q U < Q := by
    apply (Nat.cast_lt (α := ℚ)).mp
    rw [hg]
    exact mul_lt_of_lt_one_right hp (hu.trans_lt hsmall)
  have hr : b < Q := by
    apply (Nat.cast_lt (α := ℚ)).mp
    rw [hb]
    exact mul_lt_of_lt_one_right hp (hT.trans_lt hsmall)
  constructor
  · intro he
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hl, ZMod.val_natCast_of_lt hr] at h
    rw [h,hb] at hg
    exact (mul_left_cancel₀ hp.ne' hg).symm
  · intro he
    have h : grid Q U = b := Nat.cast_injective (R := ℚ) (by rw [hg,hb,he])
    rw [h]

/-- Odds of selecting denominator n at tilt α. -/
def odds (α : ℝ) (n : ℕ) := Real.exp (-α * ((1 : ℚ) / n : ℚ))

def prob (α : ℝ) (n : ℕ) := odds α n / (1 + odds α n)

theorem prob_eq (α : ℝ) (n : ℕ) : prob α n = (1 + Real.exp (α / n))⁻¹ := by
  have h : odds α n = (Real.exp (α / n))⁻¹ := by
    unfold odds
    push_cast
    rw [mul_one_div, neg_div, Real.exp_neg]
  rw [prob,h]
  have h0 := Real.exp_pos (α / n)
  field_simp
  ring

def partition (S : Finset ℕ) (α : ℝ) := ∏ n ∈ S, (1 + odds α n)

def response (S : Finset ℕ) (α : ℝ) (b : ℕ) (h : ZMod Q) : ℂ :=
  ZMod.stdAddChar (h * (-(b : ZMod Q))) *
    ∏ n ∈ S, (1 - (prob α n : ℂ) +
      (prob α n : ℂ) * ZMod.stdAddChar (h * ((Q / n : ℕ) : ZMod Q)))

def solutions (S : Finset ℕ) (T : ℚ) := S.powerset.filter (fun U => mass U = T)

private theorem factor (α : ℝ) (n : ℕ) (z : ℂ) :
    (1 + (odds α n : ℂ)) * (1 - (prob α n : ℂ) + (prob α n : ℂ) * z) =
    1 + (odds α n : ℂ) * z := by
  have h : 1 + (odds α n : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    unfold odds
    positivity
  rw [prob, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  field_simp
  ring

private theorem expand (S : Finset ℕ) (α : ℝ) (b : ℕ) (h : ZMod Q) :
    (partition S α : ℂ) * response S α b h =
      ∑ U ∈ S.powerset, (Real.exp (-α * mass U) : ℂ) *
        ZMod.stdAddChar (h * ((grid Q U : ZMod Q) - (b : ZMod Q))) := by
  rw [partition, Complex.ofReal_prod, response, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [Complex.ofReal_add, Complex.ofReal_one, factor]
  rw [Finset.prod_one_add, Finset.mul_sum]
  refine sum_congr rfl fun U hU => ?_
  clear hU
  rw [Finset.prod_mul_distrib]
  have h1 : (∏ n ∈ U, (odds α n : ℂ)) = (Real.exp (-α * mass U) : ℂ) := by
    rw [mass, Rat.cast_sum, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
    rfl
  have h2 : (∏ n ∈ U, ZMod.stdAddChar (h * ((Q / n : ℕ) : ZMod Q))) =
      ZMod.stdAddChar (h * (grid Q U : ZMod Q)) := by
    clear h1
    unfold grid
    rw [Nat.cast_sum]
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      rw [prod_insert ha, sum_insert ha, mul_add, AddChar.map_add_eq_mul, ih]
  rw [h1, h2, mul_left_comm, ← AddChar.map_add_eq_mul, ← mul_add,
    sub_eq_add_neg, add_comm (-(b : ZMod Q))]

/-- Exact identity in the proof of Theorem 1.1 for every tilt, including
the saddle point. The assumptions b = QT and T ≤ R(S) < 1 express the grid
and exclude wraparound. Frequencies are indexed by ZMod Q. -/
theorem inversion (hdiv : ∀ n ∈ S, n ∣ Q) (hsmall : mass S < 1)
    (hT : T ≤ mass S) (hb : (b : ℚ) = Q * T) (α : ℝ) :
    (Real.exp (-α * T) : ℂ) * (solutions S T).card =
      (partition S α : ℂ) / Q * ∑ h : ZMod Q, response S α b h := by
  have hq : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  rw [div_mul_eq_mul_div, eq_div_iff hq, Finset.mul_sum]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun a : ZMod Q =>
    AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar Q)]
  simp only [ZMod.card, sub_eq_zero]
  rw [show (Real.exp (-α * T) : ℂ) * (solutions S T).card * Q =
    ∑ _U ∈ solutions S T, (Real.exp (-α * T) : ℂ) * Q by
      rw [Finset.sum_const, nsmul_eq_mul]; ring]
  rw [solutions, sum_filter]
  refine sum_congr rfl fun U hU => ?_
  simp only [no_wrap hdiv hsmall hT hb (mem_powerset.mp hU)]
  by_cases he : mass U = T
  · simp [he]
  · simp [he]

def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

private theorem entropy_site (α : ℝ) (n : ℕ) :
    binaryEntropy (prob α n) = α * (prob α n / n) + Real.log (1 + odds α n) := by
  have hv : 0 < odds α n := Real.exp_pos _
  have ha : 0 < 1 + odds α n := by positivity
  have h1 : 1 - prob α n = 1 / (1 + odds α n) := by
    rw [prob]
    field_simp
    ring
  have h2 : Real.log (prob α n) = -α / n - Real.log (1 + odds α n) := by
    rw [prob, Real.log_div hv.ne' ha.ne']
    congr 1
    unfold odds
    rw [Real.log_exp]
    push_cast
    rw [mul_one_div]
  rw [binaryEntropy, h1, h2, Real.log_div one_ne_zero ha.ne', Real.log_one]
  rw [← h1]
  ring

/-- The coefficient converting the normalized response into a count
is the exponential of the total binary entropy at any matching tilt. -/
theorem entropy_identity (S : Finset ℕ) (α : ℝ) (T : ℚ)
    (hmean : (∑ n ∈ S, prob α n / n) = (T : ℝ)) :
    Real.log (Real.exp (α * (T : ℝ)) * partition S α) =
      ∑ n ∈ S, binaryEntropy (prob α n) := by
  have hv : ∀ n ∈ S, 0 < 1 + odds α n := fun n _ => by unfold odds; positivity
  rw [partition, Real.log_mul (Real.exp_pos _).ne' (prod_pos hv).ne', Real.log_exp,
    Real.log_prod (fun n hn => (hv n hn).ne')]
  simp_rw [entropy_site]
  rw [sum_add_distrib, ← Finset.mul_sum, hmean]

/-- Exact entropy-normalized formula. The local limit theorem still
requires control of the response sum at low, medium and high frequencies. -/
theorem entropy_inversion (hdiv : ∀ n ∈ S, n ∣ Q) (hsmall : mass S < 1)
    (hT : T ≤ mass S) (hb : (b : ℚ) = Q * T) (α : ℝ)
    (hmean : (∑ n ∈ S, prob α n / n) = (T : ℝ)) :
    ((solutions S T).card : ℂ) =
      (Real.exp (∑ n ∈ S, binaryEntropy (prob α n)) : ℂ) /
        Q * ∑ h : ZMod Q, response S α b h := by
  have hv : 0 < partition S α := prod_pos fun _ _ => by unfold odds; positivity
  have hc : 0 < Real.exp (α * (T : ℝ)) * partition S α := mul_pos (Real.exp_pos _) hv
  rw [← entropy_identity S α T hmean, Real.exp_log hc, Complex.ofReal_mul,
    mul_div_assoc, mul_assoc, ← inversion hdiv hsmall hT hb α, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add]
  simp

def mean (S : Finset ℕ) (α : ℝ) := ∑ n ∈ S, prob α n / n

theorem strictAnti_mean (hne : S.Nonempty) (hp : ∀ n ∈ S, 0 < n) :
    StrictAnti (mean S) := by
  intro x y hxy
  refine sum_lt_sum_of_nonempty hne fun n hn => ?_
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hp n hn
  rw [prob_eq, prob_eq]
  apply div_lt_div_of_pos_right _ hn'
  exact inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
    (add_lt_add_right (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hxy hn')) _)

private theorem continuous_mean (S : Finset ℕ) : Continuous (mean S) := by
  unfold mean
  refine continuous_finsetSum _ fun n _ => ?_
  simp_rw [prob_eq]
  apply Continuous.div_const
  apply Continuous.inv₀
  · fun_prop
  · intro x; positivity

/-- The saddle point exists uniquely and lies in the bounded interval
used in Theorem 1.1 for every target in the central half of the mass. -/
theorem unique_tilt {M : ℕ} (hne : S.Nonempty) (hS : S ⊆ Ioc 0 M)
    (hl : (mass S : ℝ) / 4 ≤ T) (hu : (T : ℝ) ≤ 3 * (mass S : ℝ) / 4) :
    ∃ α : ℝ, |α| ≤ M * Real.log 3 ∧ mean S α = (T : ℝ) ∧
      ∀ β : ℝ, mean S β = (T : ℝ) → β = α := by
  have hp : ∀ n ∈ S, 0 < n := fun n hn => (mem_Ioc.mp (hS hn)).1
  let A := (M : ℝ) * Real.log 3
  have hs : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by unfold A; positivity
  have hprob (n : ℕ) (hn : n ∈ S) : prob A n ≤ 1/4 ∧ 3/4 ≤ prob (-A) n := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hp n hn
    have hle : Real.log 3 ≤ A / n := by
      rw [le_div_iff₀ hn', mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ioc.mp (hS hn)).2) hs.le
    have he := Real.exp_le_exp.mpr hle
    rw [Real.exp_log (by norm_num)] at he
    have he' := Real.exp_pos (A / n)
    rw [prob_eq, prob_eq, neg_div, Real.exp_neg]
    constructor <;> field_simp <;> linarith
  have hlow : mean S A ≤ T := by
    apply le_trans _ hl
    rw [mass, Rat.cast_sum, Finset.sum_div]
    refine sum_le_sum fun n hn => ?_
    push_cast
    rw [show 1 / (n : ℝ) / 4 = 1 / 4 / n by ring]
    exact div_le_div_of_nonneg_right (hprob n hn).1 (Nat.cast_nonneg _)
  have hhigh : (T : ℝ) ≤ mean S (-A) := by
    apply hu.trans
    rw [mass, Rat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine sum_le_sum fun n hn => ?_
    push_cast
    rw [show 3 * (1 / (n : ℝ)) / 4 = 3 / 4 / n by ring]
    exact div_le_div_of_nonneg_right (hprob n hn).2 (Nat.cast_nonneg _)
  obtain ⟨α, ha, he⟩ := intermediate_value_Icc' (neg_le_self hA)
    (continuous_mean S).continuousOn (show (T : ℝ) ∈ Set.Icc (mean S A) (mean S (-A)) from
      ⟨hlow,hhigh⟩)
  exact ⟨α, abs_le.mpr ha, he, fun β hβ =>
    (strictAnti_mean hne hp).injective (hβ.trans he.symm)⟩

end
end Paper287.Tilted
