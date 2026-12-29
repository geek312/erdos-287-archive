import Paper287.SmoothHit

/-!
# Positivity on the central arc

Center each Bernoulli factor at its exact mean. Its imaginary part has
cubic order. Comparing a product to its modulus by telescoping gives a
uniform nonnegative real part without estimating a complex logarithm.
-/

noncomputable section
namespace Paper287.MajorArc

open Finset Real Paper287.Layers Paper287.Tilted Paper287.SmoothHit

variable {Q L M Y : ℕ} {R : Finset ℕ} {κ H : ℝ}

def radius (L : ℕ) (H : ℝ) : ℝ := 2 * π * H / ((L : ℝ) + 1)

/-- Numerical hypotheses independent of the saddle point and of the target. -/
def quantitative (L M Y : ℕ) (R : Finset ℕ) : Prop :=
  ∃ κ H : ℝ, 0 < κ ∧ κ ≤ varianceFloor L M ∧ 0 ≤ H ∧ 2*H ≤ L ∧
    2*H+1 < Rounded.oddLcm Y ∧ radius L H ≤ 1 ∧ 4 * (R.card : ℝ) * (radius L H)^3 ≤ 1 ∧
    High L (Rounded.oddLcm Y) R κ ∧ tailBudget L M (Rounded.oddLcm Y) R κ H < 1

def centered (p x : ℝ) : ℂ :=
  (1 - (p:ℂ)) * phase (-p*x) + (p:ℂ) * phase ((1-p)*x)

private theorem cos_half {t : ℝ} (h : |t| ≤ 1) : 1/2 ≤ cos t := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

private theorem sin_error {t r : ℝ} (h : |t| ≤ r) : |sin t - t| ≤ r^3/6 := by
  rw [abs_sub_comm]
  exact (Real.abs_sub_sin_le t).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 3) (by norm_num))

theorem centered_parts {p x r : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hx : |2*π*x| ≤ r) (hr : r ≤ 1) :
    1/2 ≤ (centered p x).re ∧ |(centered p x).im| ≤ r^3 / 6 := by
  let t := 2*π*x
  have hp := sub_nonneg.mpr h₁
  have hu : |-p*t| ≤ r := by
    rw [abs_mul,abs_neg,abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans hx
  have hv : |(1-p)*t| ≤ r := by
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hx
  unfold centered phase
  rw [show 2*π*(-p*x) = -p*t by unfold t; ring,
      show 2*π*((1-p)*x) = (1-p)*t by unfold t; ring]
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,Complex.one_im,Complex.add_im,Complex.sub_im,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sub_zero,zero_mul,add_zero]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (cos_half (hu.trans hr)) hp,
      mul_le_mul_of_nonneg_left (cos_half (hv.trans hr)) h₀]
  · rw [show (1-p)*sin (-p*t)+p*sin ((1-p)*t) =
        (1-p)*(sin (-p*t) - (-p*t)) + p*(sin ((1-p)*t) - (1-p)*t) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg h₀]
    linarith only [mul_le_mul_of_nonneg_left (sin_error hu) hp,
      mul_le_mul_of_nonneg_left (sin_error hv) h₀]

private theorem compare_norm {z : ℂ} {r : ℝ} (hre : 1/2 ≤ z.re)
    (him : |z.im| ≤ r^3/6) :
    ‖z - (‖z‖ : ℂ)‖ ≤ (2/3 * r^3) * ‖z‖ := by
  have hz : ‖z - (z.re : ℂ)‖ = |z.im| := by
    rw [show z - (z.re : ℂ) = z.im * Complex.I by apply Complex.ext <;> simp,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have ha := abs_norm_sub_norm_le z (z.re : ℂ)
  rw [hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ z.re by linarith)] at ha
  rw [show z - (‖z‖ : ℂ) = z - (z.re : ℂ) + ((z.re : ℂ) - (‖z‖ : ℂ)) by ring]
  refine (norm_add_le ..).trans ?_
  rw [hz, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,abs_sub_comm]
  have h := mul_le_mul_of_nonneg_left (hre.trans (Complex.re_le_norm z))
    (show 0 ≤ r^3 by linarith [abs_nonneg z.im])
  linarith

private theorem prod_compare {ε : ℝ} (f : ℕ → ℂ)
    (hf : ∀ n ∈ R, ‖f n - (‖f n‖ : ℂ)‖ ≤ ε * ‖f n‖) :
    ‖(∏ n ∈ R, f n) - (‖∏ n ∈ R, f n‖ : ℂ)‖ ≤
      (R.card : ℝ) * ε * ‖∏ n ∈ R, f n‖ := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := ih fun n hn => hf n (mem_insert_of_mem hn)
    let z := f a
    let w := ∏ n ∈ S, f n
    rw [prod_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,norm_mul,
      Complex.ofReal_mul,
      show z*w - (‖z‖ : ℂ)*(‖w‖ : ℂ) =
        (z - (‖z‖ : ℂ))*w + (‖z‖ : ℂ)*(w - (‖w‖ : ℂ)) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    have h1 := mul_le_mul_of_nonneg_right (hf a (mem_insert_self _ _)) (norm_nonneg w)
    have h2 := mul_le_mul_of_nonneg_left h (norm_nonneg z)
    unfold z w at *
    linarith only [h1,h2]

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem phase_sum (f : ℕ → ℝ) :
    phase (∑ n ∈ R, f n) = ∏ n ∈ R, phase (f n) := by
  induction R using Finset.induction_on with
  | empty => simp [phase]
  | @insert a S ha ih => rw [sum_insert ha, prod_insert ha, phase_add, ih]

private theorem centered_eq (p x : ℝ) :
    phase (-p*x) * (1 - (p:ℂ) + (p:ℂ) * phase x) = centered p x := by
  rw [centered,show (1-p)*x = -p*x + x by ring,phase_add]
  ring

private theorem target_phase [NeZero Q] {T : ℚ} {b : ℕ}
    (hb : (b : ℚ) = Q * T) (h : ZMod Q) :
    ZMod.stdAddChar (h * (-(b : ZMod Q))) = phase (-(h.valMinAbs : ℝ) * (T:ℝ)) := by
  have hq : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have eq : h * (-(b:ZMod Q)) = ((h.valMinAbs * -(b:ℤ) : ℤ) : ZMod Q) := by
    rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.coe_valMinAbs]
  have hb' := congrArg (fun r : ℚ => (r : ℂ)) hb
  push_cast at hb'
  rw [eq, ZMod.stdAddChar_coe, phase]
  congr 1
  push_cast
  rw [hb']
  field_simp

/-- Centering is exact because the target lies on the grid and is the tilted mean. -/
theorem response_centered [NeZero Q] {T : ℚ} {α : ℝ} {b : ℕ}
    (hd : ∀ n ∈ R, n ∣ Q) (hb : (b : ℚ) = Q * T)
    (hm : mean R α = (T:ℝ)) (h : ZMod Q) :
    response R α b h = ∏ n ∈ R, centered (prob α n) ((h.valMinAbs : ℝ) / n) := by
  rw [response,target_phase hb, ← hm, mean, mul_sum, phase_sum, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun n hn => ?_
  rw [phase_character h (hd n hn), show -(h.valMinAbs : ℝ) * (prob α n / n) =
    -prob α n * ((h.valMinAbs : ℝ) / n) by ring, centered_eq]

private theorem arc_bound {z : ℤ} {n : ℕ} (hn : L < n) (hz : (z.natAbs : ℝ) ≤ H) :
    |2 * π * ((z : ℝ) / n)| ≤ radius L H := by
  have hn' : (L:ℝ) + 1 ≤ n := by exact_mod_cast (show L+1 ≤ n from hn)
  have hn'' : 0 < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hz' : |(z:ℝ)| ≤ H := by
    rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hz
  have nn : 0 ≤ H := (abs_nonneg _).trans hz'
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * π),abs_div,abs_of_pos hn'',
    radius,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hz' hn''.le).trans
      (div_le_div_of_nonneg_left nn (by positivity) hn')) (by positivity)

/-- Nonnegativity at each frequency in the finite central window. -/
theorem response_nonneg [NeZero Q] {T : ℚ} {α : ℝ} {b : ℕ}
    (hd : ∀ n ∈ R, n ∣ Q) (hR : R ⊆ Ioc L M)
    (hb : (b : ℚ) = Q * T) (hm : mean R α = (T:ℝ))
    (hr : radius L H ≤ 1) (hc : 4 * (R.card : ℝ) * (radius L H)^3 ≤ 1)
    (h : ZMod Q) (hh : (h.valMinAbs.natAbs : ℝ) ≤ H) :
    0 ≤ (response R α b h).re := by
  rw [response_centered hd hb hm]
  let f := fun n : ℕ => centered (prob α n) ((h.valMinAbs : ℝ) / n)
  have hf (n : ℕ) (hn : n ∈ R) :
      ‖f n - (‖f n‖ : ℂ)‖ ≤ (2/3 * (radius L H)^3) * ‖f n‖ := by
    have hpos : 0 < odds α n := Real.exp_pos _
    have hp : 0 ≤ prob α n := by unfold prob; positivity
    have hp' : prob α n ≤ 1 := by
      unfold prob
      exact (div_le_one (by positivity)).mpr (by linarith)
    have ha := centered_parts hp hp' (arc_bound (mem_Ioc.mp (hR hn)).1 hh) hr
    exact compare_norm ha.1 ha.2
  let z := ∏ n ∈ R, f n
  have he : (R.card : ℝ) * (2/3 * (radius L H)^3) ≤ 1 := by linarith only [hc]
  have ha := (Complex.abs_re_le_norm (z - (‖z‖:ℂ))).trans (prod_compare f hf)
  rw [Complex.sub_re,Complex.ofReal_re] at ha
  change 0 ≤ z.re
  linarith only [neg_le_abs (z.re - ‖z‖),ha,mul_le_mul_of_nonneg_right he (norm_nonneg z)]

/-- The zero-frequency contribution alone is one. All other central terms
are nonnegative by cubic cancellation. -/
theorem major [NeZero Q] (hd : ∀ n ∈ R, n ∣ Q) (hR : R ⊆ Ioc L M)
    (hH : 0 ≤ H) (hr : radius L H ≤ 1) (hc : 4 * (R.card : ℝ) * (radius L H)^3 ≤ 1)
    (ht : tailBudget L M Q R κ H < 1) : Major L M Q R κ H := by
  intro T α b _ _ hb _ hm
  have key : (response R α b (0 : ZMod Q)).re = 1 := by
    simp [response]
  apply ht.trans_le
  rw [← key]
  refine single_le_sum (f := fun h : ZMod Q => (response R α b h).re)
    (fun h hh => response_nonneg hd hR hb hm hr hc h (mem_filter.mp hh).2) ?_
  simp [hH]

theorem minorMajor (hR : R ⊆ Ioc L M) (hd : ∀ n ∈ R, n ∣ Rounded.oddLcm Y)
    (h : quantitative L M Y R) : MinorMajor L M Y R := by
  let : NeZero (Rounded.oddLcm Y) := ⟨(Rounded.oddLcm_valid Y).1.ne'⟩
  obtain ⟨κ,H,hκ,hκ',hH,hL,hQ,hr,hc,hHigh,ht⟩ := h
  exact ⟨κ,H,hκ,hκ',hH,hL,hQ,hHigh,major hd hR hH hr hc ht⟩

end Paper287.MajorArc

end
