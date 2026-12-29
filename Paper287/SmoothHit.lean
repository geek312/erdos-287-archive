import Paper287.Completion
import Paper287.Tilted
import Paper287.Transfer

/-!
# From finite Fourier bounds to exact smooth-lattice hits

For the reservoir step in Section 5, only existence of a subset is needed.
The frequency bounds below are finite inequalities. All frequencies use
the representative in (-Q/2,Q/2], including in the high-frequency test.
-/

noncomputable section
namespace Paper287.SmoothHit

open Finset Real Paper287.Layers Paper287.Tilted Paper287.Completion

variable {Q L M Y : ℕ} {R : Finset ℕ} {κ H : ℝ}

def phase (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

theorem phase_character [NeZero Q] (h : ZMod Q) {n : ℕ} (hd : n ∣ Q) :
    ZMod.stdAddChar (h * ((Q / n : ℕ) : ZMod Q)) =
      phase ((h.valMinAbs : ℝ) / n) := by
  have hq : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have eq : h * ((Q / n : ℕ) : ZMod Q) =
      ((h.valMinAbs * ((Q / n : ℕ) : ℤ) : ℤ) : ZMod Q) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.coe_valMinAbs]
  rw [eq, ZMod.stdAddChar_coe, phase]
  congr 1
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_div_charZero hd]
  push_cast
  field_simp

private theorem one_sub_cos (x : ℝ) :
    8 * phaseDist x ^ 2 ≤ 1 - cos (2 * π * x) := by
  let t := π * (x - round x)
  have hπ := Real.pi_pos
  have h : |t| ≤ π / 2 := by
    unfold t
    rw [abs_mul,abs_of_pos hπ]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round x) hπ.le).trans_eq (by ring)
  have eq : 2 / π * |t| = 2 * phaseDist x := by
    unfold t phaseDist
    rw [abs_mul,abs_of_pos hπ]
    field_simp
  have hs := Real.mul_abs_le_abs_sin h
  rw [eq] at hs
  have hs' := pow_le_pow_left₀ (show 0 ≤ 2 * phaseDist x by unfold phaseDist; positivity) hs 2
  rw [sq_abs] at hs'
  have he : cos (2 * t) = cos (2 * π * x) := by
    rw [show 2 * t = 2 * π * x - round x * (2 * π) by unfold t; ring,
      Real.cos_sub_int_mul_two_pi]
  rw [← he,Real.cos_two_mul_eq_one_sub]
  linarith

private theorem bernoulli_norm (p x : ℝ) :
    ‖1 - (p : ℂ) + (p : ℂ) * phase x‖ ^ 2 =
      1 - 2 * p * (1-p) * (1 - cos (2 * π * x)) := by
  simp only [phase,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,
    Complex.one_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.one_im,
    Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination p ^ 2 * Real.sin_sq_add_cos_sq (2 * π * x)

theorem bernoulli_bound (x p : ℝ) (hk : 0 < κ) (hp : κ ≤ p * (1-p)) :
    ‖1 - (p : ℂ) + (p : ℂ) * phase x‖ ≤ exp (-8 * κ * phaseDist x ^ 2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (exp_pos _).le).mp
  rw [bernoulli_norm, sq, ← Real.exp_add]
  apply le_trans _ (Real.add_one_le_exp _)
  have h₁ := mul_le_mul_of_nonneg_left (one_sub_cos x) (hk.le.trans hp)
  have h₂ := mul_le_mul_of_nonneg_right hp (sq_nonneg (phaseDist x))
  linarith only [h₁,h₂]

/-- The exact constant eight from the Fourier decay estimate in Section 3. -/
theorem response_bound [NeZero Q] {α : ℝ} (hd : ∀ n ∈ R, n ∣ Q)
    (hk : 0 < κ) (hp : ∀ n ∈ R, κ ≤ prob α n * (1 - prob α n))
    (b : ℕ) (h : ZMod Q) :
    ‖response R α b h‖ ≤ exp (-8 * κ * energy R h.valMinAbs) := by
  rw [response,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul,
    norm_prod,energy,mul_sum,Real.exp_sum]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun n hn => ?_
  rw [phase_character h (hd n hn)]
  exact bernoulli_bound _ _ hk (hp n hn)

private theorem abs_lift (h : ℤ) : (h.natAbs : ℝ) = |(h : ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

/-- Medium frequencies need no supply estimate. No phase wraps on this arc. -/
theorem medium_energy (hR : R ⊆ Ioc L M) (hH : 0 ≤ H)
    (z : ℤ) (lo : H < (z.natAbs : ℝ)) (hi : 2 * z.natAbs ≤ L) :
    (R.card : ℝ) * (H / M)^2 ≤ energy R z := by
  rw [← nsmul_eq_mul, ← sum_const, energy]
  apply sum_le_sum
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hR hn)
  have pn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 2 * (z.natAbs : ℝ) < n :=
    by exact_mod_cast (show 2 * z.natAbs < n by omega)
  have small : |(z : ℝ) / n| < 1 / 2 := by
    rw [abs_div, abs_of_pos pn, ← abs_lift, div_lt_iff₀ pn]
    linarith
  have hr : round ((z : ℝ) / n) = 0 :=
    round_eq_zero_iff.mpr ⟨(abs_lt.mp small).1.le,(abs_lt.mp small).2⟩
  rw [phaseDist,hr,Int.cast_zero,sub_zero,abs_div,abs_of_pos pn,← abs_lift]
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_of_nonneg_left hH pn (Nat.cast_le.mpr h₂)).trans
      (div_le_div_of_nonneg_right lo.le pn.le)) _

private theorem mid_card [NeZero Q] (U : Finset (ZMod Q))
    (hu : ∀ h ∈ U, 2 * h.valMinAbs.natAbs ≤ L) : U.card ≤ L+1 := by
  let J := Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)
  have card : J.card ≤ L+1 := by
    unfold J
    rw [Int.card_Icc]
    omega
  refine (card_le_card_of_injOn (fun h : ZMod Q => h.valMinAbs) ?_ ?_).trans card
  · intro h hh
    have := hu h hh
    exact mem_Icc.mpr (by dsimp; omega)
  · intro x _ y _ e
    have hx := congrArg (fun t : ℤ => (t : ZMod Q)) e
    simpa only [ZMod.coe_valMinAbs] using hx

/-- Uniform lower bound for the Bernoulli variances at the bounded tilt. -/
def varianceFloor (L M : ℕ) : ℝ :=
  ((1 + exp ((M : ℝ) * log 3 / ((L : ℝ)+1)))⁻¹)^2

theorem prob_lower {α : ℝ} (hα : |α| ≤ M * log 3) {n : ℕ} (hn : L < n) :
    varianceFloor L M ≤ prob α n * (1 - prob α n) := by
  let f := (1 + exp ((M : ℝ) * log 3 / ((L : ℝ)+1)))⁻¹
  have fp : 0 ≤ f := by unfold f; positivity
  have pn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn' : (L : ℝ) + 1 ≤ n := by exact_mod_cast (show L + 1 ≤ n from hn)
  have lower (x : ℝ) (hx : x ≤ M * log 3) : f ≤ prob x n := by
    rw [prob_eq]
    unfold f
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact add_le_add_right (Real.exp_le_exp.mpr
        ((div_le_div_of_nonneg_right hx pn.le).trans
          (div_le_div_of_nonneg_left ((abs_nonneg α).trans hα) (by positivity) hn'))) 1
  have eq : 1 - prob α n = prob (-α) n := by
    rw [prob_eq,prob_eq,neg_div,exp_neg]
    have h := exp_pos (α/n)
    field_simp
    ring
  rw [eq,varianceFloor,sq]
  have h := lower α ((le_abs_self α).trans hα)
  exact mul_le_mul h (lower (-α) ((neg_le_abs α).trans hα)) fp (fp.trans h)

/-- A single energy condition on the high arc. -/
def High (L Q : ℕ) (R : Finset ℕ) (κ : ℝ) : Prop :=
  ∀ z : ℤ, L < 2 * z.natAbs → 2 * z.natAbs ≤ Q → log Q / (4 * κ) ≤ energy R z

/-- Lemma 3.3 supplies the high arc from the candidate counts and loss budget. -/
theorem high_of_supply {D : ℝ} {t K : ℕ} {B T : Finset ℕ}
    (hD : 0 < D) (ht : 0 < t) (hT : ∀ m ∈ T, 0 < m ∧ m ≤ L)
    (hsupply : ∀ m ∈ T, ∀ q : ℕ, q.Prime → Odd q → q ≤ Y →
      K ≤ (candidates (R ∪ B) D (Rounded.oddLcm Y) m q).card)
    (hdiv : ∀ n ∈ R ∪ B, n ≠ 0 ∧ n.divisors.card ≤ t)
    (hsize : (B.card + 16 * D ^ 2 * (Real.log (Rounded.oddLcm Y) / (4 * κ))) * t ≤
      (T.card : ℝ) * K) : High L (Rounded.oddLcm Y) R κ :=
  fun _ hl hu => high_frequency rfl hD ht hT hl hu hsupply hdiv hsize

def tailBudget (L M Q : ℕ) (R : Finset ℕ) (κ H : ℝ) : ℝ :=
  ((L : ℝ)+1) * exp (-8 * κ * ((R.card : ℝ) * (H/M)^2)) + 1 / Q

private theorem high_exp [NeZero Q] (hk : 0 < κ) (h : High L Q R κ)
    (x : ZMod Q) (hx : L < 2 * x.valMinAbs.natAbs) :
    exp (-8 * κ * energy R x.valMinAbs) ≤ 1 / (Q : ℝ)^2 := by
  have hq : 0 < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have he := h x.valMinAbs hx (by have := x.natAbs_valMinAbs_le; omega)
  have hh := (div_le_iff₀ (by positivity : 0 < 4 * κ)).mp he
  have eq : 1 / (Q : ℝ)^2 = exp (-(log Q + log Q)) := by
    rw [exp_neg,exp_add,exp_log hq,sq,one_div]
  rw [eq,exp_le_exp]
  linarith

/-- The total error outside the central arc, with the medium and high
frequencies counted separately. -/
theorem tail_bound [NeZero Q] {α : ℝ} (hd : ∀ n ∈ R, n ∣ Q)
    (hR : R ⊆ Ioc L M) (hα : |α| ≤ M * log 3)
    (hk : 0 < κ) (hk' : κ ≤ varianceFloor L M) (hH : 0 ≤ H)
    (high : High L Q R κ) (b : ℕ) :
    ∑ h : ZMod Q with ¬ (h.valMinAbs.natAbs : ℝ) ≤ H, ‖response R α b h‖ ≤
      tailBudget L M Q R κ H := by
  let U := univ.filter (fun h : ZMod Q => ¬ (h.valMinAbs.natAbs : ℝ) ≤ H)
  let mid := fun h : ZMod Q => 2 * h.valMinAbs.natAbs ≤ L
  have hp (n) (hn : n ∈ R) := hk'.trans (prob_lower hα (mem_Ioc.mp (hR hn)).1)
  have normBound := response_bound hd hk hp b
  have hq : 0 < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  rw [← sum_filter_add_sum_filter_not U mid,tailBudget]
  apply add_le_add
  · let K := exp (-8 * κ * ((R.card : ℝ) * (H/M)^2))
    have hc : (U.filter mid).card ≤ L+1 := mid_card _ (fun _ h => (mem_filter.mp h).2)
    have hc' : ((U.filter mid).card : ℝ) ≤ (L : ℝ)+1 := by exact_mod_cast hc
    calc
      _ ≤ ∑ _ ∈ U.filter mid, K := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hu,hm⟩ := mem_filter.mp hx
        have lo := lt_of_not_ge (mem_filter.mp hu).2
        exact (normBound x).trans (exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (medium_energy hR hH _ lo hm) (by linarith)))
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc' (exp_pos _).le
  · let V := U.filter (fun x => ¬ mid x)
    have hc : V.card ≤ Q := by simpa only [ZMod.card] using card_le_univ V
    calc
      _ ≤ ∑ _ ∈ V, 1 / (Q : ℝ)^2 := by
        refine sum_le_sum fun x hx =>
          (normBound x).trans (high_exp hk high x (lt_of_not_ge (mem_filter.mp hx).2))
      _ = (V.card : ℝ) * (1 / (Q : ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ Q * (1 / (Q : ℝ)^2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
      _ = _ := by field_simp

/-- The central frequencies need only dominate the explicit tail estimate.
The saddle equation is imposed at each admissible grid point. -/
def Major (L M Q : ℕ) [NeZero Q] (R : Finset ℕ) (κ H : ℝ) : Prop :=
  ∀ (T : ℚ) (α : ℝ) (b : ℕ), mass R / 4 ≤ T → T ≤ 3 * mass R / 4 →
    (b : ℚ) = Q * T → |α| ≤ M * log 3 → mean R α = (T : ℝ) →
    tailBudget L M Q R κ H <
      ∑ h : ZMod Q with (h.valMinAbs.natAbs : ℝ) ≤ H, (response R α b h).re

/-- Independent finite Fourier hypotheses for the existence part of Theorem 1.1.
Neither the number of solutions nor a full Fourier sum enters these hypotheses. -/
def MinorMajor (L M Y : ℕ) (R : Finset ℕ) : Prop :=
  letI : NeZero (Rounded.oddLcm Y) := ⟨(Rounded.oddLcm_valid Y).1.ne'⟩
  ∃ κ H : ℝ, 0 < κ ∧ κ ≤ varianceFloor L M ∧ 0 ≤ H ∧ 2*H ≤ L ∧ 2*H+1 < Rounded.oddLcm Y ∧
    High L (Rounded.oddLcm Y) R κ ∧ Major L M (Rounded.oddLcm Y) R κ H

private theorem real_pos [NeZero Q] {α : ℝ} {b : ℕ}
    (hd : ∀ n ∈ R, n ∣ Q) (hR : R ⊆ Ioc L M) (hα : |α| ≤ M * log 3)
    (hk : 0 < κ) (hk' : κ ≤ varianceFloor L M) (hH : 0 ≤ H)
    (high : High L Q R κ)
    (central : tailBudget L M Q R κ H <
      ∑ h : ZMod Q with (h.valMinAbs.natAbs : ℝ) ≤ H, (response R α b h).re) :
    0 < (∑ h : ZMod Q, response R α b h).re := by
  let a := fun h : ZMod Q => (h.valMinAbs.natAbs : ℝ) ≤ H
  rw [Complex.re_sum, ← sum_filter_add_sum_filter_not univ a]
  have low :
      -(∑ h : ZMod Q with ¬ a h, (response R α b h).re) ≤ tailBudget L M Q R κ H := by
    rw [← sum_neg_distrib]
    exact (sum_le_sum fun x _ =>
      (neg_le_abs (response R α b x).re).trans (Complex.abs_re_le_norm _)).trans
        (tail_bound hd hR hα hk hk' hH high b)
  exact neg_lt_iff_pos_add.mp (low.trans_lt central)

/-- Taking the real part of the inversion identity suffices for existence. -/
theorem hit_of_positive [NeZero Q] {T : ℚ} {b : ℕ} {α : ℝ}
    (hd : ∀ n ∈ R, n ∣ Q) (hsmall : mass R < 1) (ht : T ≤ mass R)
    (hb : (b : ℚ) = Q * T) (hp : 0 < (∑ h : ZMod Q, response R α b h).re) :
    ∃ U ⊆ R, mass U = T := by
  have hz : 0 < partition R α := prod_pos fun _ _ => by unfold odds; positivity
  have hq : 0 < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have eq := congrArg Complex.re (inversion hd hsmall ht hb α)
  have e : (partition R α : ℂ) / Q = ((partition R α / (Q : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e, Complex.mul_re, Complex.mul_re] at eq
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] at eq
  have hp' := mul_pos (div_pos hz hq) hp
  rw [← eq] at hp'
  have count : 0 < (solutions R T).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at hp'
    exact (lt_irrefl _) hp'
  obtain ⟨U,hU⟩ := card_pos.mp count
  exact ⟨U,mem_powerset.mp (mem_filter.mp hU).1,(mem_filter.mp hU).2⟩

/-- Smooth-lattice existence for all targets used by the weighted construction.
The tilt is obtained internally from the central-half inequalities. -/
theorem hits (hne : R.Nonempty) (hR : R ⊆ Ioc L M) (hd : ∀ n ∈ R, n ∣ Rounded.oddLcm Y)
    (hsmall : mass R < 1) (h : MinorMajor L M Y R) :
    Transfer.Hits Y R (mass R) := by
  let _ : NeZero (Rounded.oddLcm Y) := ⟨(Rounded.oddLcm_valid Y).1.ne'⟩
  obtain ⟨κ,H,hk,hk',hH,_,_,high,major⟩ := h
  intro T hl hu grid
  have hsub : R ⊆ Ioc 0 M := by
    intro n hn
    have := mem_Ioc.mp (hR hn)
    exact mem_Ioc.mpr (by omega)
  have hmass : 0 ≤ mass R := sum_nonneg fun _ _ => by positivity
  have ht : 0 ≤ T := by linarith
  have htl := (Rat.cast_le (K := ℝ)).mpr hl
  have htu := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at htl htu
  obtain ⟨α,hα,hm,_⟩ := unique_tilt (T := T) hne hsub htl htu
  obtain ⟨z,hz⟩ := grid
  have hzp : 0 ≤ z := by
    have nz : (0 : ℚ) ≤ z := by rw [← hz]; positivity
    exact_mod_cast nz
  have hb : (z.toNat : ℚ) = Rounded.oddLcm Y * T := by
    rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hzp]
  exact hit_of_positive hd hsmall (by linarith) hb
    (real_pos hd hR hα hk hk' hH high (major T α z.toNat hl hu hb hα hm))

end Paper287.SmoothHit

end
