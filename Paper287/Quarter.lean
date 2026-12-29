import Paper287.Windows

/-! §2.2. Only the one-scale prime-supply assertion is external. -/

namespace Paper287
open Finset Filter Erdos287.Scheme2

/-- Quantified form of f(M) ≤ o(M), for the nonnegative errors below. -/
def Sublinear (f : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, f M ≤ δ * M

/-- A one-scale prime estimate at length h and integral threshold t.
This hypothesis is independent of the denominator sets. -/
structure ShortSupply (h t : ℕ → ℕ) (C : ℝ) : Prop where
  positive : 0 < C
  scale : ∀ᶠ M : ℕ in atTop, 0 < h M ∧ 0 < t M ∧
    (h M : ℝ) ≤ (t M : ℝ) * (C * Real.log M)
  short : Sublinear (fun M => h M)
  sparse : Sublinear (fun M => (badStarts M (h M) (t M)).card)

private theorem quarter_real {L M h t : ℕ} {A : Finset ℕ} {C : ℝ}
    (cv : Cover L M A) (hM : 4 ≤ M) (low : 2*L < M)
    (ht : 0 < t) (ht' : (h : ℝ) ≤ (t : ℝ) * (C * Real.log M)) :
    (M : ℝ) ≤ 4 * ((h : ℝ) * (highWalls M A).card) +
      (8 * (badStarts M h t).card + 4 * (h : ℝ) + 2) +
      4*C * (Real.log M * (exceptions M A).card) := by
  have r : (t : ℝ) * M ≤ 4 * (t : ℝ) * (h * ((highWalls M A).card : ℝ)) +
      t * (8 * ((badStarts M h t).card : ℝ) + 4*h + 2) +
      4 * (h : ℝ) * (exceptions M A).card := by
    exact_mod_cast robust_quarter cv hM low h t
  have s := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) (exceptions M A).card)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < t by exact_mod_cast ht)
  linarith only [r,s]

/-- The two 1/4-o(1) estimates. The quantifier order permits sparse
sequences of M, since the cover is needed only at the M in question. -/
theorem quarter_asymptotic {h t : ℕ → ℕ} {C : ℝ} (s : ShortSupply h t C)
    (A : ℕ → Finset ℕ)
    (r : Sublinear (fun M => Real.log M * (exceptions M (A M)).card))
    {c : ℝ} (hc : c < 1/4) :
    ∀ᶠ M : ℕ in atTop, ∀ L, Cover L M (A M) → 2*L < M →
      ∀ H : ℝ, (h M : ℝ) ≤ H →
        c * M ≤ H * (highWalls M (A M)).card ∧
        (∑ n ∈ Ioc L M, (1 : ℝ) / n) + 1/(M : ℝ) + c/H ≤
          2 * (∑ n ∈ A M, (1 : ℝ) / n) := by
  let δ := (1/4 - c) / 4
  have d : 0 < δ := by dsimp [δ]; linarith
  have cpos := s.positive
  have large : ∀ᶠ M : ℕ in atTop, 2 ≤ δ * M := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/δ))]
      with M hm
    exact (div_le_iff₀' d).mp hm
  filter_upwards [s.scale, s.sparse δ d, s.short δ d,
    r (δ/(4*C)) (by positivity), large, eventually_ge_atTop 4]
    with M scale sparse short ex big M4
  intro L cv low H len
  have hp : (0 : ℝ) < H := lt_of_lt_of_le (by exact_mod_cast scale.1) len
  have mp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have lo : c*M ≤ H * (highWalls M (A M)).card := by
    have charge := quarter_real cv M4 low scale.2.1 scale.2.2
    have err := mul_le_mul_of_nonneg_left ex (show 0 ≤ 4*C by positivity)
    rw [← mul_assoc (4*C) (δ/(4*C)), mul_div_cancel₀ _ (by positivity : 4*C ≠ 0)] at err
    have step := mul_le_mul_of_nonneg_right len
      (Nat.cast_nonneg (α := ℝ) (highWalls M (A M)).card)
    have keep : 0 ≤ δ * M := by positivity
    dsimp [δ] at sparse short err big keep
    linarith only [sparse,short,err,big,keep,step,charge]
  refine ⟨lo,?_⟩
  have bound : c/H ≤ (highWalls M (A M)).card / (M : ℝ) :=
    (div_le_div_iff₀ hp mp).mpr (by rwa [mul_comm _ H])
  have z := wall_mass cv (W := highWalls M (A M)) (filter_subset _ _)
  have a := (Rat.cast_le (K := ℝ)).mpr z
  push_cast at a
  exact (add_le_add_right bound _).trans a


private theorem ratio_algebra {m l d : ℝ} (mp : 0 < m) (lp : 0 < l)
    (d0 : 0 < d) (d1 : d ≤ 1) (size : Real.exp 2 ≤ d*m)
    (upper : Real.log ((m+1)/(l+1)) ≤ 2 - 2*d) :
    m/l ≤ Real.exp 2 * (1-d/2) := by
  have e : ((m+1)/(l+1)) * Real.exp (2*d) ≤ Real.exp 2 := by
    rw [← Real.exp_log (show 0 < (m+1)/(l+1) by positivity), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < l+1)] at e
  have step := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*d))
    (show 0 ≤ m+1 by positivity)
  have b : m*(1+d) ≤ Real.exp 2 * l := by linarith only [e,step,size,d0]
  have g : 1 ≤ (1+d)*(1-d/2) := by nlinarith [mul_nonneg d0.le (sub_nonneg.mpr d1)]
  rw [div_le_iff₀ lp]
  nlinarith only [mul_le_mul_of_nonneg_left g mp.le,
    mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ 1-d/2)]

/-- Power saving for every exceptional set. Any real comparison length H ≥ h
may be used, including M^(1/20+ε) when the prime input uses a shorter scale. -/
theorem exceptional_ratio {h t : ℕ → ℕ} {C : ℝ} (s : ShortSupply h t C) :
    ∀ᶠ M : ℕ in atTop, ∀ (L : ℕ) (A : Finset ℕ), 0 < L → Cover L M A →
      (∑ n ∈ A, (1 : ℚ) / n) = 1 → ∀ H : ℝ, (h M : ℝ) ≤ H →
        (M : ℝ) / L ≤ Real.exp 2 * (1 - 1/(32*H)) := by
  have exp2 := Real.exp_pos 2
  filter_upwards [s.scale,s.short (1/64) (by norm_num),
    s.short (1/(16*Real.exp 2)) (by positivity),s.sparse (1/64) (by norm_num),
    eventually_ge_atTop 64] with M sc hs small sparse M64
  intro L A Lpos cv mass H hH
  have mp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have lp : (0 : ℝ) < L := by exact_mod_cast Lpos
  have h1 : (1 : ℝ) ≤ h M := by exact_mod_cast (show 1 ≤ h M from sc.1)
  have hp : (0 : ℝ) < h M := by linarith
  let d := 1 / (16 * (h M : ℝ))
  have d0 : 0 < d := by unfold d; positivity
  have d1 : d ≤ 1 := by
    unfold d
    rw [div_le_iff₀ (by positivity : 0 < 16 * (h M : ℝ))]
    linarith
  have size : Real.exp 2 ≤ d*M := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : 0 < 16 * Real.exp 2)] at small
    unfold d
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : 0 < 16 * (h M : ℝ))]
    linarith
  have hh : 1 / (32*H) ≤ d/2 := by
    unfold d
    have Hpos := hp.trans_le hH
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) exp2.le)
  by_cases low : 2*L < M
  · refine ratio_algebra mp lp d0 d1 size ?_
    have sub : A ⊆ Ioc 0 M := fun _ hn =>
      mem_Ioc.mpr ⟨(Nat.zero_le L).trans_lt (mem_Ioc.mp (cv.inside hn)).1,
        (mem_Ioc.mp (cv.inside hn)).2⟩
    have charge := quarter_real cv (by omega) low sc.2.1 sc.2.2
    rw [exceptions_empty (by omega) sub mass, card_empty, Nat.cast_zero] at charge
    have inc : (M : ℝ) ≤ 8 * h M * ((highWalls M A).card : ℝ) := by
      have large : (64 : ℝ) ≤ M := by exact_mod_cast M64
      linarith only [large,charge,sparse,hs]
    have many : 2*d ≤ ((highWalls M A).card : ℝ) / M := by
      unfold d
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) mp]
      linarith only [inc]
    have budget := wall_mass cv (W := highWalls M A) (filter_subset _ _)
    rw [mass] at budget
    have a := (Rat.cast_le (K := ℝ)).mpr budget
    push_cast at a
    linarith only [(wall_ceiling cv mass).1,a,many,one_div_pos.mpr mp]
  · have m : (M : ℝ) / L ≤ 2 := by
      rw [div_le_iff₀ lp]
      exact_mod_cast le_of_not_gt low
    have bound : (4 : ℝ) ≤ Real.exp 2 := by
      have z := Real.add_one_le_exp 1
      rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith
    exact m.trans (by nlinarith [mul_le_mul_of_nonneg_left d1 exp2.le])

end Paper287
