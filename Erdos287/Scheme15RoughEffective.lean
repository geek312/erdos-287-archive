import Erdos287.Scheme15RoughPerron

/-! Finite covariance bounds with explicit norm and divisor costs. -/
namespace Erdos287.Scheme15Rough
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {X r s F h k H : ℕ} {V T δ : ℝ}
variable {f : Fin k → Factor} [NeZero F]

theorem moment_le [NeZero h] (a : (ZMod F)ˣ) (χ : DirichletCharacter ℂ h)
    (small : k ≤ 8) (hi : (∏ i, ((f i).hi:ℝ)) ≤ V) (ht : 1 ≤ T)
    (bound : ∀ ψ : DirichletCharacter ℂ F, ∀ i,
      ‖interval X r (f i) χ ψ‖ ≤ √((f i).hi:ℝ) * T^3) :
    ‖moment X r f a χ‖ ≤ √V * T^24 := by
  refine fixed_class_le X r f a χ (fun ψ => ?_)
  rw [norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => bound ψ i)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,
    ← Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_sqrt hi)
    (pow_le_pow_right₀ ht (by omega)) (by positivity) (by positivity)

theorem covariance_le [NeZero h] (a : (ZMod F)ˣ)
    (small : k ≤ 8) (hi : (∏ i, ((f i).hi:ℝ)) ≤ V) (ht : 1 ≤ T)
    (bound : ∀ (χ : DirichletCharacter ℂ h), χ ≠ 1 → ∀ ψ : DirichletCharacter ℂ F, ∀ i,
      ‖interval X r (f i) χ ψ‖ ≤ √((f i).hi:ℝ) * T^3 ∧
      ‖interval X s (f i) χ ψ‖ ≤ √((f i).hi:ℝ) * T^3) :
    ‖covariance X f r s a h‖ ≤ V * T^48 := by
  have hb : Scheme7.ShortTwistBounds (n:=h) (classes X r f a) (classes X s f a)
      (√V * T^24) := by
    intro χ ne
    constructor
    · have hm := moment_le a χ⁻¹ small hi ht
        (fun ψ i => (bound χ⁻¹ (inv_ne_one.mpr ne) ψ i).1)
      simpa only [moment,MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit] using hm
    · exact moment_le a χ small hi ht (fun ψ i => (bound χ ne ψ i).2)
  have hV : 0 ≤ V := (prod_nonneg fun _ _ => Nat.cast_nonneg _).trans hi
  unfold covariance
  rw [dif_pos (NeZero.ne h)]
  refine (Scheme7.centeredVariance_le hb).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hV,← pow_mul]

omit [NeZero F] in
theorem average_le (a : (ZMod F)ˣ) {C : ℕ}
    (dv : ∀ h : ℕ, h ≤ H → (h.divisors.card:ℝ)^C ≤ T)
    (b : ∀ h : ℕ, 1 ≤ h → h ≤ H → h.Coprime F →
      ‖covariance X f r s a h‖ ≤ V * T^48)
    (v : 0 ≤ V) (t : 0 ≤ T) :
    average X f H r s a C ≤ H * (T * (V * T^48)) := by
  let S := (Icc 1 H).filter (fun h => h.Coprime F)
  have card : S.card ≤ H := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    simp
  refine (sum_le_sum (s:=S) (g:=fun _ => T * (V * T^48)) ?_).trans ?_
  · intro h hh
    obtain ⟨hh,hc⟩ := mem_filter.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hh
    exact mul_le_mul (dv h hu) (b h hl hu hc) (norm_nonneg _) t
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

/-- Finite statement with explicit onset and three elementary size checks. -/
theorem effective {onset : ℕ → ℝ → ℕ} {A C : ℕ}
    (g : Scheme7.DirichletGRH) (p : RoughPerron onset)
    (dp : 0 < δ) (du : δ < 1)
    (xp : 1 ≤ X) (start : onset F (δ/64) ≤ X)
    (large : 10 ≤ (X:ℝ)^(δ/64))
    (logs : (1+log X)^A ≤ (X:ℝ)^(δ/64))
    (dv : ∀ h : ℕ, h ≤ X → (h.divisors.card:ℝ)^C ≤ (X:ℝ)^(δ/64)) :
    Bound F δ A C 1 X := by
  intro k f V H r s a adm
  obtain ⟨small,limits,hi,vu,hv,rl,ru,sl,su⟩ := adm
  let T := (X:ℝ)^(δ/64)
  have ep : 0 < δ/64 := by positivity
  have eu : δ/64 < 1/4 := by linarith
  have t : 1 ≤ T := by unfold T; linarith
  have x : (1:ℝ) ≤ X := by exact_mod_cast xp
  have v : 0 ≤ V := (prod_nonneg fun _ _ => Nat.cast_nonneg _).trans hi
  have hx : H ≤ X := by
    have hle : (H:ℝ) ≤ H * (X:ℝ)^δ :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow x dp.le)
    exact_mod_cast hle.trans (hv.trans vu)
  have tw := p F (δ/64) ep eu X start (strip_of_grh g F X)
  have b : ∀ h : ℕ, 1 ≤ h → h ≤ H → h.Coprime F →
      ‖covariance X f r s a h‖ ≤ V * T^48 := by
    intro h hl hu hc
    let _ : NeZero h := ⟨by omega⟩
    refine covariance_le a small hi t (fun χ ne ψ i => ?_)
    obtain ⟨fl,fh,fu⟩ := limits i
    have base := tw h (hu.trans hx) hc χ ψ ne
    exact ⟨interval_le ep (by linarith) large fl fh fu (base r rl ru (f i) fl fh fu),
      interval_le ep (by linarith) large fl fh fu (base s sl su (f i) fl fh fu)⟩
  have l : 0 < 1 + log X := by linarith [Real.log_nonneg x]
  have eq : T^64 = (X:ℝ)^δ := by
    unfold T
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [one_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ H * (T * (V * T^48)) * T :=
      mul_le_mul (average_le a (fun h hu => dv h (hu.trans hx)) b v (by linarith)) logs
        (by positivity) (by positivity)
    _ = H * T^50 * V := by ring
    _ ≤ H * T^64 * V := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t (by decide)) (by positivity)) v
    _ ≤ V^2 := by rw [eq,sq]; exact mul_le_mul_of_nonneg_right hv v

end
end Erdos287.Scheme15Rough
