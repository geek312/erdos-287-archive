import Erdos287.Scheme13ExpThird

/-! A denominator version of the local obstruction. Separate the multiples
of p before clearing their small cofactors. -/
namespace Erdos287.Scheme14
open Finset Erdos287GapTheory Filter Real
noncomputable section
set_option maxHeartbeats 1000000

def mass (S : Finset ℕ) : ℚ := ∑ n ∈ S, (n : ℚ)⁻¹

theorem div_source {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (h : p ∣ (mass S).den) :
    ∃ n ∈ S, p ∣ n := by
  induction S using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa [mass] using h)).elim
  | @insert a S ha ih =>
    rw [mass,sum_insert ha] at h
    rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _)) with g|g
    · refine ⟨a,mem_insert_self _ _,?_⟩
      rw [Rat.den_inv] at g
      split at g
      · exact (hp.not_dvd_one g).elim
      · simpa using g
    · obtain ⟨n,hn,hd⟩ := ih g
      exact ⟨n,mem_insert_of_mem hn,hd⟩

theorem div_total {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (h : p ∣ (mass (S.filter (fun n => p ∣ n))).den) : p ∣ (mass S).den := by
  let T := S.filter (fun n => ¬p ∣ n)
  have eq : mass (S.filter (fun n => p ∣ n)) = mass S - mass T := by
    apply eq_sub_of_add_eq
    exact sum_filter_add_sum_filter_not S _ _
  rw [eq] at h
  refine (hp.dvd_mul.mp (h.trans (Rat.sub_den_dvd _ _))).resolve_right (fun hd => ?_)
  obtain ⟨n,hn,hnd⟩ := div_source hp hd
  exact (mem_filter.mp hn).2 hnd

theorem div_of_numerator {p L t : ℕ} (hp : p.Prime) (y : ℚ)
    (ht : 0 < t) (h : t < p) (e : (t:ℚ) = p * L * y) : p ∣ y.den := by
  have s : (t:ℚ) * y.den = p * (L * (y.num:ℚ)) := by
    rw [e, mul_assoc _ y,Rat.mul_den_eq_num,mul_assoc]
  have s' : (t:ℤ) * y.den = p * (L * (y.num:ℤ)) := by exact_mod_cast s
  have d : (p:ℤ) ∣ (t:ℤ) * y.den := ⟨_,s'⟩
  exact (hp.dvd_mul.mp (show p ∣ t * y.den by exact_mod_cast d)).resolve_left
    (fun a => h.not_ge (Nat.le_of_dvd ht a))

/-- When the full cofactor numerator is smaller than p, cancellation
at p is impossible. No integrality assumption on the sum is needed. -/
theorem survives {p M : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) (hb : B (M / p) < p) :
    p ∣ (mass S).den ↔ ∃ n ∈ S, p ∣ n := by
  refine ⟨div_source hp, ?_⟩
  rintro ⟨n,hn,hd⟩
  let T := S.filter (fun m => p ∣ m)
  let V := T.image (fun m => m/p)
  let L := Nat.lcmUpto (M/p)
  have vsub : V ⊆ Icc 1 (M/p) := by
    intro j hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    obtain ⟨hh,hq⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hS m hh).1 hq) hp.pos,
      Nat.div_le_div_right (hS m hh).2⟩
  have hdv : ∀ j ∈ V, j ∣ L := fun _ hj => dvd_lcm (vsub hj)
  have small : ∑ j ∈ V, L/j < p :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg vsub (f:=fun j => L/j)
      (fun _ _ _ => Nat.zero_le _)) hb
  have pos : 0 < ∑ j ∈ V, L/j := sum_pos
    (fun j hj => Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) (hdv j hj))
      (mem_Icc.mp (vsub hj)).1)
    ⟨_,mem_image_of_mem _ (show n ∈ T from mem_filter.mpr ⟨hn,hd⟩)⟩
  apply div_total hp
  refine div_of_numerator (L:=L) hp (mass T) pos small ?_
  have inj : Set.InjOn (fun m => m/p) (↑T : Set ℕ) := by
    intro a ha b hb' e
    simpa [Nat.div_mul_cancel (mem_filter.mp ha).2,
      Nat.div_mul_cancel (mem_filter.mp hb').2] using congrArg (· * p) e
  rw [mass, mul_sum, Nat.cast_sum]
  dsimp only [V]
  rw [sum_image inj]
  apply sum_congr rfl
  intro m hm
  have hq := (mem_filter.mp hm).2
  have hv : m/p ∈ V := mem_image_of_mem _ hm
  have hq0 : m/p ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (vsub hv)).1
  have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.cast_div (hdv _ hv) (by exact_mod_cast hq0), Nat.cast_div hq p0]
  ring_nf
  simp [mul_comm,mul_left_comm]

def large (D M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (mass S).den.primeFactors.filter (fun p => M < D * p)

variable {D M b : ℕ} {S Z : Finset ℕ}

theorem in_large (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) {p n : ℕ} (hp : p.Prime)
    (h : M < D * p) (hb : B (M/p) < p) (hn : n ∈ S) (hd : p ∣ n) :
    p ∈ large D M S := mem_filter.mpr
  ⟨Nat.mem_primeFactors.mpr ⟨hp,(survives hp hS hb).mpr ⟨n,hn,hd⟩,
    (mass S).den_ne_zero⟩,h⟩


noncomputable def loss (M : ℕ) : ℝ := 1+log M


theorem slow {a : ℕ} (ha : 0 < a) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, loss M ^ a ≤ c * (M:ℝ)^ε := by
  have h := (isLittleO_log_rpow_atTop (div_pos he (Nat.cast_pos.mpr ha))).pow ha
  have hh := h.bound (by positivity : 0 < c / 2^a)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
    with M hM hg
  have hw : (0:ℝ) < M := (Real.exp_pos 1).trans_le hg
  have hl := (Real.le_log_iff_exp_le hw).mpr hg
  have hlog : 0 ≤ Real.log M := by linarith
  change ‖Real.log M ^ a‖ ≤ c / 2^a * ‖((M:ℝ)^(ε/(a:ℝ)))^a‖ at hM
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← Real.rpow_mul_natCast hw.le,div_mul_cancel₀ _ (by positivity : (a:ℝ) ≠ 0)] at hM
  calc
    _ ≤ (2 * Real.log M) ^ a := pow_le_pow_left₀ (by unfold loss; linarith)
      (by unfold loss; linarith) _
    _ ≤ 2^a * (c/2^a * (M:ℝ)^ε) := by rw [mul_pow]; gcongr
    _ = _ := by field_simp


theorem loss_one (N : ℕ) : 1 ≤ loss N := by
  rcases N with _|n
  · simp [loss]
  · exact le_add_of_nonneg_right (log_nonneg (by exact_mod_cast Nat.succ_pos n : (1:ℝ) ≤ ((n+1:ℕ):ℝ)))

theorem loss_pos (N : ℕ) : 0 < loss N := zero_lt_one.trans_le (loss_one N)

def Size (K : ℕ) (c : ℝ) (M n : ℕ) := c*M ≤ (n:ℝ)*loss M^(17*K)

theorem Size.weaken {K K' M n : ℕ} {c c' : ℝ} (h : Size K c M n)
    (hk : K ≤ K') (hc : c' ≤ c) : Size K' c' M n :=
  (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg M)).trans
    (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (loss_one M)
      (Nat.mul_le_mul_left _ hk)) (Nat.cast_nonneg _)))

theorem power_of_size {K : ℕ} {c ε : ℝ} (hk : 0 < K) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ n : ℕ, Size K c M n → (M:ℝ)^(1-ε) ≤ n := by
  filter_upwards [slow (a:=17*K) (by omega) he hc, eventually_gt_atTop 0] with M hm hp n hn
  have t : (0:ℝ) < M := by positivity
  rw [Real.rpow_sub t, Real.rpow_one, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hc
  exact hn.trans ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)).trans_eq (by ring))

end
end Erdos287.Scheme14
