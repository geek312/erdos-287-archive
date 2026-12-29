import verification.Scheme13IntervalIsolation

/-! The normalized minimum, arity and maximum of an exceptional
representation belong to one and the same interval, eventually. -/
namespace Erdos287.Scheme13Coordinates
open Filter Real Finset Scheme13IntervalIsolation Scheme11EntropyLock
noncomputable section
set_option maxHeartbeats 1500000
variable {M : ℕ} {A : Finset ℕ}

def scale := exp 1/(exp 1-1)

theorem large : 1 < exp 1 := by linarith [exp_one_gt_d9]

theorem positive : 0 < scale := div_pos (exp_pos _) (sub_pos.mpr large)

theorem arity_low (h : IsExceptionalSet A) :
    (exp 1-1)*((A.min' h.nonempty:ℝ)-1) < A.card := by
  let a := (A.min' h.nonempty:ℝ)-1
  let M := (A.max' h.nonempty:ℝ)
  have k := Scheme9Isolation.exact_quadratic_envelope h
  change exp 2 * a^2 < M*(2*a+2*A.card-M) at k
  rw [show exp 2 = exp 1*exp 1 by rw [← exp_add]; norm_num] at k
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ M by unfold M; positivity)
  change M*((exp 1-1)*a) < M*A.card
  linarith only [sq_nonneg (exp 1*a-M),k]

theorem normalized :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
      A.max' h.nonempty = M →
      Interval M (exp 1 * A.min' h.nonempty) ∧ Interval M (scale*A.card) ∧ Interval M M := by
  filter_upwards [unconditional_first_denominator_upper,unconditional_arity_upper,
    eventually_ge_atTop 3] with M u v ht A h eq
  have hp : 3 ≤ (M:ℝ) := by exact_mod_cast ht
  have ep := exp_pos 1
  have lp := log_nonneg (by linarith : 1 ≤ (M:ℝ))
  have ll := log_nonneg ((le_log_iff_exp_le (by linarith : 0 < (M:ℝ))).mpr
    (by linarith [exp_one_lt_d9] : exp 1 ≤ M))
  have a : exp 1 * A.min' h.nonempty ≤ M := by
    rw [mul_comm,← le_div_iff₀ ep]
    exact (u A h eq).trans (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (by positivity)))
  have k : (A.card:ℝ) ≤ M*(1-exp (-1)) :=
    (v A h eq).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (Nat.cast_nonneg M))
  have b : exp 1*((A.min' h.nonempty:ℝ)-1) ≤ exp 1*A.min' h.nonempty := by linarith
  refine ⟨⟨A,h,eq,b,a⟩,⟨A,h,eq,?_,?_⟩,⟨A,h,eq,b.trans a,le_rfl⟩⟩
  · rw [scale,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr large)]
    linarith only [mul_lt_mul_of_pos_left (arity_low h) ep]
  · rw [exp_neg] at k
    rw [scale,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr large)]
    have t := mul_le_mul_of_nonneg_left k ep.le
    field_simp at t
    linarith

def ExceptionalMin (a : ℕ) := ∃ A : Finset ℕ, ∃ h : IsExceptionalSet A, A.min' h.nonempty = a

def Represents (P : ℕ → Prop) (s : ℝ) :=
  0 < s ∧ ∀ᶠ n : ℕ in atTop, P n → ∃ M : ℕ, n ≤ M ∧ Interval M (s*n)

theorem minimum : Represents ExceptionalMin (exp 1) := by
  obtain ⟨Z,b⟩ := eventually_atTop.mp normalized
  refine ⟨exp_pos 1,?_⟩
  filter_upwards [eventually_ge_atTop Z] with n hn t
  obtain ⟨A,h,rfl⟩ := t
  have l := A.min'_le _ (A.max'_mem h.nonempty)
  exact ⟨_,l,(b _ (hn.trans l) A h rfl).1⟩

theorem arity : Represents ExceptionalArity scale := by
  obtain ⟨Z,b⟩ := eventually_atTop.mp normalized
  refine ⟨positive,?_⟩
  filter_upwards [eventually_ge_atTop Z] with n hn t
  obtain ⟨A,h,rfl⟩ := t
  have u := Scheme13AtThreshold.size h
  have p := h.two_le _ (A.min'_mem h.nonempty)
  have v : 2 ≤ (A.min' h.nonempty : ℝ) := by exact_mod_cast p
  have l : A.card ≤ A.max' h.nonempty :=
    by exact_mod_cast (show (A.card:ℝ) ≤ A.max' h.nonempty by linarith)
  exact ⟨_,l,(b _ (hn.trans l) A h rfl).2.1⟩

theorem maximum : Represents ExceptionalMax 1 := by
  refine ⟨one_pos,?_⟩
  filter_upwards [normalized] with n hn t
  obtain ⟨A,h,eq⟩ := t
  exact ⟨n,le_rfl,by rw [one_mul]; exact (hn A h eq).2.2⟩

variable {P Q : ℕ → Prop} {r R s t : ℝ}

theorem mixed (p : Represents P s) (q : Represents Q t) (sep : Isolated r R) :
    ∃ Z : ℕ, ∀ n ≥ Z, ∀ m ≥ Z, r*(s*n) ≤ t*m → t*m ≤ R*(s*n) →
      ¬ (P n ∧ Q m) := by
  obtain ⟨Z,h⟩ := sep
  obtain ⟨U,a⟩ := eventually_atTop.mp p.2
  obtain ⟨V,b⟩ := eventually_atTop.mp q.2
  refine ⟨max Z (max U V),?_⟩
  rintro n hn m hm lo hi ⟨l,u⟩
  obtain ⟨X,nx,ax⟩ := a n (by omega) l
  obtain ⟨Y,my,by'⟩ := b m (by omega) u
  exact h X (by omega) Y (by omega) _ _ ax by' lo hi

def Isolation (P : ℕ → Prop) (r R : ℝ) :=
  ∃ Z : ℕ, ∀ n ≥ Z, ∀ m : ℕ, r*n ≤ m → (m:ℝ) ≤ R*n → ¬ (P n ∧ P m)

theorem same (p : Represents P s) (hr : 1 ≤ r) (sep : Isolated r R) :
    Isolation P r R := by
  obtain ⟨Z,h⟩ := mixed p p sep
  refine ⟨Z,fun n hn m lo hi => h n hn m ?_ ?_ ?_⟩
  · have v := (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) n) hr).trans lo
    exact hn.trans (by exact_mod_cast v)
  · linarith only [mul_le_mul_of_nonneg_left lo p.1.le]
  · linarith only [mul_le_mul_of_nonneg_left hi p.1.le]

theorem arity_isolation (hr : 3/exp 1 < r) (hR : r < R) : Isolation ExceptionalArity r R :=
  same arity (le_trans ((le_div_iff₀ (exp_pos 1)).mpr (by linarith [exp_one_lt_d9])) hr.le)
    (unconditional hr hR)

theorem minimum_isolation (hr : 3/exp 1 < r) (hR : r < R) : Isolation ExceptionalMin r R :=
  same minimum (le_trans ((le_div_iff₀ (exp_pos 1)).mpr (by linarith [exp_one_lt_d9])) hr.le)
    (unconditional hr hR)


end
end Erdos287.Scheme13Coordinates
