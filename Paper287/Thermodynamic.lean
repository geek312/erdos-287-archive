import Paper287.Pressure
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Real.Sqrt

/-!
# Zeroth-order thermodynamic limit

For monotone fugacities, bounds on both coordinates of the transfer vector
telescope. The comparison with the product of the local Perron eigenvalues
costs at most one endpoint factor per free run, without differentiating.
-/

noncomputable section
namespace Paper287.Thermodynamic
open Finset Real Filter Topology Paper287.Chains Paper287.Pressure

def mu (v : ℝ) : ℝ := (1 + √(1 + 4*v)) / 2
def density (b x : ℝ) : ℝ := log (mu (exp (-b / x)))
def limit (c b : ℝ) : ℝ := ∫ x in c..1, density b x

theorem mu_ge {v : ℝ} (hv : 0 ≤ v) : 1 ≤ mu v := by
  unfold mu
  linarith [Real.one_le_sqrt.mpr (show 1 ≤ 1 + 4*v by linarith)]

theorem mu_mono : Monotone mu := by
  intro x y h
  unfold mu
  linarith [Real.sqrt_le_sqrt (show 1 + 4*x ≤ 1+4*y by linarith)]

theorem mu_eq {v : ℝ} (hv : 0 ≤ v) : mu v * (mu v - 1) = v := by
  unfold mu
  linarith [Real.sq_sqrt (show 0 ≤ 1 + 4*v by linarith)]

private theorem Z_pos {u : ℕ → ℝ} (h : ∀ n, 0 < u n) (S : Finset ℕ) :
    0 < Z u S :=
  sum_pos (fun _ _ => prod_pos fun i _ => h i) ⟨∅, by simp [mem_deletions]⟩

private def Up (C r P A B : ℝ) : Prop :=
  r * P ≤ C * A ∧ A ≤ C * P ∧ P ≤ C * B ∧ r * B ≤ C * P

private def Down (r P A B : ℝ) : Prop :=
  P ≤ A ∧ A ≤ r * P ∧ B ≤ P ∧ P ≤ r * B

private theorem up_step {u r q C P A B : ℝ}
    (hu : 0 ≤ u) (hr : 1 ≤ r) (hrq : r ≤ q) (h : r*(r-1) = u)
    (hp : 0 ≤ P) (hb : 0 ≤ B) (hi : Up C q P A B) :
    Up C r (r*P) (A+u*B) A := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hi
  have ha := (mul_le_mul_of_nonneg_right hrq hp).trans h₁
  have hd := (mul_le_mul_of_nonneg_right hrq hb).trans h₄
  refine ⟨?_,?_,ha,?_⟩
  · linarith [mul_le_mul_of_nonneg_left h₃ hu, congrArg (· * P) h]
  · linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hr), congrArg (· * B) h]
  · linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ r by linarith)]

private theorem down_step {u r q P A B : ℝ}
    (hu : 0 ≤ u) (hr : 1 ≤ r) (hrq : q ≤ r) (h : r*(r-1) = u)
    (hp : 0 ≤ P) (hb : 0 ≤ B) (hi : Down q P A B) :
    Down r (r*P) (A+u*B) A := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hi
  have ha := h₂.trans (mul_le_mul_of_nonneg_right hrq hp)
  have hd := h₄.trans (mul_le_mul_of_nonneg_right hrq hb)
  refine ⟨?_,?_,ha,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hr), congrArg (· * B) h]
  · linarith [mul_le_mul_of_nonneg_left h₃ hu, congrArg (· * P) h]
  · exact mul_le_mul_of_nonneg_left h₁ (by linarith)

theorem interval_comparison (u : ℕ → ℝ) (hu : ∀ n, 0 < u n) {l : ℕ} {C : ℝ}
    (bound : ∀ n ≥ l, mu (u n) ≤ C)
    (mono : MonotoneOn u (Set.Ici l) ∨ AntitoneOn u (Set.Ici l))
    (a b : ℕ) (ha : l ≤ a) :
    |log (Z u (Ico a b)) - ∑ n ∈ Ico a b, log (mu (u n))| ≤ log C := by
  let r := fun i => mu (u i)
  have hr (i) : 1 ≤ r i := mu_ge (hu i).le
  have rp (i) : 0 < r i := lt_of_lt_of_le zero_lt_one (hr i)
  have hC := (hr a).trans (bound a ha)
  have cp := (rp a).trans_le (bound a ha)
  by_cases hab : a ≤ b
  · let P := fun j => ∏ i ∈ Ico j b, r i
    let z := fun j => Z u (Ico j b)
    have hp (i) : 0 < P i := prod_pos fun j _ => rp j
    have hz (i) : 0 < z i := Z_pos hu _
    have aux : ∀ i ≤ b, (l ≤ i → Up C (r i) (P i) (z i) (z (i+1))) ∨ (l ≤ i → Down (r i) (P i) (z i) (z (i+1))) := by
      have step (i : ℕ) (hi : i < b) : P i = r i * P (i+1) :=
        prod_eq_prod_Ico_succ_bot hi r
      have step' (i : ℕ) (hi : i < b) : z i = z (i+1) + u i * z (i+2) := Z_step u hi
      intro i hi
      rcases mono with inc | dec
      · left
        induction hi using Nat.decreasingInduction with
        | self =>
          intro h₀
          simp [Up,P,z,hC,show r b ≤ C from bound _ h₀]
        | of_succ j hj ih =>
          intro h₀
          rw [step _ hj, step' _ hj]
          exact up_step (hu j).le (hr j)
            (mu_mono (inc h₀ (show l ≤ j+1 by omega) (Nat.le_succ j)))
            (mu_eq (hu j).le) (hp _).le (hz _).le (ih (by omega))
      · right
        induction hi using Nat.decreasingInduction with
        | self =>
          intro _
          simp [Down,P,z,hr]
        | of_succ j hj ih =>
          intro h₀
          rw [step _ hj, step' _ hj]
          exact down_step (hu j).le (hr j)
            (mu_mono (dec h₀ (show l ≤ j+1 by omega) (Nat.le_succ j)))
            (mu_eq (hu j).le) (hp _).le (hz _).le (ih (by omega))
    have bounds : P a ≤ C * z a ∧ z a ≤ C * P a := by
      rcases aux a hab with h | h <;> specialize h ha
      · exact ⟨(le_mul_of_one_le_left (hp a).le (hr a)).trans h.1,h.2.1⟩
      · exact ⟨h.1.trans (le_mul_of_one_le_left (hz a).le hC),
          h.2.1.trans (mul_le_mul_of_nonneg_right (bound a ha) (hp a).le)⟩
    have lo := Real.log_le_log (hp a) bounds.1
    have hi := Real.log_le_log (hz a) bounds.2
    rw [Real.log_mul cp.ne' (hz _).ne'] at lo
    rw [Real.log_mul cp.ne' (hp _).ne'] at hi
    change |log (z a) - ∑ n ∈ Ico a b, log (r n)| ≤ log C
    rw [← Real.log_prod (fun n _ => (rp n).ne'), abs_le]
    change -log C ≤ log (z a) - log (P a) ∧ log (z a) - log (P a) ≤ log C
    constructor <;> linarith
  · simp [Ico_eq_empty_of_le (show b ≤ a by omega), Real.log_nonneg hC]

theorem discrete_comparison (u : ℕ → ℝ) (hu : ∀ n, 0 < u n) {l : ℕ} {C : ℝ}
    (bound : ∀ n ≥ l, mu (u n) ≤ C)
    (mono : MonotoneOn u (Set.Ici l) ∨ AntitoneOn u (Set.Ici l))
    (S : Finset ℕ) (hs : ∀ n ∈ S, l ≤ n) :
    |log (Z u S) - ∑ n ∈ S, log (mu (u n))| ≤ (starts S).card * log C := by
  have decomp : Z u S = ∏ a ∈ starts S, Z u (run S a) := by
    rw [Z_runs]
    refine prod_congr rfl fun a _ => ?_
    by_cases ha : a ≤ stop S a
    · exact (transfer_interval u ha).symm
    · simp [show stop S a - a = 0 by omega,run,transfer,
        Ico_eq_empty_of_le (show stop S a ≤ a by omega)]
  have dis : (↑(starts S) : Set ℕ).PairwiseDisjoint (run S) := by
    intro a ha b hb ne
    refine disjoint_left.mpr fun x hx hy => ?_
    have := runs_separated ha hb ne x hx x hy
    omega
  have sums := sum_biUnion (f := fun n => log (mu (u n))) dis
  rw [runs_cover] at sums
  rw [decomp, Real.log_prod (fun _ _ => (Z_pos hu _).ne'), sums, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ starts S, log C := sum_le_sum fun a ha =>
      interval_comparison u hu bound mono _ _ (hs a (mem_filter.mp ha).1)
    _ = _ := by simp

private theorem discrete_frozen (u : ℕ → ℝ) (hu : ∀ n, 0 < u n) {L M : ℕ} {C : ℝ}
    (bound : ∀ n ≥ L, mu (u n) ≤ C)
    (mono : MonotoneOn u (Set.Ici L) ∨ AntitoneOn u (Set.Ici L))
    (F : Finset ℕ) :
    |log (Z u (Ioc L M \ F)) - ∑ n ∈ Ioc L M, log (mu (u n))| ≤
      (2 * (F.card : ℝ) + 1) * log C := by
  have lc := Real.log_nonneg ((mu_ge (hu L).le).trans (bound L le_rfl))
  let f := fun n => log (mu (u n))
  let S := Ioc L M \ F
  have h := discrete_comparison u hu bound mono S
    (fun _ hn => (mem_Ioc.mp (mem_sdiff.mp hn).1).1.le)
  have hcnt : ((starts S).card : ℝ) ≤ F.card + (1 : ℝ) := by
    exact_mod_cast chain_count M L F
  have hrem : |∑ i ∈ Ioc L M ∩ F, f i| ≤ F.card * log C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Ioc L M ∩ F, log C := by
        apply sum_le_sum
        intro i hi
        have hh := mu_ge (hu i).le
        unfold f
        rw [abs_of_nonneg (Real.log_nonneg hh)]
        exact log_le_log (zero_lt_one.trans_le hh) (bound i (mem_Ioc.mp (mem_inter.mp hi).1).1.le)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_le_card inter_subset_right)) lc
  have split : (∑ i ∈ S, f i) + (∑ i ∈ Ioc L M ∩ F, f i) = ∑ n ∈ Ioc L M, f n := by
    have hdis : Disjoint S (Ioc L M ∩ F) :=
      disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2
    rw [← sum_union hdis]
    unfold S
    rw [sdiff_union_inter]
  change |log (Z u S) - ∑ n ∈ Ioc L M, f n| ≤ _
  rw [← split, ← sub_sub]
  apply (abs_sub _ _).trans
  change |log (Z u S) - ∑ n ∈ S, f n| ≤ _ at h
  linarith only [h,hrem,mul_le_mul_of_nonneg_right hcnt lc]

private theorem monotone_sum (f : ℝ → ℝ) {L M : ℕ} (h : L ≤ M) {K : ℝ}
    (bounds : ∀ x ≥ (L : ℝ), 0 ≤ f x ∧ f x ≤ K)
    (mono : MonotoneOn f (Set.Icc L M) ∨ AntitoneOn f (Set.Icc L M)) :
    |(∑ n ∈ Ioc L M, f n) - ∫ x in (L : ℝ)..M, f x| ≤ K := by
  have h₁ := bounds L le_rfl
  have h₂ := bounds M (Nat.cast_le.mpr h)
  have sub := sum_Ico_sub (fun n => f n) h
  rw [sum_sub_distrib] at sub
  rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add' (fun n : ℕ => f n) L M 1, abs_le]
  rcases mono with up | down
  · have hu := up.sum_le_integral_Ico h
    have hv := up.integral_le_sum_Ico h
    constructor <;> linarith
  · have hu := down.sum_le_integral_Ico h
    have hv := down.integral_le_sum_Ico h
    constructor <;> linarith

private theorem exp_mono (b : ℝ) {d : ℝ} (hd : 0 < d) :
    MonotoneOn (fun x => exp (-b / x)) (Set.Ici d) ∨
    AntitoneOn (fun x => exp (-b / x)) (Set.Ici d) := by
  rcases le_total 0 b with h | h
  · left
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    simp only [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left h (hd.trans_le hx) hxy
  · right
    intro x hx y hy hxy
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by linarith) (hd.trans_le hx) hxy)

private theorem den_mono (b : ℝ) {d : ℝ} (hd : 0 < d) :
    MonotoneOn (density b) (Set.Ici d) ∨ AntitoneOn (density b) (Set.Ici d) := by
  rcases exp_mono b hd with h | h
  · exact Or.inl fun _ hx _ hy hxy =>
      Real.log_le_log (zero_lt_one.trans_le (mu_ge (exp_pos _).le)) (mu_mono (h hx hy hxy))
  · exact Or.inr fun _ hx _ hy hxy =>
      Real.log_le_log (zero_lt_one.trans_le (mu_ge (exp_pos _).le)) (mu_mono (h hx hy hxy))

private theorem bounded {b d x B : ℝ} (hd : 0 < d) (hx : d ≤ x) (hb : |b| ≤ B) :
    mu (exp (-b / x)) ≤ mu (exp (B / d)) := by
  apply mu_mono
  apply Real.exp_le_exp.mpr
  exact (div_le_div_of_nonneg_right ((neg_le_abs b).trans hb) (hd.le.trans hx)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg b).trans hb) hd hx)

private theorem den_bounds {b d x B : ℝ} (hd : 0 < d) (hx : d ≤ x) (hb : |b| ≤ B) :
    0 ≤ density b x ∧ density b x ≤ log (mu (exp (B / d))) :=
  ⟨Real.log_nonneg (mu_ge (exp_pos _).le),
    Real.log_le_log (zero_lt_one.trans_le (mu_ge (exp_pos _).le)) (bounded hd hx hb)⟩

theorem pressure_discretization {b d B : ℝ} {L M : ℕ} (h : L ≤ M) (hm : 0 < M)
    (hd : 0 < d) (hl : d ≤ (L : ℝ) / M) (hb : |b| ≤ B) (F : Finset ℕ) :
    |pressure (Ioc L M \ F) M b - limit ((L : ℝ) / M) b| ≤
      (2 * (F.card : ℝ) + 2) / M * log (mu (exp (B / d))) := by
  let u := fun n : ℕ => exp (-b / ((n : ℝ) / M))
  have hm' : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  have hsite {n : ℕ} (h₀ : L ≤ n) : d ≤ (n : ℝ) / M :=
    hl.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₀) hm'.le)
  have hmono : MonotoneOn u (Set.Ici L) ∨ AntitoneOn u (Set.Ici L) := by
    rcases exp_mono b hd with up | down
    · exact Or.inl fun _ hx _ hy hxy => up (hsite hx) (hsite hy)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) hm'.le)
    · exact Or.inr fun _ hx _ hy hxy => down (hsite hx) (hsite hy)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) hm'.le)
  have estimate := discrete_frozen u (fun _ => exp_pos _) (M := M)
    (fun _ hn => bounded hd (hsite hn) hb) hmono F
  let f := fun x : ℝ => density b (x / M)
  have hd' {x : ℝ} (h₀ : (L : ℝ) ≤ x) : d ≤ x / M :=
    hl.trans (div_le_div_of_nonneg_right h₀ hm'.le)
  have hmono' : MonotoneOn f (Set.Icc L M) ∨ AntitoneOn f (Set.Icc L M) := by
    rcases den_mono b hd with up | down
    · exact Or.inl fun _ hx _ hy hxy => up (hd' hx.1) (hd' hy.1)
        (div_le_div_of_nonneg_right hxy hm'.le)
    · exact Or.inr fun _ hx _ hy hxy => down (hd' hx.1) (hd' hy.1)
        (div_le_div_of_nonneg_right hxy hm'.le)
  have riemann := monotone_sum f h (fun x hx => den_bounds hd (hd' hx) hb) hmono'
  have integ : (∫ x in (L : ℝ)..M, f x) = M * limit ((L : ℝ) / M) b := by
    unfold f limit
    rw [intervalIntegral.integral_comp_div (density b) hm'.ne', div_self hm'.ne', smul_eq_mul]
  rw [integ] at riemann
  have eq : partition (Ioc L M \ F) M b = Z u (Ioc L M \ F) := by
    rw [partition_eq_Z]
    simp only [u, div_div_eq_mul_div]
  rw [pressure, eq, div_sub' hm'.ne', abs_div, abs_of_pos hm', div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hm').mpr
  apply (abs_sub_le _ (∑ n ∈ Ioc L M, f n) _).trans
  change |log (Z u (Ioc L M \ F)) - ∑ n ∈ Ioc L M, f n| ≤ _ at estimate
  linarith only [estimate,riemann]

private theorem limit_difference {b c t d B : ℝ} (hd : 0 < d) (hc : d ≤ c)
    (ht : d ≤ t) (h1 : d ≤ 1) (hb : |b| ≤ B) :
    |limit t b - limit c b| ≤ |t - c| * log (mu (exp (B / d))) := by
  have sub {x y : ℝ} (hx : d ≤ x) (hy : d ≤ y) : Set.uIcc x y ⊆ Set.Ici d := by
    intro z hz
    exact (Set.mem_uIcc.mp hz).elim (fun h => hx.trans h.1) (fun h => hy.trans h.1)
  have integrable {x y : ℝ} (hx : d ≤ x) (hy : d ≤ y) :
      IntervalIntegrable (density b) MeasureTheory.volume x y := by
    rcases den_mono b hd with h | h
    · exact (h.mono (sub hx hy)).intervalIntegrable
    · exact (h.mono (sub hx hy)).intervalIntegrable
  have diff : limit t b - limit c b = ∫ x in t..c, density b x := by
    unfold limit
    exact sub_eq_iff_eq_add.mpr
      (intervalIntegral.integral_add_adjacent_intervals (integrable ht hc) (integrable hc h1)).symm
  rw [diff, ← Real.norm_eq_abs, mul_comm, abs_sub_comm t c]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have bounds := den_bounds (x := x) hd (sub ht hc (Set.uIoc_subset_uIcc hx)) hb
  rw [Real.norm_eq_abs, abs_of_nonneg bounds.1]
  exact bounds.2

/-- Uniform on |b| ≤ B, with an explicit constant and no regularity assumption
on the set of frozen sites. Put c = 1/ρ and d = c/2. -/
theorem pressure_error {c d b B : ℝ} {L M : ℕ} (h : L ≤ M) (hm : 0 < M)
    (hd : 0 < d) (hc : d ≤ c) (hc1 : c ≤ 1) (hl : d ≤ (L : ℝ) / M)
    (hb : |b| ≤ B) (F : Finset ℕ) :
    |pressure (Ioc L M \ F) M b - limit c b| ≤
      ((2 * (F.card : ℝ) + 2) / M + |(L : ℝ) / M - c|) * log (mu (exp (B / d))) := by
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (pressure_discretization h hm hd hl hb F)
    (limit_difference hd hc hl (hc.trans hc1) hb))

/-- Proposition 4.2 for order zero. The sparse set of frozen sites is arbitrary. -/
theorem pressure_limit {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (b : ℝ) (L : ℕ → ℕ)
    (hL : Tendsto (fun M => (L M : ℝ) / M) atTop (𝓝 c)) (F : ℕ → Finset ℕ)
    (hF : Tendsto (fun M => ((F M).card : ℝ) / M) atTop (𝓝 0)) :
    Tendsto (fun M => pressure (Ioc (L M) M \ F M) M b) atTop (𝓝 (limit c b)) := by
  let K := log (mu (exp (|b| / (c / 2))))
  have est : Tendsto (fun M : ℕ =>
      ((2 * ((F M).card : ℝ) + 2) / M + |(L M : ℝ) / M - c|) * K) atTop (𝓝 0) := by
    have h := (((hF.const_mul 2).add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))).add
      (hL.sub_const c).abs).mul_const K
    simpa only [add_div, mul_div_assoc, sub_self, abs_zero, mul_zero, zero_add, zero_mul] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ est
  filter_upwards [hL.eventually_const_le (half_lt_self hc),hL.eventually_le_const hc1,
      eventually_gt_atTop 0] with M hlo hhi hm
  rw [Real.norm_eq_abs]
  have h : L M ≤ M := by
    have h' := (div_le_iff₀ (Nat.cast_pos.mpr hm : 0 < (M : ℝ))).mp hhi
    rw [one_mul] at h'
    exact_mod_cast h'
  exact pressure_error h hm (half_pos hc) (half_lt_self hc).le hc1.le hlo le_rfl (F M)

end Paper287.Thermodynamic

end
