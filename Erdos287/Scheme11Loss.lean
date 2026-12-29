import Erdos287.Scheme5GroupedConstellation

/-! Harmonic cost of missing denominators in the upper part of the interval. -/
namespace Erdos287.Scheme11Loss
open Finset Real

private theorem sum_recip_Ioc_lt_log {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (∑ m ∈ Finset.Ioc a b, (1 : ℝ) / m) < Real.log ((b : ℝ) / a) := by
  let F (m : ℕ) := Real.log ((m : ℝ) - 1)
  have hb := ha.trans hab
  have tel : (∑ m ∈ Ioc a b, (F (m+1) - F m)) = Real.log ((b : ℝ) / a) := by
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_sub F (Nat.add_le_add_right hab.le 1),
      Real.log_div (by positivity) (by positivity)]
    simp [F]
  rw [← tel]
  refine sum_lt_sum_of_nonempty ⟨b, mem_Ioc.mpr ⟨hab, le_rfl⟩⟩ fun m hm => ?_
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 ≤ a from ha).trans_lt (mem_Ioc.mp hm).1
  have hm0 : (0 : ℝ) < m := by linarith
  have hp : (0 : ℝ) < m - 1 := by linarith
  have step := Real.log_lt_sub_one_of_pos (div_pos hp hm0)
    ((div_lt_one hm0).mpr (by linarith)).ne
  rw [Real.log_div hp.ne' hm0.ne', show ((m : ℝ)-1)/m - 1 = -(1/(m : ℝ)) by
    field_simp; ring] at step
  simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  linarith

private theorem log_lt_sum_recip_Icc {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / a) < ∑ m ∈ Icc a b, (1 : ℝ) / m := by
  let F (m : ℕ) := Real.log (m : ℝ)
  have tel : (∑ m ∈ Icc a b, (F (m+1) - F m)) = Real.log (((b : ℝ)+1) / a) := by
    rw [sum_Icc_sub hab F, Real.log_div (by positivity) (by positivity)]
    simp [F]
  rw [← tel]
  refine sum_lt_sum_of_nonempty ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩ fun m hm => ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (ha.trans_le (mem_Icc.mp hm).1)
  have hp : (0 : ℝ) < m + 1 := by positivity
  have step := Real.log_lt_sub_one_of_pos (div_pos hp hm0)
    ((one_lt_div hm0).mpr (by linarith)).ne'
  rw [Real.log_div hp.ne' hm0.ne', show ((m : ℝ)+1)/m - 1 = 1/(m : ℝ) by
    field_simp; ring] at step
  simpa only [F, Nat.cast_add, Nat.cast_one] using step



private theorem tail_min {S : Finset ℕ} {M : ℕ} (hne : S.Nonempty)
    (hb : S ⊆ Icc 1 M) :
    let b := M+1-S.card
    0 < b ∧ log ((M:ℝ)/b) < ∑ n ∈ S, 1/(n:ℝ) := by
  intro b
  have hc := card_le_card hb
  rw [Nat.card_Icc] at hc
  have cpos := card_pos.mpr hne
  have bp : 0 < b := by unfold b; omega
  have bm : b ≤ M := by unfold b; omega
  let D := Icc b M
  have eq : D.card = S.card := by unfold D b; rw [Nat.card_Icc]; omega
  have ce : (D \ S).card = (S \ D).card := by
    have h₁ := card_sdiff_add_card_inter D S
    have h₂ := card_sdiff_add_card_inter S D
    rw [inter_comm S D] at h₂
    omega
  have br : 0 < (b:ℝ) := by positivity
  have cmp : (∑ n ∈ D \ S, 1/(n:ℝ)) ≤ ∑ n ∈ S \ D, 1/(n:ℝ) := by
    calc
      _ ≤ ∑ _n ∈ D \ S, 1/(b:ℝ) := by
        refine sum_le_sum fun n hn => one_div_le_one_div_of_le br ?_
        exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hn).1).1
      _ = ∑ _n ∈ S \ D, 1/(b:ℝ) := by simp [ce]
      _ ≤ _ := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn,hout⟩ := mem_sdiff.mp hn
        obtain ⟨hp,hm⟩ := mem_Icc.mp (hb hn)
        have hlt : n < b := lt_of_not_ge fun h => hout (mem_Icc.mpr ⟨h,hm⟩)
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n by omega))
          (by exact_mod_cast hlt.le)
  have sumcmp : (∑ n ∈ D, 1/(n:ℝ)) ≤ ∑ n ∈ S, 1/(n:ℝ) := by
    rw [← sum_inter_add_sum_sdiff D S, ← sum_inter_add_sum_sdiff S D, inter_comm S D]
    linarith only [cmp]
  have mp : 0 < (M:ℝ) := by exact_mod_cast bp.trans_le bm
  refine ⟨bp,lt_of_le_of_lt ?_ ((log_lt_sum_recip_Icc bp bm).trans_le sumcmp)⟩
  exact log_le_log (by positivity) (by gcongr; linarith)

private theorem shrink_min {a M x : ℝ} (ha : 1 < a) (hm : 0 < M) (hx : 0 < x)
    (hs : x ≤ 1/100) (hb : 1000 ≤ M*x)
    (h : 1+53/100*x < log (M/(a-1))) :
    a/M ≤ exp (-1) - x/(2*exp 1) := by
  have hap : 0 < a-1 := by linarith
  have h₁ := (lt_div_iff₀ hap).mp ((lt_log_iff_exp_lt (by positivity)).mp h)
  rw [exp_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_one_le_exp (53/100*x)) (exp_pos 1).le) hap.le
  have ht : exp 1 * (1+53/100*x) ≤ 4 :=
    (mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
      (by positivity : 0 ≤ 1+53/100*x)).trans (by linarith)
  have hd : 1+x/50 ≤ (1-x/2)*(1+53/100*x) := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hd hm.le
  have goal : exp 1 * a ≤ M*(1-x/2) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+53/100*x by positivity)
    linarith only [h₁,h₂,ht,hh,hb]
  rw [exp_neg,div_le_iff₀ hm]
  field_simp
  linarith only [goal]

private theorem shrink_size {k M x u : ℝ} (hm : 0 < M) (hb : 1000 ≤ M*x)
    (hc : 53/100*M*x ≤ u) (hp : 0 < M+1-k-u)
    (h : log (M/(M+1-k-u)) < 1+20*u/(9*M)) :
    k/M ≤ 1-exp (-1)-x/20 := by
  have h₁ := (div_lt_iff₀ hp).mp ((log_lt_iff_lt_exp (by positivity)).mp h)
  rw [exp_add] at h₁
  have h₂ := (div_lt_iff₀ (exp_pos (20*u/(9*M)))).mpr
    (show M < (M+1-k-u)*exp 1*exp (20*u/(9*M)) by linarith only [h₁])
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (-(20*u/(9*M)))) hm.le
  rw [exp_neg,← div_eq_mul_inv,
    show M*(-(20*u/(9*M))+1) = M-20*u/9 by field_simp; ring] at ht
  have he := mul_le_mul_of_nonneg_left (show 27/10 ≤ exp 1 by linarith [exp_one_gt_d9])
    (show 0 ≤ u-1-M*x/20 by linarith)
  have goal : exp 1*k ≤ M*(exp 1-1-exp 1*x/20) := by
    linarith only [ht,h₂,hb,hc,he]
  rw [exp_neg,div_le_iff₀ hm]
  field_simp
  linarith only [goal]

/-- Omissions above 9M/20 create a simultaneous loss in the two harmonic
upper bounds. Their cardinality need only be bounded from below. -/
theorem loss {A H : Finset ℕ} {M : ℕ} {x : ℝ} (ha : IsExceptionalSet A)
    (hm : A.max' ha.nonempty = M) (hd : Disjoint H A)
    (hi : ∀ n ∈ H, 9*M < 20*n ∧ n ≤ M)
    (hc : (53:ℝ)/100*M*x ≤ (H.card:ℝ)) (hx : 0 < x) (hsmall : x ≤ 1/100)
    (hbig : 1000 ≤ (M:ℝ)*x) :
    (A.min' ha.nonempty:ℝ)/M ≤ Real.exp (-1) - x/(2*Real.exp 1) ∧
    (A.card:ℝ)/M ≤ 1 - Real.exp (-1) - x/20 := by
  let a := A.min' ha.nonempty
  have ha₂ : 2 ≤ a := ha.two_le _ (A.min'_mem _)
  have ham : a ≤ M := (A.le_max' _ (A.min'_mem _)).trans_eq hm
  have hm₀ : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hmr : 1000 ≤ (M:ℝ) := le_trans hbig (mul_le_of_le_one_right hm₀.le (by linarith))
  have hm₁ : 1000 ≤ M := by exact_mod_cast hmr
  have alo : 1 < (a:ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hmin := Scheme5.min_bound_36790 ha
  rw [hm] at hmin
  change 100000*(a-1) < 36790*M at hmin
  have inc : H ∪ A ⊆ Icc a M := by
    intro n hn
    rcases mem_union.mp hn with hn | hn
    · obtain ⟨ht,hb⟩ := hi n hn
      exact mem_Icc.mpr ⟨by omega,hb⟩
    · exact mem_Icc.mpr ⟨A.min'_le n hn,(A.le_max' n hn).trans_eq hm⟩
  have total : (∑ n ∈ H ∪ A, 1/(n:ℝ)) = (∑ n ∈ H, 1/(n:ℝ)) + 1 := by
    rw [sum_union hd]
    have h : (∑ n ∈ A, 1/(n:ℝ)) = 1 := by
      have ht := congrArg (fun q : ℚ => (q:ℝ)) ha.sum_inv_eq_one
      push_cast at ht
      exact ht
    rw [h]
  have lower : 53/100*x ≤ ∑ n ∈ H, 1/(n:ℝ) := by
    calc
      _ ≤ (H.card:ℝ)/M := (le_div_iff₀ hm₀).mpr (by linarith only [hc])
      _ = ∑ _ ∈ H, 1/(M:ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        refine sum_le_sum fun n hn => one_div_le_one_div_of_le ?_ ?_
        · have ht := (hi n hn).1
          exact_mod_cast (show 0 < n by omega)
        · exact_mod_cast (hi n hn).2
  have upper : (∑ n ∈ H, 1/(n:ℝ)) ≤ 20*H.card/(9*(M:ℝ)) := by
    calc
      _ ≤ ∑ _ ∈ H, (20:ℝ)/(9*(M:ℝ)) := by
        refine sum_le_sum fun n hn => ?_
        have h₁ : 9*(M:ℝ) < 20*n := by exact_mod_cast (hi n hn).1
        have hn₁ : 0 < (n:ℝ) := by linarith
        rw [div_le_div_iff₀ hn₁ (by positivity)]
        linarith
      _ = _ := by simp; ring
  constructor
  · apply shrink_min alo hm₀ hx hsmall hbig
    have incl : (∑ n ∈ H ∪ A, 1/(n:ℝ)) ≤ ∑ n ∈ Icc a M, 1/(n:ℝ) :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)
    have h := sum_recip_Ioc_lt_log (a := a-1) (b := M) (by omega) (by omega)
    have e : Ioc (a-1) M = Icc a M := by ext n; simp only [mem_Ioc,mem_Icc]; omega
    rw [e,Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one] at h
    linarith only [lower,total,incl,h]
  · have hin : H ∪ A ⊆ Icc 1 M := inc.trans (Icc_subset_Icc (by omega) le_rfl)
    obtain ⟨hp,hl⟩ := tail_min (show (H ∪ A).Nonempty from ha.nonempty.mono subset_union_right) hin
    have hs := card_le_card hin
    rw [Nat.card_Icc] at hs
    have hcast : ((M+1-(H ∪ A).card : ℕ):ℝ) =
        (M:ℝ)+1-(A.card:ℝ)-(H.card:ℝ) := by
      rw [Nat.cast_sub (by omega : (H ∪ A).card ≤ M+1), card_union_of_disjoint hd]
      push_cast
      ring
    have hp' : 0 < (M:ℝ)+1-(A.card:ℝ)-(H.card:ℝ) := by rw [← hcast]; positivity
    rw [hcast,total] at hl
    exact shrink_size hm₀ hbig hc hp' (by linarith only [upper,hl])


end Erdos287.Scheme11Loss
