import Erdos287.Scheme5GroupedConstellation

/-! Each missing denominator n contributes 1/n to the first-denominator
estimate and 1-M/(e*n) to the cardinality estimate. The finite estimates
charge only one unit for the rounding of the harmonic tail. -/
namespace Erdos287.Scheme12WeightedLoss
open Finset Real Filter
open scoped Topology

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

theorem first_loss {a M x c d : ℝ} (ha : 1 < a) (hm : 0 < M)
    (hx : 0 < x) (hd : 0 < d) (hdc : d < c) (hc : c < 1)
    (hs : x ≤ 1) (ht : 2*c*d*x ≤ c-d) (hb : 12 ≤ (c-d)*(M*x))
    (h : 1+c*x < log (M/(a-1))) :
    a/M ≤ exp (-1)*(1-d*x) := by
  have cp : 0 < c := hd.trans hdc
  have hap : 0 < a-1 := by linarith
  have h₁ := (lt_div_iff₀ hap).mp ((lt_log_iff_exp_lt (by positivity)).mp h)
  rw [exp_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_one_le_exp (c*x)) (exp_pos 1).le) hap.le
  have he : exp 1 * (1+c*x) ≤ 6 := by
    have cy := mul_le_mul hc.le hs hx.le (by norm_num : (0:ℝ) ≤ 1)
    exact (mul_le_mul (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
      (show 1+c*x ≤ 2 by linarith) (by positivity) (by norm_num)).trans (by norm_num)
  have margin : M+6 ≤ M*(1-d*x)*(1+c*x) := by
    linarith only [mul_le_mul_of_nonneg_right ht (mul_pos hm hx).le,hb]
  have goal : exp 1 * a ≤ M*(1-d*x) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+c*x by positivity)
    linarith only [h₁,h₂,he,margin]
  rw [exp_neg,div_le_iff₀ hm]
  field_simp
  linarith only [goal]

theorem count_loss {k M u t : ℝ} (hm : 0 < M) (hp : 0 < M+1-k-u)
    (h : log (M/(M+1-k-u)) < 1+t) :
    k ≤ (1-exp (-1))*M + 1 - (u-exp (-1)*M*t) := by
  have h₁ := (div_lt_iff₀ hp).mp ((log_lt_iff_lt_exp (by positivity)).mp h)
  have h₂ := mul_lt_mul_of_pos_left h₁ (exp_pos (-(1+t)))
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul,
    show -(1+t) = -1 + -t by ring,exp_add] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (add_one_le_exp (-t))
    (mul_pos (exp_pos (-1)) hm).le
  linarith only [h₂,h₃]

theorem weighted_loss_finite {A H : Finset ℕ} {M : ℕ} {x c d : ℝ}
    (hd : 0 < d) (hdc : d < c) (hc : c < 1) (hx : 0 < x)
    (hs : x ≤ 1) (ht : 2*c*d*x ≤ c-d) (hb : 12 ≤ (c-d)*(M*x))
    (hw : 1 ≤ (1-2*exp (-1))*(c-d)*(M*x))
    (hi : ∀ n ∈ H, exp (-1)*M + 1 ≤ (n:ℝ) ∧ n ≤ M)
    (hl : c*x ≤ ∑ n ∈ H, (1:ℝ)/n)
    (hu : (1-2*exp (-1))*c*M*x ≤ ∑ n ∈ H, (1-exp (-1)*M/(n:ℝ)))
    (ha : IsExceptionalSet A) (hm : A.max' ha.nonempty = M) (hdis : Disjoint H A) :
    (A.min' ha.nonempty:ℝ)/M ≤ exp (-1)*(1-d*x) ∧
    (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*d*x := by
  let a := A.min' ha.nonempty
  have ha₂ : 2 ≤ a := ha.two_le _ (A.min'_mem _)
  have ham : a ≤ M := (A.le_max' _ (A.min'_mem _)).trans_eq hm
  have hm₀ : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have alo : 1 < (a:ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hmin : (a:ℝ)-1 < exp (-1)*M := by
    rw [exp_neg,lt_inv_mul_iff₀ (exp_pos _),← hm]
    exact (Scheme3.min_transcendental_sandwich ha).2
  have inc : H ∪ A ⊆ Icc a M := by
    intro n hn
    rcases mem_union.mp hn with hn | hn
    · obtain ⟨hn,hb⟩ := hi n hn
      exact mem_Icc.mpr ⟨by exact_mod_cast (show (a:ℝ) ≤ n by linarith only [hmin,hn]),hb⟩
    · exact mem_Icc.mpr ⟨A.min'_le n hn,(A.le_max' n hn).trans_eq hm⟩
  have total : (∑ n ∈ H ∪ A, 1/(n:ℝ)) = (∑ n ∈ H, 1/(n:ℝ)) + 1 := by
    rw [sum_union hdis]
    have h : (∑ n ∈ A, 1/(n:ℝ)) = 1 := by
      have ht := congrArg (fun q : ℚ => (q:ℝ)) ha.sum_inv_eq_one
      push_cast at ht
      exact ht
    rw [h]
  constructor
  · apply first_loss alo hm₀ hx hd hdc hc hs ht hb
    have incl : (∑ n ∈ H ∪ A, 1/(n:ℝ)) ≤ ∑ n ∈ Icc a M, 1/(n:ℝ) :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)
    have h := sum_recip_Ioc_lt_log (a := a-1) (b := M) (by omega) (by omega)
    have e : Ioc (a-1) M = Icc a M := by ext n; simp only [mem_Ioc,mem_Icc]; omega
    rw [e,Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one] at h
    linarith only [hl,total,incl,h]
  · have hin : H ∪ A ⊆ Icc 1 M := inc.trans (Icc_subset_Icc (by omega) le_rfl)
    obtain ⟨hp,hlog⟩ := tail_min (show (H ∪ A).Nonempty from ha.nonempty.mono subset_union_right) hin
    have hs' := card_le_card hin
    rw [Nat.card_Icc] at hs'
    have hcast : ((M+1-(H ∪ A).card : ℕ):ℝ) =
        (M:ℝ)+1-(A.card:ℝ)-(H.card:ℝ) := by
      rw [Nat.cast_sub (by omega : (H ∪ A).card ≤ M+1), card_union_of_disjoint hdis]
      push_cast
      ring
    have hp' : 0 < (M:ℝ)+1-(A.card:ℝ)-(H.card:ℝ) := by rw [← hcast]; positivity
    rw [hcast,total,add_comm (∑ n ∈ H, 1/(n:ℝ)) (1:ℝ)] at hlog
    have cost : (∑ n ∈ H, (1-exp (-1)*M/(n:ℝ))) =
        (H.card:ℝ) - exp (-1)*M*(∑ n∈H,1/(n:ℝ)) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,mul_sum]
      simp only [mul_one_div]
    rw [cost] at hu
    rw [div_le_iff₀ hm₀]
    linarith only [count_loss hm₀ hp' hlog,hu,hw]

theorem weighted_loss {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hmv : Tendsto (fun M : ℕ => (M:ℝ)*v M) atTop atTop)
    {c d : ℝ} (hd : 0 < d) (hdc : d < c) (hc : c < 1) :
    ∀ᶠ M : ℕ in atTop, ∀ H : Finset ℕ,
      (∀ n ∈ H, Real.exp (-1)*M + 1 ≤ (n:ℝ) ∧ n ≤ M) →
      c*v M ≤ (∑ n ∈ H, (1:ℝ)/n) →
      (1-2*Real.exp (-1))*c*M*v M ≤ (∑ n ∈ H, (1-Real.exp (-1)*M/(n:ℝ))) →
      ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → Disjoint H A →
      (A.min' h.nonempty:ℝ)/M ≤ Real.exp (-1)*(1-d*v M) ∧
      (A.card:ℝ)/M ≤ 1-Real.exp (-1)-(1-2*Real.exp (-1))*d*v M := by
  have pos := sub_pos.mpr hdc
  have cp := hd.trans hdc
  have den : 0 < 2*c*d := by positivity
  have mu : 0 < 1-2*exp (-1) := by
    rw [exp_neg,sub_pos,← div_eq_mul_inv,div_lt_one (exp_pos _)]
    linarith [exp_one_gt_d9]
  have gap := mul_pos mu pos
  filter_upwards [hv.eventually (gt_mem_nhds zero_lt_one),
    hv.eventually (gt_mem_nhds (div_pos pos den)),hmv.eventually_gt_atTop 0,
    hmv.eventually_ge_atTop (12/(c-d)),
    hmv.eventually_ge_atTop (1/((1-2*exp (-1))*(c-d)))] with M hs ht hvp hb hw
  have x : 0 < v M := pos_of_mul_pos_right hvp (Nat.cast_nonneg M)
  have small : 2*c*d*v M ≤ c-d := by
    rw [mul_comm]; exact (le_div_iff₀ den).mp ht.le
  have big : 12 ≤ (c-d)*(M*v M) := by
    rw [mul_comm]; exact (div_le_iff₀ pos).mp hb
  have weight : 1 ≤ (1-2*exp (-1))*(c-d)*(M*v M) := by
    rw [mul_comm]; exact (div_le_iff₀ gap).mp hw
  intro H hi hl hu A h hm dis
  exact weighted_loss_finite hd hdc hc x hs.le small big weight hi hl hu h hm dis

end Erdos287.Scheme12WeightedLoss
