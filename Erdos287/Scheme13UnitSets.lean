import Erdos287.Scheme13EntropyTheta

/-! The general unit-fraction case has no bound on gaps. -/
namespace Erdos287.Scheme13UnitSets
open Finset Real Scheme9Paths Scheme12WeightedLoss
open private sum_recip_Ioc_lt_log tail_min from Erdos287.Scheme12WeightedLoss
open private excluded from Erdos287.Scheme12LongBands
open scoped Classical
noncomputable section

structure Representation (A : Finset ℕ) : Prop where
  nonempty : A.Nonempty
  two_le : ∀ a ∈ A, 2 ≤ a
  sum_inv_eq_one : (∑ a ∈ A, (1:ℚ)/a) = 1

variable {A H : Finset ℕ} {M T n p : ℕ}

theorem of_exceptional (h : IsExceptionalSet A) : Representation A :=
  ⟨h.nonempty,h.two_le,h.sum_inv_eq_one⟩

theorem Representation.bounds (h : Representation A) (hm : A.max' h.nonempty = M) :
    ∀ a ∈ A, 0 < a ∧ a ≤ M :=
  fun a e => ⟨(by exact lt_of_lt_of_le (by decide : 0 < 2) (h.two_le a e)),
    (A.le_max' _ e).trans_eq hm⟩

theorem Representation.total (h : Representation A) : (∑ n ∈ A, (1:ℝ)/n) = 1 := by
  have ht := congrArg (fun q : ℚ => (q:ℝ)) h.sum_inv_eq_one
  push_cast at ht
  exact ht

theorem Representation.start (h : Representation A) (hm : A.max' h.nonempty = M) :
    (A.min' h.nonempty:ℝ) - 1 < exp (-1)*M := by
  let a := A.min' h.nonempty
  have ha : 2 ≤ a := h.two_le _ (A.min'_mem _)
  have am : a ≤ M := (A.le_max' _ (A.min'_mem _)).trans_eq hm
  have hs : A ⊆ Ioc (a-1) M := by
    intro m e
    have v : a ≤ m := A.min'_le m e
    exact mem_Ioc.mpr ⟨by omega,(h.bounds hm m e).2⟩
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun u : ℕ => (1:ℝ)/u) hs
    (fun _ _ _ => by positivity)
  have e := le.trans_lt (sum_recip_Ioc_lt_log (by omega) (by omega))
  rw [h.total,Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one] at e
  have ap : 0 < (a:ℝ) - 1 := by
    linarith only [show (2:ℝ) ≤ a by exact_mod_cast ha]
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [exp_neg,lt_inv_mul_iff₀ (exp_pos _)]
  exact (lt_div_iff₀ ap).mp ((lt_log_iff_exp_lt (by positivity)).mp e)

def avoid (M : ℕ) (H : Finset ℕ) : Prop :=
  ∀ A : Finset ℕ, ∀ h : Representation A, A.max' h.nonempty = M → Disjoint H A

theorem excluded_hit (h : Representation A) (hm : A.max' h.nonempty = M)
    (ht : (3*T)^2 < M) (tp : 0 < T) (hn : n ∈ A) (hp : p.Prime)
    (hd : p ∣ n) (hl : M < 3*T*p) : n ∈ excluded M T := by
  have t : 0 < 3*T := by positivity
  have hmp : M < p*(3*T) := by rw [mul_comm]; exact hl
  have lp : M/(3*T) < p := (Nat.div_lt_iff_lt_mul t).mpr hmp
  have he := entropy_of_hit (h.bounds hm) h.sum_inv_eq_one t ht hp lp hn hd
  have jlo : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (h.bounds hm n hn).1 hd) hp.pos
  have jhi : n/p < 3*T := by
    rw [Nat.div_lt_iff_lt_mul hp.pos,mul_comm]
    exact (h.bounds hm n hn).2.trans_lt hmp
  exact mem_image.mpr ⟨(p,n/p),mem_product.mpr ⟨he,mem_Icc.mpr ⟨jlo,jhi.le⟩⟩,
    Nat.div_mul_cancel hd⟩
theorem all_weighted_loss {A H : Finset ℕ} {M : ℕ} {x c d : ℝ}
    (hd : 0 < d) (hdc : d < c) (hc : c < 1) (hx : 0 < x)
    (hs : x ≤ 1) (ht : 2*c*d*x ≤ c-d) (hb : 12 ≤ (c-d)*(M*x))
    (hw : 1 ≤ (1-2*exp (-1))*(c-d)*(M*x))
    (hi : ∀ n ∈ H, exp (-1)*M + 1 ≤ (n:ℝ) ∧ n ≤ M)
    (hl : c*x ≤ ∑ n ∈ H, (1:ℝ)/n)
    (hu : (1-2*exp (-1))*c*M*x ≤ ∑ n ∈ H, (1-exp (-1)*M/(n:ℝ)))
    (ha : Representation A) (hm : A.max' ha.nonempty = M) (hdis : Disjoint H A) :
    (A.min' ha.nonempty:ℝ)/M ≤ exp (-1)*(1-d*x) ∧
    (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*d*x := by
  let a := A.min' ha.nonempty
  have ha₂ : 2 ≤ a := ha.two_le _ (A.min'_mem _)
  have ham : a ≤ M := (A.le_max' _ (A.min'_mem _)).trans_eq hm
  have hm₀ : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have alo : 1 < (a:ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hmin : (a:ℝ)-1 < exp (-1)*M := by
    exact ha.start hm
  have inc : H ∪ A ⊆ Icc a M := by
    intro n hn
    rcases mem_union.mp hn with hn | hn
    · obtain ⟨hn,hb⟩ := hi n hn
      exact mem_Icc.mpr ⟨by exact_mod_cast (show (a:ℝ) ≤ n by linarith only [hmin,hn]),hb⟩
    · exact mem_Icc.mpr ⟨A.min'_le n hn,(A.le_max' n hn).trans_eq hm⟩
  have total : (∑ n ∈ H ∪ A, 1/(n:ℝ)) = (∑ n ∈ H, 1/(n:ℝ)) + 1 := by
    rw [sum_union hdis]
    rw [ha.total]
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

end
end Erdos287.Scheme13UnitSets
