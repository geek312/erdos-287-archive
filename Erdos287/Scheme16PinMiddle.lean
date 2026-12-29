import Erdos287.Scheme16PinPick

/-! Row choices and a scaled correction grid. -/
namespace Erdos287.Scheme16Pin
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
noncomputable section
set_option maxHeartbeats 1500000

open ArithmeticFunction hiding log
open scoped Classical

variable {M d W C : ℕ} {U : ℕ → Finset ℕ}

def middle (M W : ℕ) (U : ℕ → Finset ℕ) :=
  (Ioc (cut W) (Nat.sqrt M)).biUnion fun t => sites t (U t)

def AllReady (C M W : ℕ) (U : ℕ → Finset ℕ) : Prop :=
   ∀ t : ℕ, cut W < t → t ≤ Nat.sqrt M → Ready C M W t (U t)

theorem middle_card (h : AllReady C M W U) :
    (middle M W U).card ≤ (28*budget (2*C))*Nat.sqrt M := by
  let S := Nat.sqrt M
  have prime : ∑ t ∈ Ioc (cut W) S, vonMangoldt t ≤ 7*(S:ℝ) := by
    have e := Scheme14Completion.log_lcm_bound S
    rw [← Chebyshev.psi_eq_log_lcmUpto,Chebyshev.psi,Nat.floor_natCast] at e
    exact (sum_le_sum_of_subset_of_nonneg (fun t ht =>
      mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp ht).1,(mem_Ioc.mp ht).2⟩)
      (fun _ _ _ => vonMangoldt_nonneg)).trans e
  have tot : ((middle M W U).card:ℝ) ≤ (28:ℝ)*budget (2*C)*S := by
    calc
      _ ≤ ∑ t ∈ Ioc (cut W) S, ((sites t (U t)).card:ℝ) := by
        exact_mod_cast (show (middle M W U).card ≤ ∑ t ∈ Ioc (cut W) S, (sites t (U t)).card
          from card_biUnion_le)
      _ ≤ ∑ t ∈ Ioc (cut W) S, 4*budget (2*C)*vonMangoldt t :=
        sum_le_sum fun t ht => (Nat.cast_le.mpr card_image_le).trans
          (h t (mem_Ioc.mp ht).1 (mem_Ioc.mp ht).2).2.1
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [mul_le_mul_of_nonneg_left prime (show (0:ℝ) ≤ 4*budget (2*C) by positivity)]
  exact_mod_cast tot

theorem middle_core (h : AllReady C M W U) :
    ∀ z ∈ middle M W U, Core M z := by
  intro z hz
  obtain ⟨t,ht,hs⟩ := mem_biUnion.mp hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  exact (mem_filter.mp ((h _ (mem_Ioc.mp ht).1 (mem_Ioc.mp ht).2).1 hj)).2.2.2

theorem middle_clear (sc : Scale M d W) (h : AllReady C M W U) {A : Finset ℕ}
    (safe : ∀ z ∈ middle M W U, Safe M A z)
    (den : (mass A).den ∣ Nat.lcmUpto (Nat.sqrt M)) :
    ∃ D ⊆ middle M W U, (mass (A \ D)).den ∣ Nat.lcmUpto (cut W) ∧ ∀ z ∈ D, ¬ d ∣ z := by
  have u : Lists A M (cut W) (Nat.sqrt M) U := by
    intro t l r p b hp eq
    constructor
    · intro j hj
      obtain ⟨co,dv,_⟩ := (mem_filter.mp ((h t l r).1 hj)).2
      rw [eq] at co
      exact ⟨hp.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left (dvd_pow_self p (by omega : b+1 ≠ 0)) co),
        dv.trans (mono_lcm (by omega))⟩
    intro z hz
    exact safe z (mem_biUnion.mpr ⟨t,mem_Ioc.mpr ⟨l,r⟩,hz⟩)
  have cov : Coverage (cut W) (Nat.sqrt M) U (fun t => (U t).card) :=
    fun t l r => (h t l r).2.2
  obtain ⟨D,_,hits,_,clean⟩ := descent u cov (fun _ hz _ => hz) den
  refine ⟨D,?_,clean,?_⟩
  · intro z hz
    obtain ⟨t,l,r,_,_,_,_,member⟩ := hits z hz
    exact mem_biUnion.mpr ⟨t,mem_Ioc.mpr ⟨l,r⟩,member⟩
  intro z hz
  obtain ⟨t,l,r,p,b,hp,eq,member⟩ := hits z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp member
  exact sc.avoid t p b j hp eq (mem_filter.mp ((h t l r).1 hj)).2.2.1

theorem middle_supply :
    ∃ C : ℕ, ∀ᶠ M : ℕ in atTop, ∀ d W, Scale M d W → ∃ U, AllReady C M W U := by
  obtain ⟨C,cp,good⟩ := abundant
  refine ⟨C,?_⟩
  filter_upwards [good,row_ready cp] with M h i d W sc
  have dense : Ample C M W := h d W sc
  choose U ok using i W dense
  exact ⟨U,ok⟩

end
end Erdos287.Scheme16Pin

