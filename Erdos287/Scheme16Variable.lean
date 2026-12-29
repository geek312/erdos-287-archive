import Erdos287.Scheme16WideRates

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion Scheme14Completion Scheme15Row
noncomputable section
set_option maxHeartbeats 1600000

variable {M C : ℕ} {F : Finset ℕ}

def Residual (M C : ℕ) (A₀ P : Finset ℕ) : Prop :=
  WideRates M C ∧ 1/(C:ℝ) ≤ (mass P:ℝ) ∧ mass P < 1 ∧
  ∃ A₁ ⊆ A₀, (mass A₁).den ∣ Nat.lcmUpto (cut M) ∧ P ⊆ A₁ ∧
    (∀ z ∈ A₀ \ A₁, Safe M A₀ z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M)) ∧
    1/log M ≤ ((mass A₁-1:ℚ):ℝ) ∧ ((mass A₁-1:ℚ):ℝ) ≤ 8*κ M

theorem residual :
    ∃ C : ℕ, ∀ᶠ M : ℕ in atTop, ∀ a F, Allowed M F → 2*a+2 ≤ M →
    1+2/log M ≤ (mass (Icc a M \ F):ℝ) → (mass (Icc a M \ F):ℝ) ≤ 1+8*κ M →
    (mass (Icc a M \ F)).den ∣ Nat.lcmUpto (Nat.sqrt M) →
      Residual M C (Icc a M \ F) (pool M F) := by
  obtain ⟨C,cp,h⟩ := safe_lists
  refine ⟨C,?_⟩
  filter_upwards [base,wide_rates cp,h,digit_loss (budget C),
    eventually_ge_atTop ((4*C*(budget C+1))^2)] with M b rt ok loss big a F allowed room left right den
  obtain ⟨⟨U,old,good⟩,⟨S,sz,prop⟩⟩ := ok F allowed
  have sub : S ⊆ pool M F := fun z hz => (pool_spec M F z).mpr (prop z hz)
  obtain ⟨lo,hi⟩ := pool_mass b cp (sz.trans (Nat.mul_le_mul_left C (card_le_card sub)))
  have cov : Coverage (cut M) (Nat.sqrt M) U (fun _ => budget C) := by
    intro t l r p x hp e
    have h : Nat.sqrt M ≤ M/t := (Nat.le_div_iff_mul_le (by omega)).mpr
      ((Nat.mul_le_mul_left _ r).trans (Nat.sqrt_le M))
    have pt : p ≤ t := by
      rw [e]; exact Nat.le_self_pow (by omega) _
    exact inverse_coverage hp (pt.trans (r.trans h)) cp ((Nat.le_sqrt'.mpr big).trans h)
      (good t l r p x hp e).1 (good t l r p x hp e).2
  have transfer (z : ℕ) (s : Safe M (J M \ F) z) : Safe M (Icc a M \ F) z := by
    obtain ⟨a₁,a₂,a₃,e,l,hz⟩ := s
    exact ⟨mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),(mem_sdiff.mp a₁).2⟩,
      mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),(mem_sdiff.mp a₂).2⟩,
      mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),(mem_sdiff.mp a₃).2⟩,e,l,hz⟩
  have u : Lists (Icc a M \ F) M (cut M) (Nat.sqrt M) U := by
    intro t l h p j hp e
    obtain ⟨x,y⟩ := old t l h p j hp e
    exact ⟨x,fun z hz => transfer z (y z hz)⟩
  obtain ⟨A₁,ss,out,_,kept,safe,_,nonneg,cost⟩ :=
    descending_digit_clearing_bounded u cov den
  refine ⟨rt,lo,hi,A₁,ss,out,pool_kept kept (fun z hz => ⟨transfer z ((pool_spec M F z).mp hz).1,((pool_spec M F z).mp hz).2⟩),?_,?_⟩
  · intro z hz
    exact ⟨(safe z hz).2,selected_dvd u (safe z hz).1⟩
  have v : (M:ℝ) * ((mass (Icc a M \ F):ℝ) - (mass A₁:ℝ)) ≤
      2 * ((∑ _ ∈ Ioc (cut M) (Nat.sqrt M), budget C : ℕ):ℝ) := by exact_mod_cast cost
  have w : 0 ≤ (mass (Icc a M \ F):ℝ) - (mass A₁:ℝ) := by exact_mod_cast nonneg
  have mp : (100:ℝ) ≤ M := by exact_mod_cast b.1
  have l : (mass (Icc a M \ F):ℝ) - (mass A₁:ℝ) ≤ 1/log M/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by linarith)
    linarith only [loss,v]
  have lpos : 0 < log M := log_pos (by linarith)
  push_cast
  rw [show 2/log M = 2*(1/log M) by ring] at left
  constructor <;> linarith only [one_div_pos.mpr lpos, left, right, l, w]

theorem finish_variable {a : ℕ} (room : 2*a+2 ≤ M) (b : Base M) (sep : Separated M (pool M F))
    (rem : Residual M C (Icc a M \ F) (pool M F)) : Completed M (Icc a M \ F) := by
  obtain ⟨rt,pl,ph,A₁,sub,out,kept,safe,xl,xh⟩ := rem
  obtain ⟨lo,hi,ρ,rp,ru,rare,mean,tail⟩ := rt.2 _ _ pl ph xl xh
  have m := b.1
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have sz : ((pool M F).card:ℝ) ≤ M := by
    have s : pool M F ⊆ range M := fun z hz => mem_range.mpr
      ((pool_spec M F z).mp hz).1.2.2.2.2.2
    exact Nat.cast_le.mpr ((card_le_card s).trans_eq (card_range _))
  have hl (n : ℕ) (hn : n ∈ pool M F) : (M:ℝ)/2 ≤ n := by
    have t : (M:ℝ) < 2*n := by exact_mod_cast ((pool_spec M F n).mp hn).1.2.2.2.2.1
    linarith
  let _ : NeZero (Nat.lcmUpto (cut M)) := ⟨Nat.lcmUpto_ne_zero _⟩
  obtain ⟨_,T,hT,eq⟩ := exact_completion_of_fourier_separation mp rt.1 rp ru rare sz hl
    (fun n hn => ((pool_spec M F n).mp hn).2) (by simpa only [mass,one_div] using ph)
    lo hi (excess_grid out) mean (show (0:ℝ)<1 by norm_num)
    (fun h x y z => by rw [one_mul];exact sep h x y z) tail
  have deletions : ∀ z ∈ (Icc a M \ F) \ (A₁ \ T),
      Safe M (Icc a M \ F) z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M) := by
    intro z hz
    obtain ⟨inside,outside⟩ := mem_sdiff.mp hz
    by_cases f : z ∈ T
    · obtain ⟨s,d⟩ := (pool_spec M F z).mp (hT f)
      obtain ⟨a₁,a₂,a₃,e,l,hz⟩ := s
      exact ⟨⟨mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),(mem_sdiff.mp a₁).2⟩,
        mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),(mem_sdiff.mp a₂).2⟩,
        mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),(mem_sdiff.mp a₃).2⟩,e,l,hz⟩,d.trans (mono_lcm (cut_le (by omega)))⟩
    exact safe z (mem_sdiff.mpr ⟨inside,fun k => outside (mem_sdiff.mpr ⟨k,f⟩)⟩)
  refine ⟨A₁ \ T,sdiff_subset.trans sub,?_,no_new (fun z hz => (deletions z hz).1),
    ⟨fun h => sub (mem_sdiff.mp h).1,?_⟩,deletions⟩
  · have h : mass T = mass A₁ - 1 := by simpa only [mass,one_div] using eq
    rw [show mass (A₁ \ T) = mass A₁ - mass T from sum_sdiff_eq_sub (hT.trans kept),
      h,sub_sub_cancel]
  · intro h
    by_contra f
    exact (lt_irrefl M) (deletions M (mem_sdiff.mpr ⟨h,f⟩)).1.2.2.2.2.2

theorem variable_completion :
    ∀ᶠ M : ℕ in atTop, ∀ (a : ℕ) (F : Finset ℕ), Allowed M F → 2*a+2 ≤ M →
    1+2/log M ≤ (mass (Icc a M \ F):ℝ) → (mass (Icc a M \ F):ℝ) ≤ 1+8*κ M →
    (mass (Icc a M \ F)).den ∣ Nat.lcmUpto (Nat.sqrt M) → Completed M (Icc a M \ F) := by
  obtain ⟨_,r⟩ := residual
  filter_upwards [base,r,Scheme15Pool.separation] with M b h sp a F ok room l u den
  exact finish_variable room b (sp F ok) (h a F ok room l u den)

end
end Erdos287.Scheme16
