import Erdos287.Scheme15SmoothFactors
import Erdos287.Scheme15SmoothPowers

/-! Smooth numbers of prescribed parity avoiding one specified prime.
The stronger form controls every prime power dividing each selected integer. -/
namespace Erdos287.Scheme15Smooth
open Finset Filter Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {a b : ℝ}

theorem lcm_supply (ha : 0<a) (hab : a<b) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ Z : ℝ in atTop, ∀ p r : ℕ, p.Prime → r<2 → (p=2 → r=1) →
      ∃ S : Finset ℕ, c*Z ≤ S.card ∧ ∀ n ∈ S,
        a*Z<n ∧ (n:ℝ)<b*Z ∧ n%2=r ∧ ¬ p∣n ∧ n ∣ Nat.lcmUpto ⌊Z^((1:ℝ)/10)⌋₊ := by
  obtain ⟨c,hc,h⟩ := smooth_supply ha hab
  have hb := ha.trans hab
  have lim := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h, eventually_ge_atTop 1,lim.eventually_ge_atTop ((16*b/c)^2)]
    with Z main hz hy
  intro p r hp hr cp
  obtain ⟨S,sz,props⟩ := main p r hp hr cp
  let Y := Z^((1:ℝ)/10)
  have xp := zero_lt_one.trans_le hz
  have yp : 1 ≤ Y := one_le_rpow hz (by norm_num)
  have root : 16*b/c ≤ √Y := (Real.le_sqrt (by positivity) (zero_le_one.trans yp)).mpr hy
  let M := ⌊b*Z⌋₊
  let V := (Ioc 0 M).filter (proper Y)
  have vu : (V.card:ℝ) ≤ c/2*Z := by
    refine (proper_count yp M).trans ?_
    rw [div_le_iff₀ (Real.sqrt_pos_of_pos (zero_lt_one.trans_le yp))]
    have m : (M:ℝ) ≤ b*Z := Nat.floor_le (by positivity)
    have v := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp root) xp.le
    linarith only [m,v]
  refine ⟨S \ V,?_,?_⟩
  · have w : S ⊆ S \ V ∪ V := fun n hn => by
      by_cases e : n ∈ V
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,e⟩)
    have t : (S.card:ℝ) ≤ (S \ V).card + (V.card:ℝ) :=
      by exact_mod_cast (card_le_card w).trans (card_union_le _ _)
    linarith only [t,vu,sz]
  intro n hn
  obtain ⟨u,v⟩ := mem_sdiff.mp hn
  obtain ⟨l,h',e,nd,small⟩ := props n u
  have pos := Nat.cast_pos.mp ((mul_pos ha xp).trans l)
  exact ⟨l,h',e,nd,lcm_of_smooth pos yp small
    (fun bad => v (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,Nat.le_floor h'.le⟩,bad⟩))⟩

theorem uniform_smooth_supply (ha : 0<a) (hab : a<b) {δ : ℝ} (hd : 0<δ) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ M : ℝ in atTop, ∀ Z : ℝ, M^δ ≤ Z → Z ≤ M →
      ∀ p r : ℕ, p.Prime → r<2 → (p=2 → r=1) →
      ∃ S : Finset ℕ, c*Z ≤ S.card ∧ ∀ n ∈ S,
        a*Z<n ∧ (n:ℝ)<b*Z ∧ n%2=r ∧ ¬ p∣n ∧ n ∣ Nat.lcmUpto ⌊M^((1:ℝ)/10)⌋₊ := by
  obtain ⟨c,hc,h⟩ := lcm_supply ha hab
  obtain ⟨L,hL⟩ := eventually_atTop.mp h
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop 1,(tendsto_rpow_atTop hd).eventually_ge_atTop L]
    with M hm hM
  intro Z lo hi p r hp hr cp
  obtain ⟨S,sz,props⟩ := hL Z (hM.trans lo) p r hp hr cp
  have zl : 0 ≤ Z := (rpow_nonneg (zero_le_one.trans hm) δ).trans lo
  have u : ⌊Z^((1:ℝ)/10)⌋₊ ≤ ⌊M^((1:ℝ)/10)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow zl hi (by norm_num))
  refine ⟨S,sz,?_⟩
  intro n hn
  obtain ⟨l,h',e,nd,dv⟩ := props n hn
  refine ⟨l,h',e,nd,dv.trans ?_⟩
  apply Finset.lcm_dvd
  intro i h
  exact dvd_lcm (mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans u⟩)

end
end Erdos287.Scheme15Smooth
