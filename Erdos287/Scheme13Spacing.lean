import Erdos287.Scheme13UnconditionalClosure

/-! Real centres can be embedded, with arbitrary accuracy, into an existing
integral grid. The same scale parameter also controls the window width. -/
namespace Erdos287.Scheme13Spacing
open Filter Real Topology Finset Scheme5 Scheme6 Scheme9Isolation Scheme13Window
noncomputable section

variable {G d : ℕ}

def edge (d : ℕ) (g h : Fin G) : Prop :=
  g.val < h.val ∧ d ≤ h.val-g.val ∧ h.val-g.val ≤ G-d

def row (c : Fin G → ℝ) (B : ℕ) (g : Fin G) := ⌊(B:ℝ)*c g⌋₊

structure Plan (G d : ℕ) where
  c : Fin G → ℝ
  nn : ∀ g, 0 ≤ c g
  mono : StrictMono c
  lower : Fin G → Fin G → ℝ
  upper : Fin G → Fin G → ℝ
  fits : ∀ g h, edge d g h → 0 < lower g h ∧ 0 < upper g h ∧
    lower g h * (c h-c g) < 1 ∧ 1 < upper g h * (c h-c g)

theorem row_limit (p : Plan G d) (g : Fin G) :
    Tendsto (fun B : ℕ => (row p.c B g:ℝ)/B) atTop (𝓝 (p.c g)) := by
  have hp := p.nn g
  have h := (tendsto_const_nhds (x:=p.c g)).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with B hB
    have hs : (B:ℝ)*p.c g < row p.c B g+1 := Nat.lt_floor_add_one _
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with B hB
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact Nat.floor_le (by positivity)

theorem choose_scale (p : Plan G d) :
    ∃ B : ℕ, 2 ≤ B ∧ StrictMono (row p.c B) ∧
      ∀ g h, edge d g h →
        p.lower g h*((row p.c B h:ℝ)-row p.c B g+1) < B ∧
        (B:ℝ)+1 < p.upper g h*((row p.c B h:ℝ)-row p.c B g-1) := by
  have hm : ∀ᶠ B in atTop, StrictMono (row p.c B) := by
    unfold StrictMono
    refine eventually_all.mpr fun g => eventually_all.mpr fun h => ?_
    by_cases he : g < h
    · filter_upwards [(row_limit p g).eventually_lt (row_limit p h) (p.mono he)] with B hb _
      exact lt_of_not_ge (fun hn =>
        hb.not_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)))
    · exact Eventually.of_forall fun _ hh => False.elim (he hh)
  apply Eventually.exists (f:=atTop)
  refine (eventually_ge_atTop 2).and (hm.and ?_)
  refine eventually_all.mpr fun g => eventually_all.mpr fun h => ?_
  by_cases he : edge d g h
  · obtain ⟨_,_,lo,hi⟩ := p.fits g h he
    have dif := (row_limit p h).sub (row_limit p g)
    have r := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
    have l := (dif.add r).const_mul (p.lower g h)
    have u := (dif.sub r).const_mul (p.upper g h)
    have v := (tendsto_const_nhds (x:=(1:ℝ))).add r
    rw [add_zero] at l v
    rw [sub_zero] at u
    filter_upwards [l.eventually_lt_const lo,v.eventually_lt u hi,eventually_gt_atTop 0]
      with B h₁ h₂ hB _
    constructor
    · field_simp at h₁
      linarith only [h₁]
    · field_simp at h₂
      linarith only [h₂]
  · exact Eventually.of_forall fun _ hh => False.elim (he hh)

end
end Erdos287.Scheme13Spacing
