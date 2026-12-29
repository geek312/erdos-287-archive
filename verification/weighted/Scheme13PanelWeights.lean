import verification.weighted.Scheme13UniformRows

/-! The grid spacing can be removed because only finitely many
support cardinalities and relevant integral capacities are possible. -/
namespace Erdos287.Scheme13PanelWeights
open Real Finset Filter Scheme13Polytope Scheme13UniformRows Scheme13WindowDual
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] {M E I : ℝ} {w x u p r : ι → ℝ}

theorem round (he : 0 ≤ E) (G d : ℕ) :
    ∀ᶠ s : ℕ in atTop, s*G ≤ period s E*d → (G:ℝ) ≤ (1+E)*d := by
  by_cases h : (G:ℝ) ≤ (1+E)*d
  · exact Eventually.of_forall (fun _ _ => h)
  have q := sub_pos.mpr (lt_of_not_ge h)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((d:ℝ)/(G-(1+E)*d)))] with s hs l
  have u : (s:ℝ)*G ≤ (period s E:ℝ)*d := by exact_mod_cast l
  have a : (period s E:ℝ) ≤ (1+E)*s+1 := by
    unfold period; push_cast
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (s:ℝ)*E)]
  exfalso
  linarith only [u,(div_lt_iff₀ q).mp hs,mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) d)]

theorem choose (he : 0 ≤ E) (hw : ∀ i, 0 ≤ w i)
    (cover : ∀ S, Independent E x S → ∑ i ∈ S, w i ≤ 1)
    (pass : 1 < score r w) :
    ∃ (S : Finset ι) (d : ℕ), 0 < d ∧ S.Nonempty ∧
      (S.card:ℝ) ≤ (1+E)*d ∧ (d:ℝ) < ∑ i ∈ S, r i := by
  have h : ∀ᶠ s : ℕ in atTop, ∀ S : Finset ι, ∀ d : Fin (S.card+1),
      s*S.card ≤ period s E*d.val → (S.card:ℝ) ≤ (1+E)*d.val :=
    eventually_all.mpr fun S => eventually_all.mpr fun d => round he _ _
  obtain ⟨s,hs,b⟩ := ((eventually_gt_atTop 0).and h).exists
  have v : w ∈ poly (family s E x) := by
    refine ⟨hw,?_⟩
    intro A ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact cover _ (independent s E x j)
  obtain ⟨S,d,dp,ne,c,q⟩ := pick hs v pass
  refine ⟨S,d,dp,ne,?_,q⟩
  rcases le_total d S.card with z|z
  · exact b S ⟨d,by omega⟩ c
  have a : (S.card:ℝ) ≤ d := by exact_mod_cast z
  exact a.trans (le_mul_of_one_le_left (by positivity) (by linarith))

theorem select (he : 0 ≤ E) (hi : 0 < I) (hm : 0 < M)
    (hw : ∀ i, 0 < w i)
    (cover : ∀ S, Independent E x S → ∑ i ∈ S, w i ≤ M)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (cost : ∀ i, (u i)^2 ≤ I*p i*r i)
    (pass : M*I*(∑ i, p i/w i) < (∑ i, u i)^2) :
    ∃ (S : Finset ι) (d : ℕ), 0 < d ∧ S.Nonempty ∧
      (S.card:ℝ) ≤ (1+E)*d ∧ (d:ℝ) < ∑ i ∈ S, r i := by
  let y := fun i => w i/M
  have yp : ∀ i, 0 ≤ y i := fun i => div_nonneg (hw i).le hm.le
  have z : ∀ S, Independent E x S → ∑ i ∈ S, y i ≤ 1 := by
    intro S h
    unfold y; rw [← sum_div,div_le_one hm]
    exact cover _ h
  apply choose he yp z
  have pk : ∀ i, 0 ≤ M*I*(p i/w i) :=
    fun i => mul_nonneg (mul_pos hm hi).le (div_nonneg (hp i) (hw i).le)
  have v : (∑ i, u i)^2 ≤ score r y * ∑ i, M*I*(p i/w i) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg (hr i) (yp i))
      (fun i _ => pk i)
    intro i _
    refine (cost i).trans_eq ?_
    have a := hw i
    unfold y
    field_simp
  rw [← mul_sum] at v
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ M*I*(∑ i, p i/w i) by
    rw [mul_sum]; exact sum_nonneg (fun i _ => pk i))
  rw [one_mul]
  exact pass.trans_le v

end
end Erdos287.Scheme13PanelWeights
