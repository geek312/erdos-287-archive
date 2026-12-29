import Erdos287.Scheme14Dense
namespace Erdos287.Scheme14
open Filter Finset Real Scheme13Spacing Scheme13Far
noncomputable section
set_option maxHeartbeats 1600000
variable {K X Y D b : ℕ} {c : ℝ} {Z T : Finset ℕ}

theorem sub_pack (hb : 0 < b) (sz : Size K c X T.card)
    (hx : X ≤ Y) (v : ∀ z ∈ T, (X:ℝ)/exp 1 < z ∧ z < X ∧ Pair D Y b z) :
    Pack K c X :=
  ⟨T,sz,apart_many hb (fun z hz => (v z hz).2.2),fun z hz =>
    ⟨(v z hz).1,(v z hz).2.1,fun _ hs hu => (v z hz).2.2.avoid hx hs hu⟩⟩

theorem Pack.mono {K' : ℕ} {a : ℝ} (h : Pack K c X) (hk : K ≤ K') (ha : a ≤ c) :
    Pack K' a X := by
  obtain ⟨T,hT,t⟩ := h
  exact ⟨T,hT.weaken hk ha,t⟩

theorem Size.half (h : Size K c Y Z.card) (big : Z.card ≤ 2*T.card) :
    Size K (c/2) Y T.card := by
  have hl : (Z.card:ℝ) ≤ 2*T.card := by exact_mod_cast big
  have ht := h.trans (mul_le_mul_of_nonneg_right hl (pow_nonneg (loss_pos Y).le _))
  unfold Size
  linarith

def Either (K : ℕ) (a : ℝ) (X Y : ℕ) : Prop := Pack K a X ∨ Pack K a Y

theorem Either.mono {K' : ℕ} {a : ℝ} (h : Either K c X Y) (hk : K ≤ K') (ha : a ≤ c) :
    Either K' a X Y := Or.imp (fun v => v.mono hk ha) (fun v => v.mono hk ha) h

theorem near_count {r : ℝ} (hr : 3/exp 1 < r) :
    ∃ (K : ℕ) (a : ℝ), 0 < K ∧ 0 < a ∧
      ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, r*X ≤ Y → (Y:ℝ) ≤ 2*X → Either K a X Y := by
  have ep := exp_pos 1
  have rp := lt_trans (by positivity : 0 < 3/exp 1) hr
  have e3 : exp 1 < 3 := by linarith [exp_one_lt_d9]
  have r1 : 1 < r := lt_trans ((lt_div_iff₀ ep).mpr (by linarith)) hr
  obtain ⟨c,hc,hu⟩ := exists_between (show 1/(exp 1*r)<1/3 by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(div_lt_iff₀ ep).mp hr])
  have cp : 0 < c := lt_trans (by positivity) hc

  obtain ⟨K,D,v,hK,_,hv,q⟩ := half_interval cp hu
  obtain ⟨Z₀,hZ⟩ := eventually_atTop.mp q
  let a := min (v/2) (v/2 / ((1:ℕ) * (2:ℝ)^(17*K)))
  refine ⟨K,a,hK,by unfold a;positivity,?_⟩
  filter_upwards [eventually_ge_atTop Z₀,eventually_ge_atTop 2] with X hx h2 Y hxy hy
  have le : X ≤ Y := Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) X) r1.le).trans hxy)
  obtain ⟨b,hb,_,Z,sz,u⟩ := hZ Y (hx.trans le)
  let T := Z.filter (· < X)
  have hsub : T ⊆ Z := filter_subset _ _
  by_cases big : Z.card ≤ 2*T.card
  · left
    have hsq : Y ≤ X^2 := by
      have hh : Y ≤ 2*X := by exact_mod_cast hy
      rw [pow_two]
      exact hh.trans (Nat.mul_le_mul_right X h2)
    have ss := (sz.half big).move (by positivity) (by omega) (by omega) (D:=1)
      (by decide) (by simpa using le) hsq
    refine sub_pack (D:=D) (Y:=Y) hb (ss.weaken le_rfl (min_le_right _ _)) le ?_
    intro z hz
    obtain ⟨hz',lt⟩ := mem_filter.mp hz
    obtain ⟨lo,_,pr⟩ := u z hz'
    refine ⟨lt_of_le_of_lt ?_ lo,lt,pr⟩
    have ce := (div_lt_iff₀ (mul_pos ep rp)).mp hc
    rw [div_le_iff₀ ep]
    calc
      (X:ℝ) ≤ (c*(exp 1*r))*X := le_mul_of_one_le_left (by positivity) ce.le
      _ = c*(r*X)*exp 1 := by ring
      _ ≤ _ := by gcongr
  · right
    have zbig : Z.card ≤ 2*(Z \ T).card := by rw [card_sdiff_of_subset hsub];omega
    refine sub_pack (D:=D) (Y:=Y) hb ((sz.half zbig).weaken le_rfl (min_le_left _ _)) le_rfl ?_
    intro z hz
    obtain ⟨hz',nt⟩ := mem_sdiff.mp hz
    have ge : X ≤ z := le_of_not_gt (fun he => nt (mem_filter.mpr ⟨hz',he⟩))
    refine ⟨?_,(u z hz').2⟩
    rw [div_lt_iff₀ ep]
    exact hy.trans_lt (by
      rw [mul_comm (z:ℝ)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by linarith [exp_one_gt_d9])
        (Nat.cast_le.mpr ge) (by positivity) (by exact_mod_cast (show 0 < z by omega)))

end
end Erdos287.Scheme14
