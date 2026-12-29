import Erdos287.Scheme14NearQuantity

/-! A finite family of distance profiles covers a compact interval of ratios.
The dimension, the lower count and the starting point are uniform. -/
namespace Erdos287.Scheme14
open Filter Finset Real Scheme13Spacing Scheme13Far
noncomputable section
set_option maxHeartbeats 1500000

def Bin (j K : ℕ) (c : ℝ) (X : ℕ) : Prop :=
  ∀ Y : ℕ, X ≤ Y → (j:ℝ)*X ≤ 100*Y → 100*(Y:ℝ) ≤ (j+1:ℝ)*X →
    Either K c X Y

theorem far_bin {j : ℕ} (hj : 200 ≤ j) :
    ∃ (K : ℕ) (c : ℝ), 0 < K ∧ 0 < c ∧ ∀ᶠ X in atTop, Bin j K c X := by
  classical
  have jp : (200:ℝ) ≤ j := by exact_mod_cast hj
  have jpos : 0 < (j:ℝ) := by linarith
  have ep := exp_pos 1
  have bound : (j:ℝ)+305 < exp 1 * j := by
    linarith [mul_lt_mul_of_pos_right exp_one_gt_d9 jpos]
  let p : Plan 5 1 := {
    c := fun g => point j g / (100:ℝ)
    nn := fun _ => by positivity
    mono := by
      intro g h e
      have : point j g < point j h := by
        rcases point_gap hj (g:=g) (h:=h) e with s|s <;> omega
      exact div_lt_div_of_pos_right (by exact_mod_cast this) (by norm_num)
    lower := fun g h => if apart g h then 100/(exp 1*j) else 1/exp 1
    upper := fun g h => if apart g h then 100/(j+1:ℝ) else 1
    fits := by
      intro g h e
      rcases point_gap hj e.1 with ⟨a,b,c⟩|⟨a,b,c⟩
      · rw [if_pos a,if_pos a]
        have u : (point j h:ℝ) ≤ (point j g:ℝ)+((j:ℝ)+305) := by
          exact_mod_cast (show point j h ≤ point j g + (j+305) by omega)
        have l : (point j g:ℝ)+((j:ℝ)+2) ≤ point j h := by
          exact_mod_cast (show point j g+(j+2) ≤ point j h by omega)
        refine ⟨by positivity,by positivity,?_,?_⟩ <;> field_simp <;> linarith
      · rw [if_neg a,if_neg a]
        have u : (point j h:ℝ) ≤ (point j g:ℝ)+202 := by
          exact_mod_cast (show point j h ≤ point j g+202 by omega)
        have l : (point j g:ℝ)+101 ≤ point j h := by
          exact_mod_cast (show point j g+101 ≤ point j h by omega)
        refine ⟨by positivity,by positivity,?_,?_⟩ <;> field_simp <;> linarith [exp_one_gt_d9] }

  obtain ⟨m,mp,S⟩ := (half_supply (G:=5) (d:=1) (by decide) (by decide)).exists
  obtain ⟨D,c,_,hc,H⟩ := force_many mp S p
  obtain ⟨M,hM⟩ := eventually_atTop.mp H
  let v := min c (c/((1:ℕ)*(2:ℝ)^(17*(5*m))))
  refine ⟨5*m,v,by omega,by unfold v;positivity,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (j+1)] with X hx hu Y le lo hi
  obtain ⟨g,h,_,b,hb,_,T,sz,f⟩ := hM Y (hx.trans le)
  by_cases a : apart g h
  · left
    have hsq : Y ≤ X^2 := by
      have hy : Y ≤ (j+1)*X := by exact_mod_cast
        (show (Y:ℝ) ≤ (j+1:ℝ)*X by linarith)
      rw [pow_two]
      exact hy.trans (Nat.mul_le_mul_right _ hu)
    have ss := sz.move hc (by omega) (by omega) (D:=1) (by decide) (by simpa using le) hsq
    refine sub_pack (Y:=Y) (D:=D) hb (ss.weaken le_rfl (min_le_right _ _)) le ?_
    intro z hz
    obtain ⟨l,u,t⟩ := f z hz
    dsimp only [p] at l u
    rw [if_pos a] at l u
    have x : (z:ℝ) < X := u.trans_le (by field_simp; linarith)
    exact ⟨lt_of_le_of_lt (by field_simp; linarith) l,by exact_mod_cast x,t⟩
  · right
    refine sub_pack (Y:=Y) (D:=D) hb (sz.weaken le_rfl (min_le_left _ _)) le_rfl ?_
    intro z hz
    obtain ⟨l,u,t⟩ := f z hz
    dsimp only [p] at l u
    rw [if_neg a] at l u
    rw [one_mul] at u
    exact ⟨by simpa only [one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm] using l,by exact_mod_cast u,t⟩

theorem all_bins (J : ℕ) :
    ∃ (K : ℕ) (c : ℝ), 0 < K ∧ 0 < c ∧
      ∀ᶠ X in atTop, ∀ j : ℕ, j ≤ J → 200 ≤ j → Bin j K c X := by
  induction J with
  | zero => exact ⟨1,1,by decide,zero_lt_one,Eventually.of_forall (by intros;omega)⟩
  | succ J ih =>
    obtain ⟨K,c,hk,hc,H⟩ := ih
    by_cases h : 200 ≤ J+1
    · obtain ⟨K',c',hk',hc',H'⟩ := far_bin h
      refine ⟨K+K',min c c',by omega,by positivity,?_⟩
      filter_upwards [H,H'] with X r t j hj hp Y le lo hi
      rcases Nat.eq_or_lt_of_le hj with e|e
      · subst j
        exact (t Y le lo hi).mono (by omega) (min_le_right _ _)
      · exact (r j (by omega) hp Y le lo hi).mono (by omega) (min_le_left _ _)
    · exact ⟨K,c,hk,hc,Eventually.of_forall (by intros;omega)⟩

theorem half_level_two_scale_disjoint {r R : ℝ} (hr : 3/exp 1 < r) (_hR : r < R) :
    ∃ (K : ℕ) (c : ℝ), 0 < K ∧ 0 < c ∧
      ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, r*X ≤ Y → (Y:ℝ) ≤ R*X → Pack K c X ∨ Pack K c Y := by
  obtain ⟨K,c,hk,hc,H⟩ := near_count hr
  obtain ⟨K',c',_,hc',H'⟩ := all_bins ⌊100*R⌋₊
  refine ⟨K+K',min c c',by omega,by positivity,?_⟩
  filter_upwards [H,H',eventually_gt_atTop 0] with X h t hx Y lo hi
  rcases le_total (Y:ℝ) (2*X) with sm|ge
  · exact (h Y lo sm).mono (by omega) (min_le_left _ _)
  have xp : 0 < (X:ℝ) := by positivity
  have le : X ≤ Y := by exact_mod_cast (show (X:ℝ) ≤ Y by linarith)
  let u := 100*(Y:ℝ)/X
  have a : 200 ≤ u := (le_div_iff₀ xp).mpr (by linarith)
  have b : u ≤ 100*R := (div_le_iff₀ xp).mpr (by linarith)
  have mj : 200 ≤ ⌊u⌋₊ := Nat.le_floor (by norm_num;exact a)
  have L := (le_div_iff₀ xp).mp (Nat.floor_le (by linarith : 0 ≤ u))
  have U := (div_le_iff₀ xp).mp (Nat.lt_floor_add_one u).le
  exact (t _ (Nat.floor_mono b) mj Y le L U).mono (by omega) (min_le_right _ _)
theorem Pack.real {K M : ℕ} {c : ℝ} (h : Pack K c M) :
    ∃ Z : Finset ℕ, Size K c M Z.card ∧ Separated Z ∧ ∀ S : Finset ℕ,
      M ∈ S → (∀ n ∈ S, 0 < n ∧ n ≤ M) → (∑ n ∈ S, 1/(n:ℝ)) = 1 →
      ∀ z ∈ Z, (M:ℝ)/exp 1 < z ∧ z+1 < M ∧ z ∉ S ∧ z+1 ∉ S := by
  obtain ⟨Z,sz,sep,u⟩ := h
  refine ⟨Z,sz,sep,?_⟩
  intro S hm hs ht z hz
  have eq : mass S = 1 := by
    have eq : (mass S : ℝ) = 1 := by simpa [mass,one_div] using ht
    exact_mod_cast eq
  obtain ⟨a,b,p⟩ := u z hz
  obtain ⟨v,w⟩ := p S hs eq
  exact ⟨a,lt_of_le_of_ne b (fun e => w (e.symm ▸ hm)),v,w⟩

theorem half_level_power {r R ε : ℝ} (hr : 3/exp 1 < r) (hR : r < R) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, r*X ≤ Y → (Y:ℝ) ≤ R*X →
    ∃ M : ℕ, (M = X ∨ M = Y) ∧ ∃ Z : Finset ℕ, (M:ℝ)^(1-ε) ≤ Z.card ∧
      Separated Z ∧ ∀ S : Finset ℕ, M ∈ S → (∀ n ∈ S, 0 < n ∧ n ≤ M) →
      (∑ n ∈ S, 1/(n:ℝ)) = 1 →
      ∀ z ∈ Z, (M:ℝ)/exp 1 < z ∧ z+1 < M ∧ z ∉ S ∧ z+1 ∉ S := by
  obtain ⟨K,c,hK,hc,H⟩ := half_level_two_scale_disjoint hr hR
  obtain ⟨N,hN⟩ := eventually_atTop.mp (power_of_size hK hc he)
  have r1 : 1 < r := lt_trans ((lt_div_iff₀ (exp_pos 1)).mpr (by linarith [exp_one_lt_d9])) hr
  filter_upwards [H,eventually_ge_atTop N] with X h hn Y lo hi
  have le := Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) X) r1.le).trans lo)
  rcases h Y lo hi with a|a
  · obtain ⟨Z,s,t⟩ := a.real
    exact ⟨X,.inl rfl,Z,hN _ hn _ s,t⟩
  · obtain ⟨Z,s,t⟩ := a.real
    exact ⟨Y,.inr rfl,Z,hN _ (hn.trans le) _ s,t⟩

end
end Erdos287.Scheme14
