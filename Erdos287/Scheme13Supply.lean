import Erdos287.Scheme13VariableTest

/-! Row supply for every G > 4d. All parameters precede the choice of slopes. -/
namespace Erdos287.Scheme13Supply
open Filter Topology Real Scheme5 Scheme11GroupLimits Scheme12Transfer
open Scheme13Product Scheme13VariableTest Scheme13FixedTrials Scheme13Window
noncomputable section

variable {G d m : ℕ} {b δ μ β : ℝ}

theorem parameters (hd : 0 < d) (hg : 4*d < G) :
    ∃ (b δ μ β : ℝ) (a : ℕ), 0 < b ∧ 0 < δ ∧ b+2*δ < 1/2 ∧ 0 < μ ∧ 0 < β ∧
      (d:ℝ)*G+d*β*μ < G*μ ∧ 0 < a ∧ 2/b < β*retained a^2 := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have gd : 4*(d:ℝ) < G := by exact_mod_cast hg
  obtain ⟨β,hβ,hβ'⟩ := exists_between (show (4:ℝ) < G/d by
    rw [lt_div_iff₀ dp]; exact gd)
  have hp : 0 < β := by linarith
  obtain ⟨b,hb,hb'⟩ := exists_between (show 2/β < 1/2 by
    rw [div_lt_iff₀ hp]; linarith)
  have bp : 0 < b := lt_trans (by positivity) hb
  have hh : 2/b < β := (div_lt_iff₀ bp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hb)
  have t := (retained_limit.pow 2).const_mul β
  rw [one_pow,mul_one] at t
  obtain ⟨a,hp',ha⟩ := ((t.eventually_const_lt hh).and (eventually_gt_atTop 0)).exists
  have gap : 0 < (G:ℝ)-d*β := sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ dp).mp hβ')
  obtain ⟨μ,hm⟩ := exists_gt ((d:ℝ)*G/((G:ℝ)-d*β))
  refine ⟨b,(1/2-b)/4,μ,β,a,bp,by linarith,by linarith,
    lt_of_le_of_lt (by positivity) hm,hp,?_,ha,hp'⟩
  linarith only [(div_lt_iff₀ gap).mp hm]

theorem growing (hG : 0 < G) (a : ℕ) :
    Tendsto (fun m : ℕ => log (breadth (G*m) a)) atTop atTop := by
  apply tendsto_log_atTop.comp
  have h := (castTop.const_mul_atTop (show 0 < (G:ℝ) by positivity)).atTop_div_const
    (show 0 < (a+1:ℝ) by positivity)
  simpa only [breadth,Nat.cast_mul] using h

theorem arbitrary_pass (hd : 0 < d) (hg : 4*d < G) :
    ∃ (b δ μ β : ℝ) (a : ℕ), 0 < b ∧ 0 < δ ∧ b+2*δ < 1/2 ∧ 0 < μ ∧ 0 < β ∧
      (d:ℝ)*G+d*β*μ < G*μ ∧ 0 < a ∧ ∀ᶠ m in atTop, 0 < m ∧ 2 ≤ G*m ∧
      1 < breadth (G*m) a ∧ Pass (G*m) a b δ μ β := by
  obtain ⟨b,δ,μ,β,a,hb,hδ,hlt,hm,hβ,gap,ha,pair⟩ := parameters hd hg
  refine ⟨b,δ,μ,β,a,hb,hδ,hlt,hm,hβ,gap,ha,?_⟩
  have hr := retained_pos ha
  have h := growing (show 0 < G by omega) a
  filter_upwards [h.eventually_ge_atTop 2,h.eventually (eventually_gt_atTop
    (μ/(retained a*δ)+11/10)),eventually_gt_atTop 0] with m hl hf mp
  have hK : 2 ≤ G*m := (show 2 ≤ G by omega).trans (Nat.le_mul_of_pos_right _ mp)
  have hw : 1 < breadth (G*m) a :=
    (log_pos_iff (by unfold breadth; positivity : 0 ≤ breadth (G*m) a)).mp (by linarith)
  refine ⟨mp,hK,hw,product_pass ha hK hl hδ hb hm hβ ?_ pair⟩
  have hh := (div_lt_iff₀ (mul_pos hr hδ)).mp (lt_sub_iff_add_lt.mpr hf)
  linarith only [hh]

theorem control {a : ℕ} {A : Fin G × Fin m → ℕ}
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hb : 0 < b) (hd : 0 < δ) (hu : b+2*δ < 1/2) (hm : 0 < μ) (hβ : 0 ≤ β)
    (hk : 2 ≤ G*m) (hw : 1 < breadth (G*m) a) (pass : Pass (G*m) a b δ μ β) (s : Span) :
    ∀ᶠ N in atTop, ∃ w : ℕ → ℝ, (∀ n ∈ win s N, 0 ≤ w n) ∧
      ControlledMoments μ β (win s N) w (count A) := by
  have hS := ceiling_bound hw
  have hs := (zero_lt_one.trans hw).trans_le hS
  obtain ⟨n,strict⟩ := smooth_strict hs pass
  apply controlled_of_approximation hm hβ strict
  have hh : breadth (G*m) a-1 ≤ 1/(δ/ceiling (G*m) a) := by
    rw [one_div,inv_div]
    exact (sub_le_self _ zero_le_one).trans (hS.trans (le_div_self hs.le hd (by linarith)))
  obtain ⟨k,hk'⟩ : ∃ k, G*m=k+2 := ⟨G*m-2,by omega⟩
  rw [hk'] at hs hh ⊢
  exact approximation hk' hpos hinj
    (test_mapped (K:=k+2) (W:=breadth (k+2) a) (n:=n) hd hs)
    hb hd hu (mapped_I hd hs hh) (mapped_J hd hs hh) (mapped_C hd hs hh) s

theorem row_supply (hd : 0 < d) (hg : 4*d < G) :
    ∀ᶠ m : ℕ in atTop, ∀ A : Fin G × Fin m → ℕ, (∀ z, 0 < A z) → Function.Injective A →
      ∀ s : Span, ∀ᶠ N in atTop,
        ∃ n ∈ win s N, ∃ g h : Fin G, g.val < h.val ∧ ValidDiff G d g h ∧
          (∃ i, Nat.Prime (A (g,i)*n+1)) ∧ ∃ j, Nat.Prime (A (h,j)*n+1) := by
  obtain ⟨b,δ,μ,β,a,hb,hδ,hlt,hμ,hβ,gap,_,pass⟩ := arbitrary_pass hd hg
  filter_upwards [pass] with m hm A ha inj s
  obtain ⟨_,hk,hw,p⟩ := hm
  filter_upwards [control ha inj hb hδ hlt hμ hβ.le hk hw p s] with N hn
  obtain ⟨w,hw,hc⟩ := hn
  have test := moment_surplus_of_controlled (by omega) hμ gap hc
  obtain ⟨n,hn,g,h,gh,valid,p₁,p₂⟩ :=
    pair_of_moment_surplus hd (by omega) hw test
  obtain ⟨i,hi⟩ := Finset.card_pos.mp p₁
  obtain ⟨j,hj⟩ := Finset.card_pos.mp p₂
  exact ⟨n,hn,g,h,gh,valid,⟨i,(Finset.mem_filter.mp hi).2⟩,j,(Finset.mem_filter.mp hj).2⟩

end
end Erdos287.Scheme13Supply
