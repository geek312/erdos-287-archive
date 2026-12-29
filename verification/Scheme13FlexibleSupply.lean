import verification.Scheme13RootControl

/-! Any fixed positive auxiliary exponent suffices. The dimension
threshold depends on the exponent and the available strict margins. -/
namespace Erdos287.Scheme13FlexibleSupply
open Filter Topology Real Scheme13Product Scheme13Supply
open Scheme13EndpointAssumption Scheme13RootControl
noncomputable section
set_option maxHeartbeats 1100000
variable {G d m a J : ℕ} {b δ μ β θ α : ℝ}

theorem choose (hd : 0 < d) (hg : 2*d ≤ G)
    (ht : 2*(d:ℝ) < G*θ) (hp : 0 < α) (ha : α ≤ 1) :
    ∃ (b δ μ β : ℝ) (a J : ℕ), 0 < b ∧ 0 < δ ∧ δ ≤ b/3 ∧ 2*δ < 1/2 ∧
      b < θ ∧ b ≤ (θ-b)*J ∧ 2*δ ≤ α ∧ 0 < μ ∧ 0 < β ∧
      (d:ℝ)*G+d*β*μ < G*μ ∧ 0 < a ∧ 2/b < β*retained a^2 := by
  have dp : 0 < (d:ℝ) := by positivity
  have gp : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G by omega)
  obtain ⟨b,b₀,bt⟩ := exists_between ((div_lt_iff₀ gp).mpr (by rwa [mul_comm θ]) :
    2*(d:ℝ)/G < θ)
  have bp : 0 < b := lt_trans (by positivity) b₀
  have v : 2/b < G/(d:ℝ) := by
    rw [div_lt_div_iff₀ bp dp,mul_comm (G:ℝ)]
    exact (div_lt_iff₀ gp).mp b₀
  obtain ⟨β,bb,bg⟩ := exists_between v
  have pos : 0 < β := lt_trans (by positivity) bb
  have t := (retained_limit.pow 2).const_mul β
  rw [one_pow,mul_one] at t
  obtain ⟨a,w,ap⟩ := ((t.eventually_const_lt bb).and (eventually_gt_atTop 0)).exists
  have gap : 0 < (G:ℝ)-d*β := sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ dp).mp bg)
  obtain ⟨μ,hm⟩ := exists_gt ((d:ℝ)*G/((G:ℝ)-d*β))
  obtain ⟨J,hJ⟩ := exists_nat_gt (b/(θ-b))
  have j := (div_lt_iff₀ (sub_pos.mpr bt)).mp hJ
  let δ := min (b/4) (α/8)
  have d₁ : δ ≤ b/4 := min_le_left _ _
  have d₂ : δ ≤ α/8 := min_le_right _ _
  refine ⟨b,δ,μ,β,a,J,bp,by unfold δ; positivity,by linarith,by linarith,
    bt,by linarith,by linarith,lt_of_le_of_lt (by positivity) hm,pos,?_,ap,w⟩
  linarith only [(div_lt_iff₀ gap).mp hm]

theorem eventual_supply (hd : 0 < d) (hg : 2*d ≤ G)
    (ht : 2*(d:ℝ) < G*θ) (hu : θ ≤ 1) (hp : 0 < α) (ha : α ≤ 1) :
    ∀ᶠ m in atTop, 0 < m ∧ (Distribution (G*m) θ α → Supply G d m) := by
  obtain ⟨b,δ,μ,β,a,J,bp,dp,db,du,bt,hj,da,hm,hβ,gap,ap,pair⟩ :=
    choose hd hg ht hp ha
  have hr := retained_pos ap
  have h := growing (show 0 < G by omega) a
  filter_upwards [h.eventually_ge_atTop 2,h.eventually (eventually_gt_atTop
    (μ/(retained a*δ)+11/10)),eventually_gt_atTop 0] with m hl hf mp
  have hK : 2 ≤ G*m := (show 2 ≤ G by omega).trans (Nat.le_mul_of_pos_right _ mp)
  have hw : 1 < breadth (G*m) a :=
    (log_pos_iff (by unfold breadth; positivity : 0 ≤ breadth (G*m) a)).mp (by linarith)
  refine ⟨mp,supply_of_pass hd hg bp dp db du bt hu hj da ha hm hβ.le gap hK hw
    (product_pass ap hK hl dp bp hm hβ ?_ pair)⟩
  have hh := (div_lt_iff₀ (mul_pos hr dp)).mp (lt_sub_iff_add_lt.mpr hf)
  linarith only [hh]

end
end Erdos287.Scheme13FlexibleSupply
