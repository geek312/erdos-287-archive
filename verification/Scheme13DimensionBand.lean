import verification.Scheme13VariableLevel
import verification.Scheme13TestWitness

/-! Short intervals for the minimum logarithmic dimension of the
unweighted moment criterion. The witness is unconditional. Using it to
prove finiteness requires the distribution premise. -/
namespace Erdos287.Scheme13DimensionBand
open Real Scheme13DimensionFloor Scheme13TestWitness Scheme13Conditional145
open Scheme13EndpointAssumption Scheme13Product Scheme13PaddedSupply
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000
variable {K G d r : ℕ} {θ b δ μ β D : ℝ}

def Works (K : ℕ) (θ D : ℝ) :=
  Required K θ D ∧ ∀ L : ℕ, K ≤ L → Distribution L θ (2/D) →
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite

theorem deliver {J : ℕ} (hd : 0 < d) (hg : 2*d ≤ G) (hG : 11 ≤ G)
    (geom : (G:ℝ) < (1+exp 1)*d) (hb : 0 < b) (hδ : 0 < δ)
    (hc : δ ≤ b/3) (hu : 2*δ < 1/2) (ht : b < θ) (ht' : θ ≤ 1)
    (hj : b ≤ (θ-b)*J) (hD : D*δ ≤ 1) (ha : 2*δ ≤ 2/D) (ha' : 2/D ≤ 1)
    (hm : 0 < μ) (hβ : 0 < β) (gap : (d:ℝ)*G+d*β*μ < G*μ)
    (hl : 2 ≤ floorLog r) (first : μ < retained 40 * (δ * (floorLog r-11/10)))
    (pair : 2/b < β*(retained 40)^2) : Works (G*2^r) θ D := by
  have hk := Scheme13GroupFiniteness.size (r:=r) rfl (show 5 ≤ G by omega)
  have lo : floorLog r ≤ log (breadth (G*2^r) 40) := log40 hG
  have a : 0 < retained 40 := retained_pos (by decide)
  have step := first.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_right lo _) hδ.le) a.le)
  have pass := product_pass (by decide : 0 < 40) hk (hl.trans lo) hδ hb hm hβ step pair
  have hw : 1 < breadth (G*2^r) 40 :=
    (log_pos_iff (by unfold breadth; positivity)).mp (lt_of_lt_of_le (by norm_num) (hl.trans lo))
  have mp : 0 < (2:ℕ)^r := pow_pos (by decide) _
  refine ⟨exists_continuous hk (by omega) mp hd hg geom hδ (by linarith) ht.le
    (by linarith) hD hm gap hw pass,?_⟩
  intro L le dsp
  exact Scheme13FlexibleGeometry.finite (by omega) geom mp
    (supply hd hg hb hδ hc hu ht ht' hj ha ha' hm hβ.le gap hk hw pass le dsp)

theorem top26 : Works (26*2^11343100) (27/50) 3200 := by
  refine deliver (d:=7) (J:=10000000000) (b:=27/50*10000000000/10000000001)
    (δ:=1/3200) (μ:=2457.001) (β:=3.7037037041) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [floorLog,retained]
  linarith [exp_one_gt_d9]

theorem top145 : Works (145*2^64595665000) (673/1250) 1000000 := by
  refine deliver (d:=39) (J:=10000000000) (b:=673/1250*10000000000/10000000001)
    (δ:=1/1000000) (μ:=44774.3) (β:=3.714710253) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [floorLog,retained]
  linarith [exp_one_gt_d9]

theorem bits {s : ℕ} {U : ℝ} (hp : 0 < K) (h : U < log K+1)
    (e : s*0.6931471808+1 ≤ U) : 2^s < K := by
  by_contra! bad
  have le := log_le_log (show 0 < (K:ℝ) by positivity) (show (K:ℝ) ≤ 2^s by exact_mod_cast bad)
  rw [log_pow] at le
  linarith only [le,h,e,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) s)]

theorem positive (h : Required K θ D) : 0 < K := by
  obtain ⟨_,_,_,_,_,_,_,_,hk,_⟩ := h
  omega

theorem lower26 (h : Required K (27/50) 3200) : 2^11329915 < K :=
  bits (positive h) (minimum26 h) (by norm_num)

theorem lower145 (h : Required K (673/1250) 1000000) : 2^64595412104 < K :=
  bits (positive h) (minimum145 h) (by norm_num)

theorem minimize {t : ℕ} (h : Required t θ D) :
    ∃ K, IsLeast {u : ℕ | Required u θ D} K ∧ K ≤ t := by
  classical
  have ex : ∃ K, Required K θ D := ⟨t,h⟩
  exact ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ hu => Nat.find_min' ex hu⟩,Nat.find_min' ex h⟩

theorem band26 : ∃ K, IsLeast {u : ℕ | Required u (27/50) 3200} K ∧
    2^11329915 < K ∧ K ≤ 26*2^11343100 := by
  obtain ⟨K,h,u⟩ := minimize top26.1
  exact ⟨K,h,lower26 h.1,u⟩

theorem band145 : ∃ K, IsLeast {u : ℕ | Required u (673/1250) 1000000} K ∧
    2^64595412104 < K ∧ K ≤ 145*2^64595665000 := by
  obtain ⟨K,h,u⟩ := minimize top145.1
  exact ⟨K,h,lower145 h.1,u⟩

theorem compare26 : (11343100+5:ℝ)/11329915 < 1.0012 := by norm_num

theorem compare145 : (64595665000+8:ℝ)/64595412104 < 1.000004 := by norm_num


end
end Erdos287.Scheme13DimensionBand
