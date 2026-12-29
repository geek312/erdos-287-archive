import verification.Scheme13AnyPair
import verification.Scheme13Conditional145

/-! A continuous witness for the very same moment inequality whose
necessary dimension was computed in Scheme13DimensionFloor. -/
namespace Erdos287.Scheme13TestWitness
open Finset Real Erdos287GapTheory.Maynard.Cube Erdos287GapTheory.AffineSieve.Transfer
open Scheme13Models Scheme13BoxInner Scheme12DoubleBox Scheme13CubeBridge
open Scheme13GroupGram Scheme13DimensionFloor Scheme13Product Scheme13VariableTest
open Scheme13CriticalDual Scheme13ContractedBridge Scheme13Conditional145
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {k G d m a K r : ℕ} {I J C δ b θ μ β D : ℝ}

theorem strict {g s t y : ℝ} (gp : 0 < g) (sp : 0 < s) (dp : 0 < t)
    (bp : 0 < b) (ip : 0 < I) (jp : 0 < J) (m0 : 0 < μ)
    (first : μ*I < g*s*J) (pair : 2/b*(I*C) < β*J^2)
    (gap : t*g+t*β*μ < g*μ) (cap : y ≤ g*s^2*C) :
    t*I*(g*s*J+2/b*y) < (g*s*J)^2 := by
  have p : 0 < g-t*β := by
    apply pos_of_mul_pos_left _ m0.le
    linarith only [gap,mul_pos dp gp]
  have i₁ : t*g*I < (g-t*β)*(g*s*J) := by
    linarith only [mul_lt_mul_of_pos_right gap ip,mul_lt_mul_of_pos_left first p]
  have i₂ := mul_lt_mul_of_pos_right i₁ (mul_pos (mul_pos gp sp) jp)
  have i₃ := mul_lt_mul_of_pos_right pair (show 0 < t*g^2*s^2 by positivity)
  have i₄ := mul_le_mul_of_nonneg_left cap (show 0 ≤ g*t*I*(2/b) by positivity)
  apply lt_of_mul_lt_mul_left _ gp.le
  linarith only [i₂,i₃,i₄]

theorem witness {f : V (k+2) → ℝ} (hk : G*m=k+2)
    (hg : 0 < G) (hm : 0 < m) (hd : 0 < d) (d₂ : 2*d ≤ G) (geom : (G:ℝ) < (1+exp 1)*d)
    (hδ : 0 < δ) (hb : 2*δ ≤ b) (bt : b ≤ θ) (hu : δ ≤ 1) (hD : D*δ ≤ 1)
    (p : 0 < μ) (gap : (d:ℝ)*G+d*β*μ < G*μ) (test : Test f δ)
    (massEq : mean (Scheme11Box.squareTest f) = I)
    (singleEq : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (pairedEq : mean (paired f) = C) (hp : Scheme11Product.Strict (k+2) b μ β I J C) :
    Required (k+2) θ D := by
  obtain ⟨x,_,limit⟩ := equally_spaced (exp_pos 1) d₂ geom
  let z := (indexing hk).symm
  have thin := test_thin test
  have m₀ := (mass hu thin).symm.trans massEq
  obtain ⟨ip,jp,first,pair⟩ := hp
  have u : hits δ f = G*(m:ℝ)*J := by
    have eq (i : Fin (k+2)) := (Scheme13CubeBridge.single hu thin i).symm.trans (singleEq i)
    unfold hits
    simp_rw [eq]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← hk,Nat.cast_mul]
  refine ⟨G,d,m,z,x,b,δ,f,by omega,hg,hd,limit,hδ,hb,bt,hD,test.smooth.continuous,
    test.vanishes,by rwa [m₀],?_⟩
  unfold Scheme13GroupGram.Pass
  rw [m₀,u]
  rw [← hk,Nat.cast_mul] at first
  have q := Scheme13AnyPair.joint hu test z
  rw [pairedEq] at q
  exact strict (by positivity) (by positivity) (by positivity) (by linarith)
    ip jp p first pair gap q

theorem exists_continuous (hk : 2 ≤ G*m) (hg : 0 < G) (hm : 0 < m) (hd : 0 < d)
    (d₂ : 2*d ≤ G) (geom : (G:ℝ) < (1+exp 1)*d)
    (hδ : 0 < δ) (hb : 2*δ ≤ b) (bt : b ≤ θ) (hu : δ ≤ 1) (hD : D*δ ≤ 1)
    (p : 0 < μ) (gap : (d:ℝ)*G+d*β*μ < G*μ) (hw : 1 < breadth (G*m) a)
    (pass : Scheme13Product.Pass (G*m) a b δ μ β) : Required (G*m) θ D := by
  have hs := (zero_lt_one.trans hw).trans_le (ceiling_bound hw)
  obtain ⟨n,s⟩ := smooth_strict hs pass
  have hh : breadth (G*m) a-1 ≤ 1/(δ/ceiling (G*m) a) := by
    rw [one_div,inv_div]
    exact (sub_le_self _ zero_le_one).trans ((ceiling_bound hw).trans (le_div_self hs.le hδ hu))
  obtain ⟨k,hk'⟩ : ∃ k, G*m=k+2 := ⟨G*m-2,by omega⟩
  rw [hk'] at hs hh s ⊢
  exact witness hk' hg hm hd d₂ geom hδ hb bt hu hD p gap
    (test_mapped (K:=k+2) (W:=breadth (k+2) a) (n:=n) hδ hs)
    (mapped_I hδ hs hh) (mapped_J hδ hs hh) (mapped_C hδ hs hh) s

theorem log40 (hg : 11 ≤ G) : floorLog r ≤ log (breadth (G*2^r) 40) := by
  have g : 11 ≤ (G:ℝ) := by exact_mod_cast hg
  have gp : (0:ℝ) < G := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<41/G)
  rw [show (41:ℝ)/G=((G:ℝ)/41)⁻¹ by field_simp,log_inv] at h
  have he : (41:ℝ)/G ≤ 41/11 := by gcongr
  unfold floorLog breadth
  push_cast
  rw [show (40:ℝ)+1=41 by norm_num,show (G:ℝ)*2^r/41=G/41*2^r by ring,
    log_mul (by positivity) (by positivity),log_pow]
  rw [inv_div] at h
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) r)]


end
end Erdos287.Scheme13TestWitness
