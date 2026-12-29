import Erdos287.Scheme14Frequent
import Erdos287.Scheme14SignedGeometry

/-!
# A quantitative consequence of the signed upper strip

The analytic premise is exactly the one used for the Scheme 13 finiteness
criterion. The decimal tests and exact rational midpoint tests are
kept separate. After fixing an admissible smoothing, both the first
moment and the fourth-moment estimate refer to its actual coefficients.
-/
namespace Erdos287.Scheme14
open Finset Filter Real Scheme11Midpoint Scheme11Product Scheme11Applications
open Scheme13ScaledTest Scheme13ContractedBridge Scheme13Models Scheme13Window
open Scheme13RationalTests Scheme13GroupFiniteness
noncomputable section

variable {G m d r : ℕ} {μ β b δ : ℝ} {s : Span} {A : Fin G × Fin m → ℕ}

set_option maxHeartbeats 2200000

theorem frequent_of_contracted
    (hp : 0 < d) (hg : 2*d ≤ G) (hmp : 0 < m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hμ : 0 < μ) (hβ : 0 ≤ β) (margin : (d:ℝ)*G+d*β*μ < G*μ)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) (p : Pass (G*m) b δ μ β)
    (dsp : onArray A s b δ) : Frequent d A s := by
  have le : δ ≤ 1 := by linarith
  have size := (show 2 ≤ G by omega).trans (Nat.le_mul_of_pos_right _ hmp)
  obtain ⟨k,hk⟩ : ∃ k, G*m = k+2 := ⟨G*m-2,by omega⟩
  obtain ⟨n,hn,hs⟩ := ((smooth_pass hcap p).and (dsp k hk)).exists
  have strict := hn.2.2.2.2.2
  rw [hk] at hcap
  have t : Test (scaledTest (k+2) δ n) δ :=
    ⟨scaled_c1 _ _ _, fun _ => scaled_bounds _, fun x e => scaled_symm x e, scaled_vanish hd hcap⟩
  have eq : smoothValue (G*m) δ = smoothValue (k+2) δ := by rw [hk]
  rw [eq] at strict
  refine frequent_of_upper hp hg hmp hμ hβ margin strict (indexing hk) hpos hinj t hd hv
    (scaled_I hd le hcap) (scaled_J hd le hcap) (scaled_C hd le hcap) ?_
  intro g i j ne
  exact required_pair (indexing hk) hpos hinj t hd hb hc hu hs g ne

private theorem eleven_frequent
    (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (p : ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 3*11+3*β*μ < 11*μ ∧ Pass (11*2^r) b δ μ β)
    (dsp : ContractedUpperStripDispersion 11 m b δ) :
    Frequent 3 (elevenSlopes m) elevenSpan := by
  obtain ⟨μ,β,hμ,hβ,margin,pass⟩ := p
  have hm' : 0 < m := by rw [hm]; exact pow_pos (by decide) _
  rw [ContractedUpperStripDispersion,if_pos rfl] at dsp
  refine frequent_of_contracted (by decide) (by decide) hm'
    (fun z => (eleven m).slope_pos z.1 z.2) (eleven m).slope_injective hμ hβ
    (by push_cast; exact margin) hb hd hc hu hv (cap hm (by decide) hr) ?_ dsp
  rw [hm]; exact pass

private theorem twenty_six_frequent
    (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (p : ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 7*26+7*β*μ < 26*μ ∧ Pass (26*2^r) b δ μ β)
    (dsp : ContractedUpperStripDispersion 26 m b δ) :
    Frequent 7 (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample := by
  obtain ⟨μ,β,hμ,hβ,margin,pass⟩ := p
  have hm' : 0 < m := by rw [hm]; exact pow_pos (by decide) _
  rw [ContractedUpperStripDispersion,if_neg (by decide : 26 ≠ (11:ℕ)),if_pos rfl] at dsp
  refine frequent_of_contracted (by decide) (by decide) hm'
    (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _) hμ hβ
    (by push_cast; exact margin) hb hd hc hu hv (cap hm (by decide) hr) ?_ dsp
  rw [hm]; exact pass


theorem eleven_quantity_of_contracted_upper_strip
    (dsp : ContractedUpperStripDispersion 11 (2^100388495)
      (5457899014/10000000000) (70167224/1000000000000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (11*2^100388495) c M :=
  signed11 (pow_pos (by decide) _) <|
    eleven_frequent (r:=100388495) rfl (by norm_num [dyadicFloor]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) eleven_test dsp

theorem twenty_six_quantity_of_contracted_upper_strip
    (dsp : ContractedUpperStripDispersion 26 (2^1783596)
      (5422799621/10000000000) (804112866/1000000000000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (26*2^1783596) c M :=
  signed26 (pow_pos (by decide) _) <|
    twenty_six_frequent (r:=1783596) rfl (by norm_num [dyadicFloor]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) twenty_six_test dsp

theorem eleven_midpoint_quantity_of_contracted_upper_strip
    (dsp : ContractedUpperStripDispersion 11 (2^100388495)
      (109157980279197/200000000000000) (15156120281083/216000000000000000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (11*2^100388495) c M :=
  signed11 (pow_pos (by decide) _) <|
    eleven_frequent (r:=100388495) rfl (by norm_num [dyadicFloor]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨_,_,by norm_num,by norm_num,by simpa using eleven_group_midpoint_certificate.margin,
        eleven_group_midpoint_certificate.kernel⟩ dsp

theorem twenty_six_midpoint_quantity_of_contracted_upper_strip
    (dsp : ContractedUpperStripDispersion 26 (2^1783596)
      (135569990521589/250000000000000) (1042130274595957/1296000000000000000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M in atTop, Pack (26*2^1783596) c M :=
  signed26 (pow_pos (by decide) _) <|
    twenty_six_frequent (r:=1783596) rfl (by norm_num [dyadicFloor]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨_,_,by norm_num,by norm_num,by simpa using twenty_six_group_midpoint_certificate.margin,
        twenty_six_group_midpoint_certificate.kernel⟩ dsp

end
end Erdos287.Scheme14
