import Erdos287.Scheme13ContractedBridge
import Erdos287.Scheme13RationalTests

/-! The displayed decimal rationals and the exact midpoint LP data are
different. The two pairs of statements have independent strictly feasible
integral tests. -/
namespace Erdos287.Scheme13GroupFiniteness
open Filter Scheme11Product Scheme11Applications Scheme11Midpoint Scheme11MidpointApplication
open Scheme11GroupLimits Scheme13ContractedBridge Scheme13RationalTests
noncomputable section

variable {G r m : ℕ} {b δ : ℝ}

theorem size (hm : m = 2^r) (h : 5 ≤ G) : 2 ≤ G*m :=
  (show 2 ≤ G by omega).trans (Nat.le_mul_of_pos_right _ (hm.symm ▸ pow_pos (by decide) _))

theorem cap (hm : m = 2^r) (h : 5 ≤ G) (hr : 2 ≤ dyadicFloor r) :
    0 < Scheme10Kernel.cap (G*m) := by
  rw [hm]
  exact cap_positive h hr

private theorem finite11 (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (p : ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 3*11+3*β*μ < 11*μ ∧ Pass (11*2^r) b δ μ β)
    (dsp : ContractedUpperStripDispersion 11 m b δ) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have h := cap (G:=11) hm (by decide) hr
  obtain ⟨μ,β,hμ,hβ,margin,pass⟩ := p
  have t := smooth_pass h (b:=b) (δ:=δ) (μ:=μ) (β:=β) (by rw [hm]; exact pass)
  have s := eleven_limits (size hm (by decide)) hb hd hc hu hv h dsp
  obtain ⟨n,hn,hl⟩ := (t.and s).exists
  have strict := hn.2.2.2.2.2
  obtain ⟨w,H,v⟩ := hl strict.1
  exact finite_eleven (eleven m) hμ hβ margin strict v

private theorem finite26 (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (p : ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 7*26+7*β*μ < 26*μ ∧ Pass (26*2^r) b δ μ β)
    (dsp : ContractedUpperStripDispersion 26 m b δ) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have h := cap (G:=26) hm (by decide) hr
  obtain ⟨μ,β,hμ,hβ,margin,pass⟩ := p
  have t := smooth_pass h (b:=b) (δ:=δ) (μ:=μ) (β:=β) (by rw [hm]; exact pass)
  have s := twenty_six_limits (size hm (by decide)) hb hd hc hu hv h dsp
  obtain ⟨n,hn,hl⟩ := (t.and s).exists
  have strict := hn.2.2.2.2.2
  obtain ⟨w,H,v⟩ := hl strict.1
  exact finite_26 hμ hβ margin strict v

theorem finite_eleven_of_contracted_upper_strip
    (dsp : ContractedUpperStripDispersion 11 (2^100388495)
      (5457899014/10000000000) (70167224/1000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite11 (r:=100388495) rfl (by norm_num [dyadicFloor]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) eleven_test dsp

theorem finite_twenty_six_of_contracted_upper_strip
    (dsp : ContractedUpperStripDispersion 26 (2^1783596)
      (5422799621/10000000000) (804112866/1000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite26 (r:=1783596) rfl (by norm_num [dyadicFloor]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) twenty_six_test dsp


private theorem midpoint11 (hm : m = 2^100388495)
    (dsp : ContractedUpperStripDispersion 11 m (109157980279197/200000000000000)
      (15156120281083/216000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have h := cap (G:=11) hm (by decide) (by norm_num [dyadicFloor])
  have p := eleven_group_midpoint_certificate.smooth
  rw [← hm] at p
  have d := eleven_limits (size hm (by decide)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h dsp
  obtain ⟨n,hn,hs,ht⟩ := (p.and (d.and (eleven_midpoint_finiteness hm))).exists
  exact ht (eleven m) (hs hn.2.2.2.2.2.1)

private theorem midpoint26 (hm : m = 2^1783596)
    (dsp : ContractedUpperStripDispersion 26 m (135569990521589/250000000000000)
      (1042130274595957/1296000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have h := cap (G:=26) hm (by decide) (by norm_num [dyadicFloor])
  have p := twenty_six_group_midpoint_certificate.smooth
  rw [← hm] at p
  have d := twenty_six_limits (size hm (by decide)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h dsp
  obtain ⟨n,hn,hs,ht⟩ := (p.and (d.and (twenty_six_midpoint_finiteness hm))).exists
  exact ht (hs hn.2.2.2.2.2.1)

theorem finite_eleven_midpoint_of_contracted_upper_strip
    (dsp : ContractedUpperStripDispersion 11 (2^100388495) (109157980279197/200000000000000)
      (15156120281083/216000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  midpoint11 rfl dsp

theorem finite_twenty_six_midpoint_of_contracted_upper_strip
    (dsp : ContractedUpperStripDispersion 26 (2^1783596) (135569990521589/250000000000000)
      (1042130274595957/1296000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  midpoint26 rfl dsp


end
end Erdos287.Scheme13GroupFiniteness
