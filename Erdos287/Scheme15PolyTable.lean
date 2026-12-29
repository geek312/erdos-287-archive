import Erdos287.Scheme15PolySharp
import Erdos287.Scheme15PolyMatrix

/-! Table 1 of the repaired dispersion audit. The bounds are quantified
over the real boxes, with witnesses for the active facets. The estimates
involving primes and Kloosterman sums are separate analytic questions. -/
namespace Erdos287.Scheme15Poly
noncomputable section
set_option maxHeartbeats 1400000

structure Verified (b δ t E : ℝ) (J d : ℕ) : Prop where
  negative : -t<0
  exceptional_loss : exceptional (b+t) (2*δ+t) t = E
  sharper : E < -t
  domain : Strip (b+t) (2*δ+t) t
  initial : Early (b+t) (2*δ+t) t
  first : TypeI (b+t) (2*δ+t) t
  second : TypeII (b+t) (2*δ+t) t
  witnesses : Sharp (b+t) (2*δ+t) t
  split : Matrix b δ t J d

theorem verify {b δ t E : ℝ} {J d : ℕ}
    (hb : 0<b) (hd : 0<δ)
    (p : Strip (b+t) (2*δ+t) t)
    (loss : exceptional (b+t) (2*δ+t) t = E)
    (lo : ((J:ℝ)-1)*t < b) (hi : b ≤ (J:ℝ)*t) (deg : d=3*J+4) :
    Verified b δ t E J d := by
  have init := early p
  have slack := init.2.2.2.2.1
  have tp := p.tp
  exact ⟨neg_lt_zero.mpr tp,loss,by linarith,p,init,long_box p,short_box p,sharp p,
    matrix hb hd tp (by linarith [p.bh]) lo hi deg⟩

def b26 : ℝ := 135569990521589/250000000000000
def δ26 : ℝ := 1042130274595957/1296000000000000000
def b11 : ℝ := 109157980279197/200000000000000
def δ11 : ℝ := 15156120281083/216000000000000000

theorem decimal26 :
    Verified (54228/100000) (804/1000000) (1/10^8)
      (-12379/4800000000) 54228000 162684004 := by
  apply verify
  all_goals try apply Strip.mk
  all_goals norm_num [exceptional]

theorem decimal11 :
    Verified (54579/100000) (70/1000000) (1/10^8)
      (-17779/4800000000) 54579000 163737004 := by
  apply verify
  all_goals try apply Strip.mk
  all_goals norm_num [exceptional]

theorem exact26 :
    Verified b26 δ26 (1/10^15)
      (-173/24000000000000000) 542279962086356 1626839886259072 := by
  apply verify
  all_goals try apply Strip.mk
  all_goals norm_num [b26,δ26,exceptional]

theorem exact11 :
    Verified b11 δ11 (1/10^15)
      (-173/24000000000000000) 545789901395985 1637369704187959 := by
  apply verify
  all_goals try apply Strip.mk
  all_goals norm_num [b11,δ11,exceptional]

/-- The same pairs of rationals used by the two midpoint certificates. -/
theorem midpoint_parameters :
    Scheme11Midpoint.Certificate 26 7 1783596 b26 δ26
      (124264694306301477/125000000000000) (368813186569547/100000000000000) ∧
    Scheme11Midpoint.Certificate 11 3 100388495 b11 δ11
      (2441258007581400187/500000000000000) (3664413729868131/1000000000000000) :=
  ⟨Scheme11Midpoint.twenty_six_group_midpoint_certificate,
   Scheme11Midpoint.eleven_group_midpoint_certificate⟩

def Table1 : Prop :=
  Verified (54228/100000) (804/1000000) (1/10^8)
    (-12379/4800000000) 54228000 162684004 ∧
  Verified (54579/100000) (70/1000000) (1/10^8)
    (-17779/4800000000) 54579000 163737004 ∧
  Verified b26 δ26 (1/10^15)
    (-173/24000000000000000) 542279962086356 1626839886259072 ∧
  Verified b11 δ11 (1/10^15)
    (-173/24000000000000000) 545789901395985 1637369704187959

theorem table1_repaired_polytope_bounds : Table1 :=
  ⟨decimal26,decimal11,exact26,exact11⟩

end
end Erdos287.Scheme15Poly
