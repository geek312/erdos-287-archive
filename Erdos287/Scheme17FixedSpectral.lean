import Erdos287.Scheme17OuterCauchyMajorant

/- The algebraic estimates use the C,D,U,V,W and coefficient fields only.
The actual spectral estimate uses two fixed smooth test functions. -/
namespace Erdos287.Scheme17Fixed
open Finset Real Filter Scheme15Spectral Scheme15Poly Scheme15Rough
open Scheme16Dispersion Scheme17Outer
noncomputable section
set_option maxHeartbeats 900000

def bare (p : Packet) : Packet := {p with g := 0, f := 0}

def Sized (t : Packet) : Prop :=
  1 ≤ t.C ∧ 1 ≤ t.D ∧ 1 ≤ t.U ∧ 1 ≤ t.V ∧ 1 ≤ t.W ∧
  t.g = test ∧ t.f = test

theorem profile_smooth : ∃ A : ℕ → ℝ, ∀ t : Packet, Sized t →
    SmoothCut A t.g ∧ SmoothCut A t.f := by
  obtain ⟨A,a⟩ := fixed_smooth
  refine ⟨A,?_⟩
  rintro t ⟨_,_,_,_,_,h,g⟩
  rw [h,g];exact ⟨a,a⟩

theorem bare_valid {P : Packet} (h : Sized P) : Valid 0 (bare P) := by
  have z : Smooth 0 0 := by
    refine ⟨contDiff_const, by simp,?_⟩
    intro n x
    simp
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,z,z⟩

def FixedLichtman : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ B : ℝ, 0<B ∧
  ∀ t : Packet, Sized t → ‖form t‖^2 ≤ B * scale t ^ ε * (kernel t * normSq t)

def FixedCharge (δ : ℝ) (X : ℕ) (H : ℝ) : Prop :=
  ∃ (k : ℕ) (t : Fin k → Packet) (w : Fin k → ℝ),
    (∀ j, 0 ≤ w j ∧ Sized (t j) ∧ scale (t j) ≤ (X:ℝ)^100) ∧
    (∑ j, w j * (kernel (t j) * normSq (t j))) ≤ (X:ℝ)^(-δ) ∧
    H = ∑ j, w j * ‖form (t j)‖^2

theorem fixed_savings (li : FixedLichtman)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, 0<B ∧ ∀ X : ℕ, 0<X → ∀ H, FixedCharge δ X H →
      H ≤ B * (X:ℝ)^(-δ/2) := by
  obtain ⟨B,p,est⟩ := li (δ/200) (by positivity)
  refine ⟨B,p,?_⟩
  rintro X xp H ⟨n,t,w,g,d,rfl⟩
  have xx : 0 < (X:ℝ) := by positivity
  calc
    _ ≤ ∑ j, (B*(X:ℝ)^(δ/2)) * (w j * (kernel (t j) * normSq (t j))) := by
      apply sum_le_sum
      intro j _
      obtain ⟨v,b,h⟩ := g j
      have big : scale (t j)^(δ/200) ≤ (X:ℝ)^(δ/2) := by
        have a : 0 < scale (t j) := by
          obtain ⟨c,d,u,v,z,_⟩ := b
          unfold scale;positivity
        refine (Real.rpow_le_rpow a.le h (by positivity : (0:ℝ) ≤ δ/200)).trans_eq ?_
        rw [←rpow_natCast_mul xx.le]
        norm_num;ring_nf
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((est _ b).trans ?_) v
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big p.le)
      obtain ⟨c,d,u,v,z,_⟩ := b
      unfold kernel normSq
      positivity
    _ ≤ B*(X:ℝ)^(δ/2)*(X:ℝ)^(-δ) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left d (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add xx];congr 2;ring


variable {β α t e δ : ℝ} {F : ℕ} [NeZero F]

def FixedLarge (F : ℕ) [NeZero F] (β α t δ : ℝ) (a d X : ℕ) (z : ℝ) : Prop :=
  ∃ e R S : ℝ, Envelope β α t e ∧ Residual F δ d X R ∧ FixedCharge (-e-t/2) X S ∧
    (|z| * (log X)^a / X)^8 ≤ 1 + (log X)^(8*a+d) * (R + S + (X:ℝ)^(e+t/2))

theorem fixed_large_estimate (li : FixedLichtman) (rv : RoughShortTwistVariance)
    (p : Strip β α t) (F : ℕ) [NeZero F] (h : 0 < δ) (u : δ < 1)
    (a d : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ X : ℕ in atTop, ∀ z, FixedLarge F β α t δ a d X z →
      |z| ≤ B*X/(log X)^a := by
  let j := 8*a+d
  have tp := p.tp
  obtain ⟨B,b,r⟩ := residual_le rv F h u j d
  obtain ⟨C,c,s⟩ := fixed_savings li (show 0<t/2 by positivity)
  let K := 1+B+C+1
  have kp : 1 ≤ K := by unfold K;linarith
  refine ⟨K,zero_lt_one.trans_le kp,?_⟩
  filter_upwards [r,paid (show 0<t/2/2 by positivity) j,eventually_ge_atTop 2]
    with X ok pay hx z cert
  have xx : (2:ℝ) ≤ X := by exact_mod_cast hx
  have x : 1 ≤ (X:ℝ) := by linarith
  have xp := zero_lt_one.trans_le x
  have l := log_pos (show (1:ℝ)<X by linarith)
  obtain ⟨e,R,S,eok,re,⟨k,t',w,m,v,eq⟩,out⟩ := cert
  have eg := envelope_le p eok
  have spec := s X (by omega) S ⟨k,t',w,m,
    v.trans (Real.rpow_le_rpow_of_exponent_le x (by linarith)),eq⟩
  have lv : 0 ≤ (log X)^j := by positivity
  have cost : (log X)^j * S ≤ C := by
    refine (mul_le_mul_of_nonneg_left spec lv).trans ?_
    rw [mul_left_comm]
    apply mul_le_of_le_one_right c.le
    rwa [neg_div]
  have rem : (log X)^j * (X:ℝ)^(e+t/2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le x
      (show e+t/2 ≤ -(t/2/2) by linarith)) lv).trans pay
  have u₁ : (|z| * (log X)^a / X)^8 ≤ K := by
    refine out.trans ?_
    change 1+(log X)^j*(R+S+(X:ℝ)^(e+t/2)) ≤ 1+B+C+1
    linarith only [ok R re,cost,rem]
  rw [le_div_iff₀ (by positivity),← div_le_iff₀ xp]
  apply (pow_le_pow_iff_left₀ (by positivity) (zero_le_one.trans kp) (by decide : 8≠0)).mp
  exact u₁.trans (le_self_pow₀ kp (by decide : 8≠0))

end
end Erdos287.Scheme17Fixed
