import Erdos287.Scheme11MidpointLP

/-! Uniform exponent bounds on a region containing all four rational
parameter choices. Here B is the enlarged modulus exponent, A is the
auxiliary exponent and t is the reserve used in the two splits. -/
namespace Erdos287.Scheme15Poly
noncomputable section
set_option maxHeartbeats 1800000

def i (A t : ℝ) := 2*A+t
def j (A t : ℝ) := A+t
def σ (B A t ξ : ℝ) := (2-2*B-6*A-4*t+ξ-B)/3
def exceptional (B A t : ℝ) := (271*B+648*A+302*t-148)/48

structure Strip (B A t : ℝ) : Prop where
  tp : 0<t
  ts : t≤1/10^8
  ap : 0<A
  aq : A≤2/1000
  bl : 54/100≤B
  bh : B≤546/1000
  room : 109/100<2*B+5*A
  thin : 3*B+8*A+5*t<1645/1000
  edge : 271*B+648*(A+t)≤148

def Domain (B A t θ ξ : ℝ) :=
  0≤θ ∧ θ≤A ∧ 1/2-i A t≤ξ ∧ ξ≤B

def Cut (B ξ ρ s v : ℝ) :=
  ξ-v ≤ ρ ∧ ρ ≤ B-v ∧ s=ξ-ρ

def Early (B A t : ℝ) : Prop :=
  2*A < i A t ∧ A < j A t ∧ A-i A t ≤ -t ∧ A+B<1 ∧
  exceptional B A t ≤ -(173/24)*t ∧
  ∀ θ ξ, Domain B A t θ ξ →
    26/100 < σ B A t ξ ∧ σ B A t ξ < 1/3 ∧
    2*(1-3*σ B A t ξ)<29/100 ∧
    1/128-(1-3*σ B A t ξ)/8 ≤ -t ∧
    σ B A t ξ+A ≤ ξ

def TypeI (B A t : ℝ) : Prop :=
  ∀ θ ξ ρ s m γ : ℝ, Domain B A t θ ξ →
    Cut B ξ ρ s (σ B A t ξ-i A t) →
    σ B A t ξ ≤ m → (γ=3 ∨ γ=4 ∧ ξ≤ m) →
    1/5<ρ ∧ 1/5<s ∧ s-σ B A t ξ≤ -t ∧ s+θ+ξ-1≤ -t ∧
    θ+s-m≤ -t ∧ 2*θ+s-m≤ -t ∧
    (m≤θ+ξ → s+m-1≤ -t) ∧
    γ*θ+4*ρ+2*s-2 ≤ -t ∧
    γ*θ+4*ρ+s-1-m ≤ -t ∧
    γ*θ+4*ρ+s-1-m+(7/32)*(2*s-2*ρ) ≤ exceptional B A t ∧
    γ*θ+2*ρ+s-3*m ≤ -t

def TypeII (B A t : ℝ) : Prop :=
  ∀ θ ξ ρ s ν h : ℝ, Domain B A t θ ξ →
    1-3*σ B A t ξ ≤ ν → ν≤29/100 →
    Cut B ξ ρ s (ν-j A t) → h≤ max 0 (θ+2*ρ+s-1+ν) →
    1/5<ρ ∧ 9/100<s ∧ θ+s-ν≤ -t ∧ θ+ξ+ν-1≤ -t ∧
    θ+2*s+ν-1≤ -t ∧ 2*(θ+ξ)+ν-2≤ -t ∧ 1/128-ν/8≤ -t ∧
    h-s≤ -t ∧ 2*θ+2*(ν-s)+h-ν≤ -t ∧
    5*θ+(ν-s)+ν/2+h-ρ≤ -t ∧ 9*θ/2+(ν-s)+h-ρ/2≤ -t

variable {B A t : ℝ}

theorem early (p : Strip B A t) : Early B A t := by
  obtain ⟨tp,ts,ap,aq,bl,bh,room,thin,edge⟩ := p
  unfold Early exceptional i j
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try linarith
  intro θ ξ dom
  obtain ⟨qt,qu,lo,hi⟩ := dom
  unfold i at lo
  unfold σ
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem long_box (p : Strip B A t) : TypeI B A t := by
  obtain ⟨tp,ts,ap,aq,bl,bh,room,thin,edge⟩ := p
  intro θ ξ ρ s m γ dom cut len branch
  obtain ⟨qt,qu,lo,hi⟩ := dom
  obtain ⟨rl,ru,rs⟩ := cut
  unfold i at lo rl ru
  unfold σ at rl ru len ⊢
  unfold exceptional
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try linarith
  · intro bound
    linarith
  rcases branch with rfl|⟨rfl,hm⟩ <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem short_box (p : Strip B A t) : TypeII B A t := by
  obtain ⟨tp,ts,ap,aq,bl,bh,room,thin,edge⟩ := p
  intro θ ξ ρ s ν h dom low top cut bound
  obtain ⟨qt,qu,lo,hi⟩ := dom
  obtain ⟨rl,ru,rs⟩ := cut
  unfold i at lo
  unfold j at rl ru
  unfold σ at low
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try linarith
  rcases le_max_iff.mp bound with bh|bh <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

end
end Erdos287.Scheme15Poly
