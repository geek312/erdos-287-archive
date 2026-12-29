import Erdos287.Scheme15PolyDomain

/-! The corners furnishing the exact margins. In particular the first
exceptional bound is attained at a point of the gamma-three branch. -/
namespace Erdos287.Scheme15Poly
noncomputable section
set_option maxHeartbeats 1200000

def Sharp (B A t : ℝ) : Prop :=
  Domain B A t A B ∧
  (∃ ρ s m : ℝ, Cut B B ρ s (σ B A t B-i A t) ∧ m=σ B A t B ∧ m≤B ∧
     2*A+s-m = -t ∧
     3*A+4*ρ+s-1-m+(7/32)*(2*s-2*ρ) = exceptional B A t) ∧
  (∃ ρ s ν h : ℝ, Cut B B ρ s (ν-j A t) ∧ ν=1-3*σ B A t B ∧
     ν≤29/100 ∧ h=max 0 (A+2*ρ+s-1+ν) ∧ 0<h ∧
     2*A+2*(ν-s)+h-ν = -t)

theorem sharp {B A t : ℝ} (p : Strip B A t) : Sharp B A t := by
  obtain ⟨tp,ts,ap,aq,bl,bh,room,thin,edge⟩ := p
  have dom : Domain B A t A B := ⟨ap.le,le_rfl,by unfold i;linarith,le_rfl⟩
  refine ⟨dom,?_,?_⟩
  · let m := σ B A t B
    let s := m-i A t
    refine ⟨B-s,s,m,⟨le_rfl,le_rfl,by ring⟩,rfl,?_,?_,?_⟩
    · unfold m σ
      linarith
    · unfold s i
      ring
    · unfold s m σ i exceptional
      ring
  · let ν := 1-3*σ B A t B
    let s := ν-j A t
    let h := A+2*(B-s)+s-1+ν
    have hpos : 0<h := by unfold h s j; linarith
    refine ⟨B-s,s,ν,h,⟨le_rfl,le_rfl,by ring⟩,rfl,?_,(max_eq_right hpos.le).symm,hpos,?_⟩
    · unfold ν σ
      linarith
    · unfold h s ν σ j
      ring

/-- A smooth factor or a balanced short product, using the same sigma
as both spectral estimates. -/
theorem partition {B A t θ ξ : ℝ} (p : Strip B A t) (dom : Domain B A t θ ξ)
    {ι : Type*} {S : Finset ι} {w : ι → ℝ} {smooth : ι → Prop}
    (nn : ∀ u ∈ S, 0 ≤ w u) (total : ∑ u ∈ S, w u = 1)
    (mu : ∀ u ∈ S, ¬smooth u → w u ≤ 26/100) :
    Scheme7.BoxI S w smooth (σ B A t ξ) ∨ Scheme7.BoxII S w (1-3*σ B A t ξ) (29/100) := by
  obtain ⟨lower,upper,cut,_⟩ := (early p).2.2.2.2.2 θ ξ dom
  exact Scheme8.hb4_partition_strictMu (by linarith) upper (by norm_num) cut.le
    nn total (fun u h v => (mu u h v).trans_lt lower)

end
end Erdos287.Scheme15Poly
