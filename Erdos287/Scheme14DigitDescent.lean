import Erdos287.Scheme14DigitRow

/-!
During the descent, all sites dividing the current lcm are still present
if they were initially present. This invariant keeps lower rows available
and protects the final smooth pool.
-/
namespace Erdos287.Scheme14Digit
open Finset Scheme14
noncomputable section
set_option maxHeartbeats 1200000

variable {A A₀ : Finset ℕ} {M Y T : ℕ} {U : ℕ → Finset ℕ} {B : ℕ → ℕ}

def Safe (M : ℕ) (A : Finset ℕ) (z : ℕ) : Prop :=
  z ∈ A ∧ z-1 ∈ A ∧ z+1 ∈ A ∧ Even z ∧ M < 2*z ∧ z < M

/-- The list U t consists of cofactor indices j, with site t*j. -/
def Lists (A₀ : Finset ℕ) (M Y T : ℕ) (U : ℕ → Finset ℕ) : Prop :=
  ∀ t : ℕ, Y < t → t ≤ T → ∀ p b : ℕ, p.Prime → t = p^(b+1) →
    Cofactors (t-1) p (U t) ∧ ∀ z ∈ sites t (U t), Safe M A₀ z

def Coverage (Y T : ℕ) (U : ℕ → Finset ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, Y < t → t ≤ T → ∀ p b : ℕ, p.Prime → t = p^(b+1) → Covers p (U t) (B t)

/-- Membership in a prime-power row from the specified range. -/
def Selected (Y T : ℕ) (U : ℕ → Finset ℕ) (z : ℕ) : Prop :=
  ∃ t : ℕ, Y < t ∧ t ≤ T ∧ ∃ p b : ℕ, p.Prime ∧ t = p^(b+1) ∧ z ∈ sites t (U t)

theorem selected_safe (u : Lists A₀ M Y T U) {z : ℕ} (h : Selected Y T U z) :
    Safe M A₀ z ∧ ¬ z ∣ Nat.lcmUpto Y := by
  obtain ⟨t,l,r,p,b,hp,e,hz⟩ := h
  refine ⟨(u t l r p b hp e).2 z hz,?_⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  intro bad
  have d : t ∣ Nat.lcmUpto Y := (dvd_mul_right t j).trans bad
  rw [e] at d
  exact higher_power hp (l.trans_eq e) d

private theorem extend_selected {n z : ℕ} (f : Selected Y n U z) :
    Selected Y (n+1) U z := by
  obtain ⟨t,l,r,d⟩ := f
  exact ⟨t,l,Nat.le_succ_of_le r,d⟩

private theorem next_cost {n : ℕ} (B : ℕ → ℕ) (l : Y < n+1) :
    ∑ t ∈ Ioc Y (n+1), B t = B (n+1) + ∑ t ∈ Ioc Y n, B t := by
  have e : Ioc Y (n+1) = insert (n+1) (Ioc Y n) := by
    ext t
    simp only [mem_Ioc,mem_insert]
    omega
  rw [e,sum_insert (by simp)]

/-- The induction allows any intermediate set containing the protected sites. -/
theorem descent (u : Lists A₀ M Y T U) (cov : Coverage Y T U B)
    (av : ∀ z ∈ A₀, z ∣ Nat.lcmUpto T → z ∈ A)
    (h : (mass A).den ∣ Nat.lcmUpto T) :
    ∃ R ⊆ A, (∀ z ∈ R, Selected Y T U z) ∧ R.card ≤ ∑ t ∈ Ioc Y T, B t ∧
      (mass (A \ R)).den ∣ Nat.lcmUpto Y := by
  induction T generalizing A with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,by simp,by simpa using h.trans (mono_lcm (Nat.zero_le Y))⟩
  | succ n ih =>
    by_cases stop : n+1 ≤ Y
    · exact ⟨∅,empty_subset _,by simp,by simp,by simpa using h.trans (mono_lcm stop)⟩
    have l := Nat.lt_of_not_ge stop
    have u' : Lists A₀ M Y n U :=
      fun t a d => u t a (Nat.le_succ_of_le d)
    have c' : Coverage Y n U B :=
      fun t a d => cov t a (Nat.le_succ_of_le d)
    have keep (z : ℕ) (hz : z ∈ A₀) (dv : z ∣ Nat.lcmUpto n) : z ∈ A :=
      av z hz (dv.trans (mono_lcm (Nat.le_succ n)))
    by_cases row : ∃ p b : ℕ, p.Prime ∧ n+1 = p^(b+1)
    · obtain ⟨p,b,hp,e⟩ := row
      obtain ⟨co,safe⟩ := u (n+1) l le_rfl p b hp e
      have avail : sites (n+1) (U (n+1)) ⊆ A :=
        fun z hz => av z (safe z hz).1 (site_bound hp e co hz).1
      obtain ⟨V,v,cost,low⟩ := digit_step hp e co avail (cov (n+1) l le_rfl p b hp e) h
      let D := sites (n+1) V
      have sub : D ⊆ sites (n+1) (U (n+1)) := sites_mono _ v
      have free : ∀ z ∈ A₀, z ∣ Nat.lcmUpto n → z ∈ A \ D :=
        fun z hz dv => mem_sdiff.mpr ⟨keep z hz dv,fun hit => (site_bound hp e co (sub hit)).2 dv⟩
      obtain ⟨R,rs,rsel,rcost,out⟩ := ih u' c' free low
      refine ⟨D ∪ R,union_subset (sub.trans avail) (rs.trans sdiff_subset),?_,?_,?_⟩
      · intro z hz
        rcases mem_union.mp hz with inside | later
        · exact ⟨n+1,l,le_rfl,p,b,hp,e,sub inside⟩
        · exact extend_selected (rsel z later)
      · rw [next_cost B l]
        have d : D.card ≤ V.card := card_image_le
        exact (card_union_le _ _).trans (Nat.add_le_add (d.trans cost) rcost)
      · have eq : A \ (D ∪ R) = (A \ D) \ R := by ext z; simp [and_assoc]
        rw [eq]
        exact out
    · obtain ⟨R,rs,rsel,rcost,out⟩ := ih u' c' keep (h.trans (unchanged row))
      refine ⟨R,rs,fun z hz => extend_selected (rsel z hz),?_,out⟩
      rw [next_cost B l]
      exact rcost.trans (Nat.le_add_left _ _)

end
end Erdos287.Scheme14Digit
