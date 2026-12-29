import Erdos287.Scheme13FixedTrials
import Erdos287.Scheme12Density
import Erdos287.Scheme12SharpEntropy
import Erdos287.Scheme6UnconditionalFinitenessReduction

/-! Fixed near, far and initial layouts, with no moment hypotheses. -/
namespace Erdos287.Scheme13UnconditionalClosure
open Filter Real Scheme5 Scheme6 Scheme9Isolation Scheme10Isolation Scheme11Isolation
  Scheme11Applications Scheme11Product Scheme11Truncation Scheme12Density Scheme12Transfer
  Scheme12SharpEntropy Scheme13FixedTrials Scheme12Packing
noncomputable section
variable {G L m r : ℕ} {b δ : ℝ}

theorem slope_identity (F : Grid L m) (g : Fin L) (i : Fin m) :
    F.site g i * F.slope g i = F.U * (1 * F.Δ) :=
  Nat.mul_div_cancel' (F.site_dvd g i)

theorem positive (F : Grid L m) (g : Fin L) (i : Fin m) : 0 < F.slope g i := by
  have h := Nat.mul_pos F.scale_pos (Nat.mul_pos (show 0 < 1 by decide) F.step_pos)
  rw [← slope_identity F g i] at h
  exact Nat.pos_of_mul_pos_left h

theorem grid_injective (F : Grid L m) (o : OrderedSites F)
    {φ : Fin G → Fin L} (e : Function.Injective φ) :
    Function.Injective (fun z : Fin G × Fin m => F.slope (φ z.1) z.2) := by
  rintro ⟨g,i⟩ ⟨h,j⟩ eq
  change F.slope (φ g) i = F.slope (φ h) j at eq
  have same : F.site (φ g) i = F.site (φ h) j := by
    apply Nat.eq_of_mul_eq_mul_right (positive F (φ g) i)
    rw [slope_identity,eq,slope_identity]
  have gh : g = h := e (Fin.ext (le_antisymm
    (le_of_not_gt fun z => (o.2.1 _ _ z j i).ne same.symm)
    (le_of_not_gt fun z => (o.2.1 _ _ z i j).ne same)))
  subst h
  rw [(o.1 _).injective same]

theorem grid_trials (F : Grid L m) (o : OrderedSites F)
    {φ : Fin G → Fin L} (e : Function.Injective φ)
    (hg : 5 ≤ G) (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hb : 0 < b) (hd : 0 < δ) (hu : b+2*δ < 1/2) :
    Trials (fun z : Fin G × Fin m => F.slope (φ z.1) z.2) sampleWindow b δ := by
  have mp : 0 < m := hm.symm ▸ pow_pos (by decide) _
  exact unconditional_trials_below_half
    ((show 2 ≤ G by omega).trans (Nat.le_mul_of_pos_right _ mp))
    (fun _ => positive F _ _) (grid_injective F o e) hb hd hu (by rw [hm]; exact cap_positive hg hr)

theorem near_trials (F : Grid 1032 m) (o : OrderedSites F) (hm : m = 2^800000000) :
    NearTrials F := by
  have e : Function.Injective near := fun _ _ h => Fin.ext (congrArg (Fin.val (n:=1032)) h)
  exact grid_trials F o e (by decide) hm (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num)

theorem initial_trials (F : Grid 1032 m) (o : OrderedSites F) (hm : m = 2^7300000000) :
    InitialTrials F := by
  have e : Function.Injective (initial (G:=701) (L:=1032) (by decide)) :=
    fun _ _ h => Fin.ext (congrArg (Fin.val (n:=1032)) h)
  exact grid_trials F o e (by decide) hm (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num)

theorem far_trials (F : Grid 1032 m) (o : OrderedSites F) (hm : m = 2^870) :
    FarTrials F := by
  intro j hj
  have e : Function.Injective (far j) := by
    intro x y h
    have he := congrArg Fin.val h
    simp only [far] at he
    apply Fin.ext
    split_ifs at he <;> omega
  exact grid_trials F o e (by decide) hm (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num)

theorem two_grids :
    ∃ (m n : ℕ) (F : Grid 1032 m) (H : Grid 1032 n),
      m = 2^800000000 ∧ n = 2^870 ∧ NearTrials F ∧ FarTrials H := by
  obtain ⟨F,_,u⟩ := exists_tight_constellation 1032 1 (2^800000000) (pow_pos (by decide) _)
  obtain ⟨H,_,v⟩ := exists_tight_constellation 1032 1 (2^870) (pow_pos (by decide) _)
  exact ⟨_,_,F,H,rfl,rfl,near_trials F u rfl,far_trials H v rfl⟩

theorem unconditional_two_scale_isolation_111_100 : isolation (111/100) 100 := by
  obtain ⟨_,_,F,H,hm,hn,u,v⟩ := two_grids
  exact isolation_of_trials F H hm hn u v

theorem unconditional_lower_density_899_999 : lowerDensity (899/999) := by
  obtain ⟨_,_,F,H,hm,hn,u,v⟩ := two_grids
  exact density_of_trials F H hm hn u v

theorem unconditional_two_sided_sandwich {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M →
      (10934/32875:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1)/M ∧
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-(1-ε)*v M) ∧
      (57608/100000:ℝ) < (A.card:ℝ)/M ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*(1-ε)*v M := by
  obtain ⟨F,_,u⟩ := exists_tight_constellation 1032 1 (2^7300000000) (pow_pos (by decide) _)
  have h := sandwich_of_trials F rfl (initial_trials F u rfl)
  filter_upwards [h,unconditional_sharp_entropy_envelope he] with M l r A ha hm
  obtain ⟨a,_,k,_⟩ := l A ha hm
  exact ⟨a,(r A ha hm).1,k,(r A ha hm).2⟩

end
end Erdos287.Scheme13UnconditionalClosure
