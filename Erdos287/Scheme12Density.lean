import Erdos287.Scheme12Transfer

/-!
# Isolation and denominator bounds from the three layouts

The dyadic block sizes remain symbolic during elaboration. For the five-group
layout the onset is taken simultaneously over the finite set of spacings.
The upper bounds in the last theorem use only the unconditional omission law.
-/
namespace Erdos287.Scheme12Density

open Filter Real Scheme5 Scheme9Isolation Scheme10Isolation Scheme11Isolation
  Scheme11Applications Scheme11EntropyLock Scheme11Truncation Scheme12Transfer
noncomputable section

variable {m n : ℕ}

def NearTrials (F : Grid 1032 m) : Prop :=
  Trials (fun z : Fin 401 × Fin m => F.slope (near z.1) z.2)
    sampleWindow (999/2000) (1/5000)

def FarTrials (H : Grid 1032 n) : Prop :=
  ∀ j : Fin 1001, 20 ≤ j.val →
    Trials (fun z : Fin 5 × Fin n => H.slope (far j z.1) z.2)
      sampleWindow (9/20) (1/50)

def InitialTrials (F : Grid 1032 m) : Prop :=
  Trials (fun z : Fin 701 × Fin m => F.slope (initial (G:=701) (by decide) z.1) z.2)
    sampleWindow (999/2000) (1/5000)

theorem near_supply_of_trials (F : Grid 1032 m) (hm : m = 2^800000000)
    (s : NearTrials F) : ∃ N, NearSupply F N := by
  have p : SmoothPass (401*m) (999/2000) (1/5000) 100000 (4005/1000) := by
    rw [hm]
    exact near401_smooth
  exact grid_of_trials F near (by norm_num) (by norm_num) p s

theorem far_supply_of_trials (H : Grid 1032 n) (hn : n = 2^870)
    (s : FarTrials H) : ∃ N, FarSupply H N := by
  have p : SmoothPass (5*n) (9/20) (1/50) 12 (9/2) := by
    rw [hn]
    exact far_smooth
  suffices h : ∀ᶠ N in atTop, FarSupply H N from h.exists
  unfold FarSupply
  apply eventually_all.mpr
  intro j
  by_cases hj : 20 ≤ j.val
  · obtain ⟨N,hN⟩ := grid_of_trials H (far j) (by norm_num) (by norm_num) p (s j hj)
    filter_upwards [eventually_ge_atTop N] with M hM _ t ht
    exact hN t (hM.trans ht)
  · exact Eventually.of_forall fun _ h => (hj h).elim

theorem isolation_of_trials (F : Grid 1032 m) (H : Grid 1032 n)
    (hm : m = 2^800000000) (hn : n = 2^870)
    (a : NearTrials F) (b : FarTrials H) : isolation (111/100) 100 := by
  obtain ⟨_,u⟩ := near_supply_of_trials F hm a
  obtain ⟨_,v⟩ := far_supply_of_trials H hn b
  obtain ⟨Z,sep⟩ := two_scale_of_supplies F H u v
  refine ⟨Z,?_⟩
  intro X hx Y lo hi
  have nxy : 111*X ≤ 100*Y := by
    exact_mod_cast (show 111*(X:ℝ) ≤ 100*Y by linarith)
  exact sep X hx Y nxy (by exact_mod_cast hi)

theorem density_of_trials (F : Grid 1032 m) (H : Grid 1032 n)
    (hm : m = 2^800000000) (hn : n = 2^870)
    (a : NearTrials F) (b : FarTrials H) : lowerDensity (899/999) := by
  have iso := isolation_of_trials F H hm hn a b
  convert density_of_isolation (by norm_num) (by norm_num) iso using 1
  norm_num

theorem initial_supply_of_trials (F : Grid 1032 m) (hm : m = 2^7300000000)
    (s : InitialTrials F) :
    ∃ N, MomentSupply F (initial (G:=701) (by decide)) N 1000000 (40045/10000) := by
  have p : SmoothPass (701*m) (999/2000) (1/5000) 1000000 (40045/10000) := by
    rw [hm]
    exact near701_smooth
  exact grid_of_trials F (initial (G:=701) (by decide)) (by norm_num) (by norm_num) p s

theorem sandwich_of_trials (F : Grid 1032 m) (hm : m = 2^7300000000)
    (s : InitialTrials F) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A,
    A.max' h.nonempty = M →
    (10934/32875:ℝ) ≤ ((A.min' h.nonempty:ℝ)-1)/M ∧
    (A.min' h.nonempty:ℝ)/M ≤ exp (-1) - log (log M)/(2*exp 1*log M) ∧
    (57608/100000:ℝ) < (A.card:ℝ)/M ∧
    (A.card:ℝ)/M ≤ 1 - exp (-1) - log (log M)/(20*log M) := by
  obtain ⟨_,input⟩ := initial_supply_of_trials F hm s
  obtain ⟨Z,hZ⟩ := near701_first_and_arity F input
  filter_upwards [upper_envelope,eventually_ge_atTop Z] with M t big A h he
  obtain ⟨a,k⟩ := hZ A h (by rwa [he])
  rw [he] at a k
  obtain ⟨u,v⟩ := t A h he
  exact ⟨a,u.trans_eq (by unfold rate; ring),k,v.trans_eq (by unfold rate; ring)⟩

end
end Erdos287.Scheme12Density
