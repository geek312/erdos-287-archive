import verification.Scheme13LogBridge
import verification.Scheme13CenteredLimit

/-! The remaining signed sum consists of centered divisibility tests
on fixed background progressions. Long mean cancellation transfers
exactly. A local one-sided mean also suffices. -/
namespace Erdos287.Scheme13CenteredBridge
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer Scheme11Grouped Scheme11Box
open Scheme12DoubleBox Scheme13System Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments Scheme13Pair Scheme13PairModel Scheme12Transfer
open Scheme11GroupLimits Scheme13TrialAssembly Scheme13ScaledTest Scheme11Applications
open Scheme13Residual Scheme11MidpointApplication Scheme5 Scheme7 Scheme11Product
open Scheme13ContractedBridge Scheme13Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {G m k h X N : ℕ} {b δ μ β ρ c : ℝ} {A : Fin G × Fin m → ℕ}
  {f : V (k+2) → ℝ} {s : Span}



open Scheme13LogBridge (scaled means_iff)
open Scheme13CenteredLimit (residual difference)
open Scheme13Average (linear Cesaro nearEnd Cover Recurrent lo_ge joint_le_linear)

def entry (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m) (s : Span)
    (b δ : ℝ) (f : V (k+2) → ℝ) (g : Fin G) (i j : Fin m) (x : Stage) : ℝ :=
  if h : i ≠ j then
    residual s ((A ∘ e) ∘ markedOrder e g h) (modulusSeed A) b δ f x /
      base (k+2) (modulusSeed A) x
  else 0

def total (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m)
    (s : Span) (b δ : ℝ) (f : V (k+2) → ℝ) (x : Stage) :=
  ∑ g, ∑ i, ∑ j, entry A e s b δ f g i j x

def CenteredCesaro (A : Fin G × Fin m → ℕ) (s : Span) (b δ : ℝ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), ∃ᶠ n in atTop, ∃ᶠ D in atTop,
    Tendsto (fun X => (∑ N ∈ range X, total A (indexing hk) s b δ
      (scaledTest (k+2) δ n) (D,N))/(X:ℝ)) atTop (𝓝 0)

theorem entry_diff (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hδ : 2*δ < 1/2) (hb : 0 < b) (hu : b ≤ 1) (s : Span)
    (e : Fin (k+2) ≃ Fin G × Fin m) (D : ℕ) (g : Fin G) (i j : Fin m) :
    Tendsto (fun N => Scheme13LogBridge.entry A e s b δ f g i j (D,N) -
      entry A e s b δ f g i j (D,N)) atTop (𝓝 0) := by
  by_cases h : i ≠ j
  · simp only [Scheme13LogBridge.entry,entry,dif_pos h]
    exact tendsto_map'_iff.mp (difference D (fun a =>
      system_comp (system_comp (system hpos hinj a) e) (markedOrder e g h)) t hd hδ hb hu s)
  · simp only [Scheme13LogBridge.entry,entry,dif_neg h,sub_self]
    exact tendsto_const_nhds

theorem total_diff (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hδ : 2*δ < 1/2) (hb : 0 < b) (hu : b ≤ 1) (s : Span)
    (e : Fin (k+2) ≃ Fin G × Fin m) (D : ℕ) :
    Tendsto (fun N => linear A e s b δ f (D,N) - total A e s b δ f (D,N)) atTop (𝓝 0) := by
  have v := Scheme13LogBridge.total_diff hpos hinj t hd (by linarith) s b e D
  have z := tendsto_finsetSum univ fun g _ => tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => entry_diff hpos hinj t hd hδ hb hu s e D g i j
  have w : Tendsto (fun N => Scheme13LogBridge.total A e s b δ f (D,N) -
      total A e s b δ f (D,N)) atTop (𝓝 0) := by
    simpa only [Scheme13LogBridge.total,total,sum_sub_distrib,sum_const_zero] using z
  simpa only [add_zero,sub_add_sub_cancel] using v.add w

theorem cesaro_iff (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) (hd : 0 < δ) (hδ : 2*δ < 1/2)
    (hb : 0 < b) (hu : b ≤ 1) :
    Cesaro A s b δ ↔ CenteredCesaro A s b δ := by
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  constructor
  · intro w
    exact w.mono fun n hn => hn.mono fun D ht =>
      (means_iff (total_diff hpos hinj (scaled hk hcap hd n) hd hδ hb hu s (indexing hk) D)).mp ht
  · intro w
    exact w.mono fun n hn => hn.mono fun D ht =>
      (means_iff (total_diff hpos hinj (scaled hk hcap hd n) hd hδ hb hu s (indexing hk) D)).mpr ht

theorem eleven_cesaro_iff (hcap : 0 < Scheme10Kernel.cap (11*m)) (hd : 0 < δ) (hδ : 2*δ < 1/2)
    (hb : 0 < b) (hu : b ≤ 1) :
    Cesaro (elevenSlopes m) elevenSpan b δ ↔ CenteredCesaro (elevenSlopes m) elevenSpan b δ :=
  cesaro_iff (fun z => (eleven m).slope_pos z.1 z.2) (eleven m).slope_injective hcap hd hδ hb hu

theorem twenty_six_cesaro_iff (hcap : 0 < Scheme10Kernel.cap (26*m)) (hd : 0 < δ) (hδ : 2*δ < 1/2)
    (hb : 0 < b) (hu : b ≤ 1) :
    Cesaro (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample b δ ↔
      CenteredCesaro (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample b δ :=
  cesaro_iff (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _) hcap hd hδ hb hu

theorem finite_eleven_of_centered_cesaro
    (h : CenteredCesaro (elevenSlopes (2^100388495)) elevenSpan
      (5457899014/10000000000) (70167224/1000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_eleven_of_cesaro
  exact (eleven_cesaro_iff (Scheme13GroupFiniteness.cap (r:=100388495) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr h

theorem finite_eleven_midpoint_of_centered_cesaro
    (h : CenteredCesaro (elevenSlopes (2^100388495)) elevenSpan
      (109157980279197/200000000000000) (15156120281083/216000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_eleven_midpoint_of_cesaro
  exact (eleven_cesaro_iff (Scheme13GroupFiniteness.cap (r:=100388495) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr h

theorem finite_twenty_six_of_centered_cesaro
    (h : CenteredCesaro (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (5422799621/10000000000) (804112866/1000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_twenty_six_of_cesaro
  exact (twenty_six_cesaro_iff (Scheme13GroupFiniteness.cap (r:=1783596) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr h

theorem finite_twenty_six_midpoint_of_centered_cesaro
    (h : CenteredCesaro (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (135569990521589/250000000000000) (1042130274595957/1296000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_twenty_six_midpoint_of_cesaro
  exact (twenty_six_cesaro_iff (Scheme13GroupFiniteness.cap (r:=1783596) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr h

/-- A strict allowance on the one-sided mean. No convergence and no
bound on the negative part of the sum is assumed. -/
def LocalUpper (h : ℕ) (u : ℕ → ℝ) (r : ℝ) : Prop :=
  ∃ c < r, ∀ᶠ X in atTop, (∑ N ∈ nearEnd h X, u N) ≤ (nearEnd h X).card * c

theorem upper_recurrent {u v : ℕ → ℝ} {r : ℝ} (hh : 2 ≤ h)
    (z : Tendsto (fun n => u n - v n) atTop (𝓝 0)) (a : LocalUpper h v r) :
    Recurrent h (fun n => u n ≤ r) := by
  obtain ⟨c,hc,lim⟩ := a
  obtain ⟨n,hn⟩ := eventually_atTop.mp (z.eventually (gt_mem_nhds (sub_pos.mpr hc)))
  filter_upwards [lim,eventually_ge_atTop (2*n)] with X hx hX
  by_contra! bad
  have non : (nearEnd h X).Nonempty := ⟨X,mem_Ico.mpr ⟨Nat.sub_le _ _,by omega⟩⟩
  have lt (i : ℕ) (hi : i ∈ nearEnd h X) : c < v i := by
    have hlo := (mem_Ico.mp hi).1
    have h₁ := lo_ge hh X
    have ht : u i - v i < r-c := hn i (by omega)
    linarith only [ht,bad i hi]
  have bnd := Finset.sum_lt_sum_of_nonempty (f:=fun _ => c) (g:=v) non lt
  rw [sum_const,nsmul_eq_mul] at bnd
  exact bnd.not_ge hx

def WindowMean (A : Fin G × Fin m → ℕ) (s : Span) (b δ ρ : ℝ) (h : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), ∃ᶠ n in atTop, ∃ᶠ D in atTop,
    LocalUpper h (fun N => total A (indexing hk) s b δ (scaledTest (k+2) δ n) (D,N))
      (ρ * (frac s * smoothValue (k+2) δ 0 n))

theorem cover (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) (hd : 0 < δ) (hδ : 2*δ < 1/2)
    (hb : 0 < b) (hu : b ≤ 1) (hh : 2 ≤ h) (w : WindowMean A s b δ ρ h) :
    Cover A s b δ ρ h := by
  intro k hk
  refine (w k hk).mono fun n hn => hn.mono fun D ht => ?_
  have z := total_diff hpos hinj (scaled hk hcap hd n) hd hδ hb hu s (indexing hk) D
  have r := upper_recurrent hh z ht
  filter_upwards [r] with X hX
  obtain ⟨N,hN,hv⟩ := hX
  exact ⟨N,hN,(joint_le_linear _ _ _ _ _ _ _).trans hv⟩

theorem finite_eleven_of_window_mean
    (h : WindowMean (elevenSlopes (2^100388495)) elevenSpan
      (5457899014/10000000000) (70167224/1000000000000) (1/5000) 254) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_eleven_of_cover
  exact cover (fun z => (eleven _).slope_pos z.1 z.2) (eleven _).slope_injective
    (Scheme13GroupFiniteness.cap (r:=100388495) rfl (by decide) (by norm_num [dyadicFloor]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) h

theorem finite_eleven_midpoint_of_window_mean
    (h : WindowMean (elevenSlopes (2^100388495)) elevenSpan
      (109157980279197/200000000000000) (15156120281083/216000000000000000) (1/10000) 254) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_eleven_midpoint_of_cover
  exact cover (fun z => (eleven _).slope_pos z.1 z.2) (eleven _).slope_injective
    (Scheme13GroupFiniteness.cap (r:=100388495) rfl (by decide) (by norm_num [dyadicFloor]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) h

theorem finite_twenty_six_of_window_mean
    (h : WindowMean (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (5422799621/10000000000) (804112866/1000000000000) (1/500) 2503) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_twenty_six_of_cover
  exact cover (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _)
    (Scheme13GroupFiniteness.cap (r:=1783596) rfl (by decide) (by norm_num [dyadicFloor]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) h

theorem finite_twenty_six_midpoint_of_window_mean
    (h : WindowMean (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (135569990521589/250000000000000) (1042130274595957/1296000000000000000) (1/500) 2503) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_twenty_six_midpoint_of_cover
  exact cover (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _)
    (Scheme13GroupFiniteness.cap (r:=1783596) rfl (by decide) (by norm_num [dyadicFloor]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) h

end
end Erdos287.Scheme13CenteredBridge
