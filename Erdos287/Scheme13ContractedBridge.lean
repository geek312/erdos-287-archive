import Erdos287.Scheme13Residual
import Erdos287.Scheme13TrialDiagonal
import Erdos287.Scheme13FixedTrials
import Erdos287.Scheme7Construction

/-! The two families use their own fixed arrays, windows and rational
tests. The only analytic input is a signed upper-strip discrepancy. -/
namespace Erdos287.Scheme13ContractedBridge
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer Scheme11Grouped Scheme11Box
open Scheme12DoubleBox Scheme13System Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments Scheme13Pair Scheme13PairModel Scheme12Transfer
open Scheme11GroupLimits Scheme13TrialAssembly Scheme13ScaledTest Scheme11Applications
open Scheme13Residual Scheme13TrialDiagonal Scheme11MidpointApplication Scheme5 Scheme7
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section

variable {G m k W : ℕ} {I J C b δ : ℝ} {A : Fin G × Fin m → ℕ}
  {f : V (k+2) → ℝ} {s : Span}

def modulusSeed (A : Fin G × Fin m → ℕ) := (∑ i, A i).factorial

theorem system (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A) :
    ∀ D, System A (preMod (modulusSeed A) D) := by
  have h (x : Fin G × Fin m) : A x ≤ ∑ i, A i :=
    single_le_sum (f:=A) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact fun _ => from_preMod (Nat.factorial_pos _) hpos hinj
    (fun x => Nat.dvd_factorial (hpos x) (h x))
    (fun x _ e => Nat.dvd_factorial (Nat.sub_pos_of_lt e) ((Nat.sub_le _ _).trans (h x)))

def indexing (hk : G*m = k+2) : Fin (k+2) ≃ Fin G × Fin m :=
  Fintype.equivOfCardEq (by simp [hk])

def markedOrder (e : Fin (k+2) ≃ Fin G × Fin m) (g : Fin G)
    {i j : Fin m} (h : i ≠ j) : Sites (Fin k) ≃ Fin (k+2) :=
  Classical.choose (mark (e.symm.injective.ne (show (g,i) ≠ (g,j) by simp [h])))

def testStrip (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m)
    (s : Span) (b δ : ℝ) (f : V (k+2) → ℝ) : Prop :=
  ∀ (g : Fin G) (i j : Fin m) (ne : i ≠ j),
    high s ((A ∘ e) ∘ markedOrder e g ne) (modulusSeed A) b δ f

def onArray (A : Fin G × Fin m → ℕ) (s : Span) (b δ : ℝ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), ∀ᶠ n in atTop,
    testStrip A (indexing hk) s b δ (scaledTest (k+2) δ n)

def eleven (m : ℕ) : ElevenArray m := Classical.choose (exists_eleven_array m)

def elevenSpan : Span := ⟨1,200,by decide⟩

def elevenSlopes (m : ℕ) (z : Fin 11 × Fin m) := (eleven m).slope z.1 z.2

/-- Only the two specified arithmetic families. At each group count
the definition reduces to one assertion on the high-modulus rows. -/
def ContractedUpperStripDispersion (G m : ℕ) (b δ : ℝ) : Prop :=
  if G = 11 then onArray (elevenSlopes m) elevenSpan b δ
  else if G = 26 then onArray (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample b δ
  else False

theorem window_eq : win elevenSpan = elevenWindow := by
  funext N
  ext i
  simp only [win,lo,hi,elevenSpan,elevenWindow,mem_Icc,mem_Ioc]
  omega


theorem required_pair (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1)
    (dsp : testStrip A e s b δ f) (g : Fin G) {i j : Fin m} (ne : i ≠ j) :
    Upper (second s (modulusSeed A) δ (A ∘ e) f (e.symm (g,i)) (e.symm (g,j)))
      (frac s * (2/b*mean (paired f))) := by
  have hp := Classical.choose_spec (mark (e.symm.injective.ne
    (show (g,i) ≠ (g,j) by simp [ne])))
  have eq : markedOrder e g ne none = e.symm (g,i) ∧
      markedOrder e g ne (some none) = e.symm (g,j) := hp
  rw [← eq.1,← eq.2]
  exact Scheme13Residual.pair (Nat.factorial_pos _) (fun D => system_comp (system hpos hinj D) e)
    t hd hb hc hu s _ (dsp g i j ne)

set_option maxHeartbeats 1900000 in
theorem approximate (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1)
    (hv : 2*δ < 1/2) (dsp : testStrip A e s b δ f)
    (hI : mean (squareTest f) = I) (hi : 0 < I)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (hC : mean (paired f) = C) : Approximation A (win s) b I J C := by
  let W := modulusSeed A
  have hw : 0 < W := Nat.factorial_pos _
  have sys := fun D => system_comp (system hpos hinj D) e
  let w := wgt W δ (A ∘ e) f
  let H := fun x => base (k+2) W x * (frac s * I)
  have fr := frac_pos s
  apply Scheme13TrialAssembly.select
  intro ε he
  have ma : ∀ᶠ x in stages, |(∑ n ∈ win s x.2, w x n)/H x - 1| ≤ ε := by
    have h := mass_convergence hw sys t hd (by linarith) s
    rw [hI] at h
    have r := Scheme13TrialAssembly.normalize fr hi (base (k+2) W)
      (u:=fun x => ∑ n ∈ win s x.2, w x n) h he
    rw [div_self hi.ne'] at r
    exact r
  have si : ∀ᶠ x in stages, ∀ g i,
      |(∑ n ∈ win s x.2, w x n * (hit A n g i:ℝ))/H x - J/I| ≤ ε := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => ?_
    simp_rw [hit_eq A e]
    have h := single_convergence hw sys t hd hv s (e.symm (g,i))
    rw [hJ] at h
    exact Scheme13TrialAssembly.normalize fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2,
      w x n * prime (form (A ∘ e) (e.symm (g,i)) n)) h he
  have pa : ∀ᶠ x in stages, ∀ g i j, i ≠ j →
      (∑ n ∈ win s x.2, w x n * (hit A n g i:ℝ)*(hit A n g j:ℝ))/H x ≤ 2/b*C/I + ε := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i ≠ j
    · simp_rw [hit_eq A e]
      have h := required_pair e hpos hinj t hd hb hc hu dsp g ne
      rw [hC] at h
      have hh := normalize_upper fr hi (base (k+2) W) (u:=fun x => ∑ n ∈ win s x.2,
        w x n * prime (form (A ∘ e) (e.symm (g,i)) n) *
          prime (form (A ∘ e) (e.symm (g,j)) n)) h he
      exact hh.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => False.elim (ne h)
  filter_upwards [ma,si,pa,base_pos (k+2) W] with x mass sing pair hp
  exact ⟨w x,H x,⟨mul_pos hp (mul_pos fr hi),fun n _ => common_nonneg _ _ _ _ _⟩,
    mass,sing,pair⟩

set_option maxHeartbeats 2200000

theorem signed_limits (size : 2 ≤ G*m) (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) (dsp : onArray A s b δ) :
    ∀ᶠ n in atTop, 0 < smoothValue (G*m) δ 0 n → SmoothLimits A (win s) b δ n := by
  have le : δ ≤ 1 := by linarith
  obtain ⟨k,hk⟩ : ∃ k, G*m = k+2 := ⟨G*m-2,by omega⟩
  rw [hk] at hcap
  filter_upwards [dsp k hk] with n h
  unfold SmoothLimits
  rw [hk]
  intro hi
  have t : Test (scaledTest (k+2) δ n) δ :=
    ⟨scaled_c1 _ _ _,fun _ => scaled_bounds _,fun x e => scaled_symm x e,scaled_vanish hd hcap⟩
  exact site_limits (approximate (indexing hk) hpos hinj t hd hb hc hu hv h
    (scaled_I hd le hcap) hi (scaled_J hd le hcap) (scaled_C hd le hcap))

theorem eleven_limits (size : 2 ≤ 11*m)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (hcap : 0 < Scheme10Kernel.cap (11*m))
    (dsp : ContractedUpperStripDispersion 11 m b δ) :
    ∀ᶠ n in atTop, 0 < smoothValue (11*m) δ 0 n →
      SmoothLimits (elevenSlopes m) elevenWindow b δ n := by
  rw [ContractedUpperStripDispersion,if_pos rfl] at dsp
  rw [← window_eq]
  exact signed_limits size (fun z => (eleven m).slope_pos z.1 z.2)
    (eleven m).slope_injective hb hd hc hu hv hcap dsp

theorem twenty_six_limits (size : 2 ≤ 26*m)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (hcap : 0 < Scheme10Kernel.cap (26*m))
    (dsp : ContractedUpperStripDispersion 26 m b δ) :
    ∀ᶠ n in atTop, 0 < smoothValue (26*m) δ 0 n →
      SmoothLimits (Scheme11TwentySix.slopes m) sampleWindow b δ n := by
  rw [ContractedUpperStripDispersion,if_neg (by decide : 26 ≠ (11:ℕ)),if_pos rfl] at dsp
  exact signed_limits size (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _)
    hb hd hc hu hv hcap dsp


end
end Erdos287.Scheme13ContractedBridge
