import verification.Scheme13RootPair
import verification.Scheme13Aligned

/-! Same selection of weights and layouts as in Scheme13ContractedBridge.
Only the estimate producing the upper pair moment is changed. -/
namespace Erdos287.Scheme13FactorApplication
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

open Scheme13ContractedBridge Scheme13RootLimit
open Scheme13GroupFiniteness Scheme11Product Scheme13RationalTests
variable {β α : ℝ} {r m₀ : ℕ}

/-- The two weights may vary independently, on the actual slope array. -/
def AtMarks (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m)
    (β α : ℝ) (r : ℕ) : Prop :=
  ∀ (g : Fin G) (i j : Fin m) (ne : i ≠ j),
    ForMarks ((A ∘ e) ∘ markedOrder e g ne) (modulusSeed A) β α r

def OnLayout (A : Fin G × Fin m → ℕ) (β α : ℝ) (r : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), AtMarks A (indexing hk) β α r

theorem required_pair (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hβ : b < β) (hu : β ≤ 1) (hr : b ≤ (β-b)*r) (ha : 2*δ ≤ α)
    (dsp : AtMarks A e β α r) (g : Fin G) {i j : Fin m} (ne : i ≠ j) :
    Upper (second s (modulusSeed A) δ (A ∘ e) f (e.symm (g,i)) (e.symm (g,j)))
      (frac s * (2/b*mean (paired f))) := by
  have hp := Classical.choose_spec (mark (e.symm.injective.ne
    (show (g,i) ≠ (g,j) by simp [ne])))
  have eq : markedOrder e g ne none = e.symm (g,i) ∧
      markedOrder e g ne (some none) = e.symm (g,j) := hp
  rw [← eq.1,← eq.2]
  exact Scheme13RootPair.pair (Nat.factorial_pos _) (fun D => system_comp (system hpos hinj D) e)
    t hd hb hc hβ hu hr ha s _ (dsp g i j ne)

set_option maxHeartbeats 1900000 in
theorem approximate (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hβ : b < β) (hu : β ≤ 1) (hr : b ≤ (β-b)*r) (ha : 2*δ ≤ α)
    (hv : 2*δ < 1/2) (dsp : AtMarks A e β α r)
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
      have h := required_pair (s:=s) e hpos hinj t hd hb hc hβ hu hr ha dsp g ne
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
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hβ : b < β) (hu : β ≤ 1) (hr : b ≤ (β-b)*r) (ha : 2*δ ≤ α) (hv : 2*δ < 1/2)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) (dsp : OnLayout A β α r) :
    ∀ᶠ n in atTop, 0 < smoothValue (G*m) δ 0 n → SmoothLimits A (win s) b δ n := by
  have le : δ ≤ 1 := by linarith
  obtain ⟨k,hk⟩ : ∃ k, G*m = k+2 := ⟨G*m-2,by omega⟩
  rw [hk] at hcap
  have h := dsp k hk
  apply Eventually.of_forall
  intro n
  unfold SmoothLimits
  rw [hk]
  intro hi
  have t : Test (scaledTest (k+2) δ n) δ :=
    ⟨scaled_c1 _ _ _,fun _ => scaled_bounds _,fun x e => scaled_symm x e,scaled_vanish hd hcap⟩
  exact site_limits (approximate (s:=s) (indexing hk) hpos hinj t hd hb hc hβ hu hr ha hv h
    (scaled_I hd le hcap) hi (scaled_J hd le hcap) (scaled_C hd le hcap))


theorem via11 (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hβ : b < β) (hu : β ≤ 1) (hj : b ≤ (β-b)*m₀) (ha : 2*δ ≤ α) (hv : 2*δ < 1/2)
    (p : ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 3*11+3*β*μ < 11*μ ∧ Pass (11*2^r) b δ μ β)
    (dsp : OnLayout (elevenSlopes m) β α m₀) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have h := cap (G:=11) hm (by decide) hr
  obtain ⟨μ,β₀,hμ,hβ₀,margin,pass⟩ := p
  have t := smooth_pass h (b:=b) (δ:=δ) (μ:=μ) (β:=β₀) (by rw [hm]; exact pass)
  have s := signed_limits (s:=elevenSpan) (size hm (by decide))
    (fun z => (eleven m).slope_pos z.1 z.2) (eleven m).slope_injective
    hb hd hc hβ hu hj ha hv h dsp
  rw [window_eq] at s
  obtain ⟨n,hn,hl⟩ := (t.and s).exists
  have strict := hn.2.2.2.2.2
  obtain ⟨w,H,v⟩ := hl strict.1
  exact finite_eleven (eleven m) hμ hβ₀ margin strict v

theorem via26 (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hb : 0 < b) (hd : 0 < δ) (hc : δ ≤ b/3) (hβ : b < β) (hu : β ≤ 1) (hj : b ≤ (β-b)*m₀) (ha : 2*δ ≤ α) (hv : 2*δ < 1/2)
    (p : ∃ μ β : ℝ, 0 < μ ∧ 0 ≤ β ∧ 7*26+7*β*μ < 26*μ ∧ Pass (26*2^r) b δ μ β)
    (dsp : OnLayout (Scheme11TwentySix.slopes m) β α m₀) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have h := cap (G:=26) hm (by decide) hr
  obtain ⟨μ,β₀,hμ,hβ₀,margin,pass⟩ := p
  have t := smooth_pass h (b:=b) (δ:=δ) (μ:=μ) (β:=β₀) (by rw [hm]; exact pass)
  have s := signed_limits (s:=Scheme13FixedTrials.sample) (size hm (by decide))
    (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _)
    hb hd hc hβ hu hj ha hv h dsp
  obtain ⟨n,hn,hl⟩ := (t.and s).exists
  have strict := hn.2.2.2.2.2
  obtain ⟨w,H,v⟩ := hl strict.1
  exact finite_26 hμ hβ₀ margin strict v


theorem finite_aligned
    (h : OnLayout (Scheme11TwentySix.slopes (2^16000000)) (27/50) (1/1600) 1349) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  exact via26 (r:=16000000) (b:=5396/10000) (δ:=1/3201)
    rfl (by norm_num [dyadicFloor]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨3464,370645/100000,by norm_num,by norm_num,by norm_num,Scheme13Aligned.certificate⟩ h

theorem finite_eleven {j : ℕ} (hβ : 5457899014/10000000000 < β) (hu : β ≤ 1)
    (hj : 5457899014/10000000000 ≤ (β-5457899014/10000000000)*j)
    (h : OnLayout (elevenSlopes (2^100388495)) β (2*(70167224/1000000000000)) j) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  exact via11 (r:=100388495) (δ:=70167224/1000000000000)
    rfl (by norm_num [dyadicFloor]) (by norm_num) (by norm_num) (by norm_num)
    hβ hu hj le_rfl (by norm_num) eleven_test h

theorem finite_twenty_six {j : ℕ} (hβ : 5422799621/10000000000 < β) (hu : β ≤ 1)
    (hj : 5422799621/10000000000 ≤ (β-5422799621/10000000000)*j)
    (h : OnLayout (Scheme11TwentySix.slopes (2^1783596)) β (2*(804112866/1000000000000)) j) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  exact via26 (r:=1783596) (δ:=804112866/1000000000000)
    rfl (by norm_num [dyadicFloor]) (by norm_num) (by norm_num) (by norm_num)
    hβ hu hj le_rfl (by norm_num) twenty_six_test h

end
end Erdos287.Scheme13FactorApplication
