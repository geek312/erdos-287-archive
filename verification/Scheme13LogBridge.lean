import verification.Scheme13LogLimit
import verification.Scheme13Average

/-! The adaptive high strip at each actual endpoint. Both the signed
ordered-pair criterion and the Cesàro criterion are invariant under this
change of cutoff. The latter assertion uses the fixed-presieve limit. -/
namespace Erdos287.Scheme13LogBridge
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


open Scheme13LogLimit (rest difference high_iff stable)
open Scheme13Average (Cesaro linear)
open Scheme12AuxModel (Sites)
open Scheme13GroupFiniteness (cap)

def highPart (s : Span) (B : Sites (Fin k) → ℕ) (W : ℕ) (b δ : ℝ)
    (f : V (k+2) → ℝ) : Prop :=
  Tendsto (fun x => rest true s B W b δ f x / base (k+2) W x) stages (𝓝 0)

def onMarks (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m)
    (s : Span) (b δ : ℝ) (f : V (k+2) → ℝ) : Prop :=
  ∀ (g : Fin G) (i j : Fin m) (ne : i ≠ j),
    highPart s ((A ∘ e) ∘ markedOrder e g ne) (modulusSeed A) b δ f

def adaptive (A : Fin G × Fin m → ℕ) (s : Span) (b δ : ℝ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), ∀ᶠ n in atTop,
    onMarks A (indexing hk) s b δ (scaledTest (k+2) δ n)

def LogStripDispersion (G m : ℕ) (b δ : ℝ) : Prop :=
  if G = 11 then adaptive (elevenSlopes m) elevenSpan b δ
  else if G = 26 then adaptive (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample b δ
  else False

theorem scaled (hk : G*m = k+2) (hcap : 0 < Scheme10Kernel.cap (G*m))
    (hd : 0 < δ) (n : ℕ) : Test (scaledTest (k+2) δ n) δ := by
  rw [hk] at hcap
  exact ⟨scaled_c1 _ _ _,fun _ => scaled_bounds _,fun x e => scaled_symm x e,
    scaled_vanish hd hcap⟩

theorem ordered_iff (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) (hd : 0 < δ) (hu : δ ≤ 1) :
    onArray A s b δ ↔ adaptive A s b δ := by
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have eq (n : ℕ) : testStrip A (indexing hk) s b δ (scaledTest (k+2) δ n) =
      onMarks A (indexing hk) s b δ (scaledTest (k+2) δ n) := by
    apply propext
    refine forall_congr' fun g => forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun h => ?_
    exact high_iff (fun D => system_comp (system_comp (system hpos hinj D) (indexing hk))
      (markedOrder (indexing hk) g h)) (scaled hk hcap hd n) hd hu b s
  simp_rw [eq]

theorem eleven_iff (hcap : 0 < Scheme10Kernel.cap (11*m)) (hd : 0 < δ) (hu : δ ≤ 1) :
    ContractedUpperStripDispersion 11 m b δ ↔ LogStripDispersion 11 m b δ := by
  rw [ContractedUpperStripDispersion,LogStripDispersion,if_pos rfl,if_pos rfl]
  exact ordered_iff (fun z => (eleven m).slope_pos z.1 z.2) (eleven m).slope_injective
    hcap hd hu

theorem twenty_six_iff (hcap : 0 < Scheme10Kernel.cap (26*m)) (hd : 0 < δ) (hu : δ ≤ 1) :
    ContractedUpperStripDispersion 26 m b δ ↔ LogStripDispersion 26 m b δ := by
  simp only [ContractedUpperStripDispersion,LogStripDispersion,if_neg (by decide : 26 ≠ (11:ℕ))]
  exact ordered_iff (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _)
    hcap hd hu

def entry (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m) (s : Span)
    (b δ : ℝ) (f : V (k+2) → ℝ) (g : Fin G) (i j : Fin m) (x : Stage) : ℝ :=
  if h : i ≠ j then
    rest true s ((A ∘ e) ∘ markedOrder e g h) (modulusSeed A) b δ f x /
      base (k+2) (modulusSeed A) x
  else 0

def total (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m)
    (s : Span) (b δ : ℝ) (f : V (k+2) → ℝ) (x : Stage) :=
  ∑ g, ∑ i, ∑ j, entry A e s b δ f g i j x

def LogCesaro (A : Fin G × Fin m → ℕ) (s : Span) (b δ : ℝ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), ∃ᶠ n in atTop, ∃ᶠ D in atTop,
    Tendsto (fun X => (∑ N ∈ range X, total A (indexing hk) s b δ
      (scaledTest (k+2) δ n) (D,N))/(X:ℝ)) atTop (𝓝 0)

theorem entry_diff (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (s : Span) (b : ℝ)
    (e : Fin (k+2) ≃ Fin G × Fin m) (D : ℕ) (g : Fin G) (i j : Fin m) :
    Tendsto (fun N => directed A e s b δ f g i j (D,N) -
      entry A e s b δ f g i j (D,N)) atTop (𝓝 0) := by
  by_cases h : i ≠ j
  · simp only [directed,entry,dif_pos h]
    exact tendsto_map'_iff.mp (difference D (fun a =>
      system_comp (system_comp (system hpos hinj a) e) (markedOrder e g h)) t hd hu b s)
  · simp only [directed,entry,dif_neg h,sub_self]
    exact tendsto_const_nhds

theorem total_diff (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hu : δ ≤ 1) (s : Span) (b : ℝ)
    (e : Fin (k+2) ≃ Fin G × Fin m) (D : ℕ) :
    Tendsto (fun N => linear A e s b δ f (D,N) - total A e s b δ f (D,N)) atTop (𝓝 0) := by
  have z := tendsto_finsetSum univ fun g _ => tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => entry_diff hpos hinj t hd hu s b e D g i j
  simpa only [linear,total,sum_sub_distrib,sum_const_zero] using z

theorem means_iff {u v : ℕ → ℝ} (h : Tendsto (fun n => u n - v n) atTop (𝓝 0)) :
    Tendsto (fun X => (∑ n ∈ range X,u n)/(X:ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun X => (∑ n ∈ range X,v n)/(X:ℝ)) atTop (𝓝 0) := by
  apply stable
  refine h.cesaro.congr fun X => ?_
  rw [sum_sub_distrib,← sub_div,div_eq_inv_mul]

theorem cesaro_iff (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) (hd : 0 < δ) (hu : δ ≤ 1) :
    Cesaro A s b δ ↔ LogCesaro A s b δ := by
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  constructor
  · intro w
    exact w.mono fun n hn => hn.mono fun D ht =>
      (means_iff (total_diff hpos hinj (scaled hk hcap hd n) hd hu s b (indexing hk) D)).mp ht
  · intro w
    exact w.mono fun n hn => hn.mono fun D ht =>
      (means_iff (total_diff hpos hinj (scaled hk hcap hd n) hd hu s b (indexing hk) D)).mpr ht

theorem eleven_cesaro_iff (hcap : 0 < Scheme10Kernel.cap (11*m)) (hd : 0 < δ) (hu : δ ≤ 1) :
    Cesaro (elevenSlopes m) elevenSpan b δ ↔ LogCesaro (elevenSlopes m) elevenSpan b δ :=
  cesaro_iff (fun z => (eleven m).slope_pos z.1 z.2) (eleven m).slope_injective hcap hd hu

theorem twenty_six_cesaro_iff (hcap : 0 < Scheme10Kernel.cap (26*m)) (hd : 0 < δ) (hu : δ ≤ 1) :
    Cesaro (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample b δ ↔
      LogCesaro (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample b δ :=
  cesaro_iff (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _) hcap hd hu

theorem finite_eleven_of_log_strip
    (h : LogStripDispersion 11 (2^100388495)
      (5457899014/10000000000) (70167224/1000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13GroupFiniteness.finite_eleven_of_contracted_upper_strip
  exact (eleven_iff (Scheme13GroupFiniteness.cap (r:=100388495) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num)).mpr h

theorem finite_eleven_of_log_cesaro
    (h : LogCesaro (elevenSlopes (2^100388495)) elevenSpan
      (5457899014/10000000000) (70167224/1000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_eleven_of_cesaro
  exact (eleven_cesaro_iff (Scheme13GroupFiniteness.cap (r:=100388495) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num)).mpr h

theorem finite_eleven_midpoint_of_log_strip
    (h : LogStripDispersion 11 (2^100388495)
      (109157980279197/200000000000000) (15156120281083/216000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13GroupFiniteness.finite_eleven_midpoint_of_contracted_upper_strip
  exact (eleven_iff (Scheme13GroupFiniteness.cap (r:=100388495) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num)).mpr h

theorem finite_eleven_midpoint_of_log_cesaro
    (h : LogCesaro (elevenSlopes (2^100388495)) elevenSpan
      (109157980279197/200000000000000) (15156120281083/216000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_eleven_midpoint_of_cesaro
  exact (eleven_cesaro_iff (Scheme13GroupFiniteness.cap (r:=100388495) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num)).mpr h

theorem finite_twenty_six_of_log_strip
    (h : LogStripDispersion 26 (2^1783596)
      (5422799621/10000000000) (804112866/1000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13GroupFiniteness.finite_twenty_six_of_contracted_upper_strip
  exact (twenty_six_iff (Scheme13GroupFiniteness.cap (r:=1783596) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num)).mpr h

theorem finite_twenty_six_of_log_cesaro
    (h : LogCesaro (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (5422799621/10000000000) (804112866/1000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_twenty_six_of_cesaro
  exact (twenty_six_cesaro_iff (Scheme13GroupFiniteness.cap (r:=1783596) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num)).mpr h

theorem finite_twenty_six_midpoint_of_log_strip
    (h : LogStripDispersion 26 (2^1783596)
      (135569990521589/250000000000000) (1042130274595957/1296000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13GroupFiniteness.finite_twenty_six_midpoint_of_contracted_upper_strip
  exact (twenty_six_iff (Scheme13GroupFiniteness.cap (r:=1783596) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num)).mpr h

theorem finite_twenty_six_midpoint_of_log_cesaro
    (h : LogCesaro (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (135569990521589/250000000000000) (1042130274595957/1296000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply Scheme13Average.finite_twenty_six_midpoint_of_cesaro
  exact (twenty_six_cesaro_iff (Scheme13GroupFiniteness.cap (r:=1783596) rfl (by decide)
    (by norm_num [dyadicFloor])) (by norm_num) (by norm_num)).mpr h

end
end Erdos287.Scheme13LogBridge
