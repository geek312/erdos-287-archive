import verification.Scheme13Joint

/-! Averaging the actual signed rows in the sample size. An exceptional
maximum would force a whole interval of bad windows, with explicit
relative length. All tests and all site arrays are those of Scheme 13. -/
namespace Erdos287.Scheme13Average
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

def nearEnd (h X : ℕ) := Ico (X-X/h) (X+1)
def Recurrent (h : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ᶠ X in atTop, ∃ N ∈ nearEnd h X, P N
def FewBad (h : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ᶠ X in atTop, ((range (X+1)).filter fun N => ¬P N).card ≤ X/h

def Prefix (h : ℕ) (u : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ᶠ X in atTop, |∑ N ∈ range X, u N| ≤ (c/(2*(h:ℝ)))*X

theorem lo_ge (hh : 2 ≤ h) (X : ℕ) : X ≤ 2*(X-X/h) := by
  have hv : X/h ≤ X/2 := Nat.div_le_div_left hh (by decide)
  omega

theorem sample_count (_hh : 2 ≤ h) (X : ℕ) : (nearEnd h X).card = X/h + 1 := by
  rw [nearEnd,Nat.card_Ico]
  have hz := Nat.div_le_self X h
  generalize X / h = t at *
  omega

theorem few_bad {P : ℕ → Prop} (hh : 2 ≤ h) (hp : FewBad h P) : Recurrent h P := by
  filter_upwards [hp] with X hx
  by_contra! hn
  have sub : nearEnd h X ⊆ (range (X+1)).filter fun N => ¬P N := by
    intro n hn'
    exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hn').2,hn _ hn'⟩
  have u := (card_le_card sub).trans hx
  rw [sample_count hh] at u
  omega

theorem prefix_of_mean (hh : 2 ≤ h) (hc : 0 < c) {u : ℕ → ℝ}
    (t : Tendsto (fun X => (∑ N ∈ range X, u N)/(X:ℝ)) atTop (𝓝 0)) :
    Prefix h u c := by
  have h₁ : 0 < h := by omega
  filter_upwards [Metric.tendsto_nhds.mp t (c/(2*(h:ℝ))) (by positivity),
      eventually_gt_atTop 0] with X hu hx
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp] at hu
  exact ((div_lt_iff₀ hp).mp hu).le

theorem mean_good (hh : 2 ≤ h) (hc : 0 ≤ c) {u : ℕ → ℝ}
    (t : Prefix h u c) : Recurrent h (fun N => u N ≤ c) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp t
  filter_upwards [eventually_ge_atTop (2*n),eventually_ge_atTop h] with X hX hg
  have hp : 0 < h := by omega
  have hq : 1 ≤ X/h := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hg)
  have hlo := lo_ge hh X
  let D := X-X/h
  have hd : n ≤ D := by unfold D; omega
  have he : D ≤ X+1 := by unfold D; omega
  have ha := (abs_le.mp (hn D hd)).1
  have hb := (abs_le.mp (hn (X+1) (by omega))).2
  have hl : (D:ℝ) + (X+1:ℕ) ≤ 2*X := by
    exact_mod_cast (show D + (X+1) ≤ 2*X by unfold D; omega)
  have hside : (∑ N ∈ nearEnd h X, u N) ≤ (nearEnd h X).card * c := by
    calc
      _ ≤ c/(2*h)*((D:ℝ) + (X+1:ℕ)) := by
        have hs : (∑ N ∈ range D, u N) + (∑ N ∈ nearEnd h X, u N) =
            ∑ N ∈ range (X+1), u N := sum_range_add_sum_Ico u he
        linarith only [ha,hb,hs]
      _ ≤ c/(2*h)*(2*X) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (X:ℝ)/h*c := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hc
        rw [sample_count hh]
        apply (div_le_iff₀ (by positivity : (0:ℝ)<h)).mpr
        exact_mod_cast le_of_lt (by simpa only [mul_comm h] using Nat.lt_mul_div_succ X hp :
          X < (X/h+1)*h)
  by_contra! hbad
  have non : (nearEnd h X).Nonempty := ⟨X,mem_Ico.mpr ⟨Nat.sub_le _ _,by omega⟩⟩
  have hz := Finset.sum_lt_sum_of_nonempty (f:=fun _ => c) (g:=u) non hbad
  rw [sum_const,nsmul_eq_mul] at hz
  exact hz.not_ge hside

theorem geometric11 (hx : 10000000 ≤ X) (hm : N ∈ nearEnd 254 X) :
    N ≤ X ∧ 1010*(X+1) ≤ 1014*N := by
  rw [nearEnd,mem_Ico] at hm
  omega

theorem geometric26 (hx : 10000000 ≤ X) (hm : N ∈ nearEnd 2503 X) :
    N ≤ X ∧ 10004*(X+1) ≤ 10008*N := by
  rw [nearEnd,mem_Ico] at hm
  omega

/-- The linear sum uses every directed error. There is no absolute
value and no choice of orientation in this definition. -/
def linear (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m)
    (s : Span) (b δ : ℝ) (f : V (k+2) → ℝ) (x : Stage) :=
  ∑ g, ∑ i, ∑ j, directed A e s b δ f g i j x

theorem joint_le_linear (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m)
    (s : Span) (b δ : ℝ) (f : V (k+2) → ℝ) (x : Stage) :
    joint A e s b δ f x ≤ linear A e s b δ f x :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => min_le_left ..

def Cover (A : Fin G × Fin m → ℕ) (s : Span) (b δ ρ : ℝ) (h : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), ∃ᶠ n in atTop, ∃ᶠ D in atTop,
    Recurrent h (fun N =>
      joint A (indexing hk) s b δ (scaledTest (k+2) δ n) (D,N) ≤
        ρ * (frac s * smoothValue (k+2) δ 0 n))

def SparseFailures (A : Fin G × Fin m → ℕ) (s : Span) (b δ ρ : ℝ) (h : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), ∃ᶠ n in atTop, ∃ᶠ D in atTop,
    FewBad h (fun N =>
      joint A (indexing hk) s b δ (scaledTest (k+2) δ n) (D,N) ≤
        ρ * (frac s * smoothValue (k+2) δ 0 n))

def Averaged (A : Fin G × Fin m → ℕ) (s : Span) (b δ ρ : ℝ) (h : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), ∃ᶠ n in atTop, ∃ᶠ D in atTop,
    Prefix h (fun N => linear A (indexing hk) s b δ (scaledTest (k+2) δ n) (D,N))
      (ρ * (frac s * smoothValue (k+2) δ 0 n))

def Cesaro (A : Fin G × Fin m → ℕ) (s : Span) (b δ : ℝ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), ∃ᶠ n in atTop, ∃ᶠ D in atTop,
    Tendsto (fun X => (∑ N ∈ range X, linear A (indexing hk) s b δ
      (scaledTest (k+2) δ n) (D,N))/(X:ℝ)) atTop (𝓝 0)

theorem cover_of_sparse (hh : 2 ≤ h) (z : SparseFailures A s b δ ρ h) :
    Cover A s b δ ρ h :=
  fun k hk => (z k hk).mono fun _ hn => hn.mono fun _ hd => few_bad hh hd

theorem cover_of_budget (z : Budget A s b δ ρ) (h : ℕ) : Cover A s b δ ρ h := by
  intro k hk
  refine (z k hk).mono fun n hn => hn.mono fun D hd => ?_
  filter_upwards [hd] with X hx
  exact ⟨X,mem_Ico.mpr ⟨Nat.sub_le _ _,by omega⟩,hx⟩

theorem cover_of_average (hh : 2 ≤ h) (z : Averaged A s b δ ρ h) :
    Cover A s b δ ρ h := by
  intro k hk
  refine (z k hk).mono fun n hn => hn.mono fun D hd => ?_
  have pos : 0 ≤ ρ * (frac s * smoothValue (k+2) δ 0 n) := by
    obtain ⟨X,hx,hp⟩ := (hd.and (eventually_gt_atTop 0)).exists
    by_contra! hn'
    have hp' : 0 < h := by omega
    have hv := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hn' (by positivity : (0:ℝ) < 2*h))
      (by positivity : (0:ℝ) < X)
    exact (abs_nonneg _).not_gt (lt_of_le_of_lt hx hv)
  filter_upwards [mean_good hh pos hd] with X hz
  obtain ⟨N,hN,good⟩ := hz
  exact ⟨N,hN,(joint_le_linear ..).trans good⟩

theorem average_of_cesaro (hcap : 0 < Scheme10Kernel.cap (G*m))
    (p : Pass (G*m) b δ μ β) (hρ : 0 < ρ) (hh : 2 ≤ h)
    (z : Cesaro A s b δ) : Averaged A s b δ ρ h := by
  intro k hk
  have hp := smooth_pass hcap p
  rw [hk] at hp
  exact ((z k hk).and_eventually hp).mono fun _ hn => hn.1.mono fun _ hd =>
    prefix_of_mean hh (mul_pos hρ (mul_pos (frac_pos s) hn.2.2.2.2.2.2.1)) hd

theorem recurrent_and {P Q : ℕ → Prop} (hh : 2 ≤ h)
    (a : Recurrent h P) (b : ∀ᶠ n in atTop, P n → Q n) : Recurrent h Q := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp b
  filter_upwards [a,eventually_ge_atTop (2*n)] with X hX hx
  obtain ⟨N,hN,hp⟩ := hX
  have e := (mem_Ico.mp hN).1
  have u := lo_ge hh X
  exact ⟨N,hN,hn _ (by omega) hp⟩


theorem recurrent_supply (hh : 2 ≤ h) (size : 2 ≤ G*m) (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hG : 0 < G)
    (hcap : 0 < Scheme10Kernel.cap (G*m))
    (p : Pass (G*m) b δ μ β) (hz : Cover A s b δ ρ h) :
    Recurrent h (fun N => ∃ w : ℕ → ℝ, (∀ n ∈ win s N, 0 ≤ w n) ∧
      ControlledMoments μ (enlarged G μ β ρ) (win s N) w (count A)) := by
  obtain ⟨k,hk⟩ : ∃ k, G*m = k+2 := ⟨G*m-2,by omega⟩
  have hpass := smooth_pass hcap p
  rw [hk] at hpass hcap
  obtain ⟨n,high,h₁⟩ := ((hz k hk).and_eventually hpass).exists
  obtain ⟨hi,_,hlo,hhi⟩ := h₁.2.2.2.2.2
  have hk' : ((G*m:ℕ):ℝ) = ((k+2:ℕ):ℝ) := by rw [hk]
  rw [← hk'] at hlo
  have le : δ ≤ 1 := by linarith
  rw [← scaled_C hd le hcap] at hhi
  have t : Test (scaledTest (k+2) δ n) δ :=
    ⟨scaled_c1 _ _ _,fun _ => scaled_bounds _,fun x e => scaled_symm x e,scaled_vanish hd hcap⟩
  have hc' := controlled (indexing hk) hpos hinj t hd hb hc hu hv hμ hβ hρ hG
    (scaled_I hd le hcap) hi (scaled_J hd le hcap) hlo hhi s
  obtain ⟨D,hgood,hctrl⟩ := (high.and_eventually (eventually_curry_iff.mp hc')).exists
  exact recurrent_and hh hgood hctrl

theorem finite_of_eventual (h : ∀ᶠ M in atTop, ¬ ExceptionalMax M) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp h
  have bound {M : ℕ} (hex : ExceptionalMax M) : M < D :=
    lt_of_not_ge fun hM => hD _ hM hex
  constructor
  · exact (Set.finite_Iio D).subset (fun _ ht => bound ht)
  · apply (Set.finite_Iio D).subset
    rintro _ ⟨A,hA,rfl⟩
    have incl : A ⊆ Finset.Icc 1 (A.max' hA.nonempty) := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hA.two_le a ha), A.le_max' a ha⟩
    have hcard : A.card ≤ A.max' hA.nonempty := by simpa using Finset.card_le_card incl
    exact lt_of_le_of_lt hcard (bound ⟨A,hA,rfl⟩)

theorem sampling {a l u U : ℕ} (ha : 0 < a) (hl : 0 < l) (hU : 0 < U)
    (hh : 2 ≤ h) (geometry : ∀ {X N}, 10000000 ≤ X → N ∈ nearEnd h X →
      N ≤ X ∧ l*(X+1) ≤ u*N) {P : ℕ → Prop}
    (hs : Recurrent h P) (start : ℕ) :
    ∀ᶠ M in atTop, ∃ N, start ≤ N ∧ P N ∧ l*(U*N) ≤ a*M ∧ a*M ≤ u*(U*N) := by
  have z := Nat.mul_pos hl hU
  let x := fun M => a*M/(l*U)
  have ht : Tendsto x atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n*(l*U))] with M hM
    exact (Nat.le_div_iff_mul_le z).mpr (hM.trans (Nat.le_mul_of_pos_left M ha))
  filter_upwards [ht.eventually hs,ht.eventually_ge_atTop 10000000,
    ht.eventually_ge_atTop (2*start)] with M hX hX' hX''
  obtain ⟨N,hN,hP⟩ := hX
  obtain ⟨lt,ge⟩ := geometry hX' hN
  have ne := (mem_Ico.mp hN).1
  have big := lo_ge hh (x M)
  refine ⟨N,by omega,hP,?_,?_⟩
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ lt).trans (Nat.mul_div_le _ _)
  · calc
      a*M ≤ l*U*(x M+1) := (Nat.lt_mul_div_succ (a*M) z).le
      _ = U*(l*(x M+1)) := by ring
      _ ≤ U*(u*N) := Nat.mul_le_mul_left _ ge
      _ = u*(U*N) := by ring

theorem via11 {r : ℕ} (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (p : Pass (11*2^r) b δ μ β)
    (margin : 3*11+3*enlarged 11 μ β ρ*μ < 11*μ)
    (h : Cover (elevenSlopes m) elevenSpan b δ ρ 254) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have hcap := Scheme13GroupFiniteness.cap (G:=11) hm (by decide) hr
  have a := recurrent_supply (by decide) (Scheme13GroupFiniteness.size hm (by decide))
    (fun z => (eleven m).slope_pos z.1 z.2) (eleven m).slope_injective
    hd hb hc hu hv hμ hβ hρ (by decide) hcap (by rw [hm]; exact p) h
  rw [window_eq] at a
  have sam := sampling (a:=1000) (l:=1010) (u:=1014) (by decide) (by decide)
    (eleven m).scale_pos (by decide) geometric11 a (BThreshold (3*(eleven m).U)+1)
  apply finite_of_eventual
  filter_upwards [sam] with M hM
  obtain ⟨N,ht,⟨w,hw,ctrl⟩,h1,h2⟩ := hM
  have mom := moment_surplus_of_controlled (d:=3) (by decide) hμ
    (by push_cast; exact margin) ctrl
  exact (eleven m).not_exceptionalMax_of_moments ht hw mom (by omega) h2

theorem via26 {r : ℕ} (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (p : Pass (26*2^r) b δ μ β)
    (margin : 7*26+7*enlarged 26 μ β ρ*μ < 26*μ)
    (h : Cover (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample b δ ρ 2503) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have hcap := Scheme13GroupFiniteness.cap (G:=26) hm (by decide) hr
  have a := recurrent_supply (by decide) (Scheme13GroupFiniteness.size hm (by decide))
    (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _)
    hd hb hc hu hv hμ hβ hρ (by decide) hcap (by rw [hm]; exact p) h
  let F := Scheme11TwentySix.array m
  have sam := sampling (a:=10000) (l:=10004) (u:=10008) (by decide) (by decide)
    F.scale_pos (by decide) geometric26 a (10000*F.D+BThreshold (2*F.U)+1)
  apply finite_of_eventual
  filter_upwards [sam] with M hM
  obtain ⟨N,ht,⟨w,hw,ctrl⟩,h1,h2⟩ := hM
  have mom := moment_surplus_of_controlled (d:=7) (by decide) hμ
    (by push_cast; exact margin) ctrl
  exact not_exceptionalMax_of_grouped_moments F (N:=N) (by decide) (by decide)
    (by decide) (by omega) (by omega) hw mom h1 h2

theorem finite_eleven_of_cover
    (h : Cover (elevenSlopes (2^100388495)) elevenSpan
      (5457899014/10000000000) (70167224/1000000000000) (1/5000) 254) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine via11 (r:=100388495) (μ:=4882516165807/1000000000)
    (β:=366441372984118/100000000000000) rfl (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [enlarged]) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_twenty_six_of_cover
    (h : Cover (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (5422799621/10000000000) (804112866/1000000000000) (1/500) 2503) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine via26 (r:=1783596) (μ:=994119828869/1000000000)
    (β:=368813186560268/100000000000000) rfl (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [enlarged]) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_eleven_midpoint_of_cover
    (h : Cover (elevenSlopes (2^100388495)) elevenSpan
      (109157980279197/200000000000000) (15156120281083/216000000000000000) (1/10000) 254) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine via11 (r:=100388495) (μ:=4882516132653/1000000000)
    (β:=366441372986814/100000000000000) rfl (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [enlarged]) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_twenty_six_midpoint_of_cover
    (h : Cover (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (135569990521589/250000000000000) (1042130274595957/1296000000000000000) (1/500) 2503) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine via26 (r:=1783596) (μ:=994119829117/1000000000)
    (β:=368813186569547/100000000000000) rfl (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [enlarged]) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_eleven_of_cesaro
    (h : Cesaro (elevenSlopes (2^100388495)) elevenSpan
      (5457899014/10000000000) (70167224/1000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply finite_eleven_of_cover
  apply cover_of_average (by decide)
  refine average_of_cesaro (μ:=4882516165807/1000000000)
    (β:=366441372984118/100000000000000)
    (cap_positive (by decide) (by norm_num [dyadicFloor])) ?_
    (by norm_num) (by decide) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_twenty_six_of_cesaro
    (h : Cesaro (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (5422799621/10000000000) (804112866/1000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply finite_twenty_six_of_cover
  apply cover_of_average (by decide)
  refine average_of_cesaro (μ:=994119828869/1000000000)
    (β:=368813186560268/100000000000000)
    (cap_positive (by decide) (by norm_num [dyadicFloor])) ?_
    (by norm_num) (by decide) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_eleven_midpoint_of_cesaro
    (h : Cesaro (elevenSlopes (2^100388495)) elevenSpan
      (109157980279197/200000000000000) (15156120281083/216000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply finite_eleven_midpoint_of_cover
  apply cover_of_average (by decide)
  refine average_of_cesaro (μ:=4882516132653/1000000000)
    (β:=366441372986814/100000000000000)
    (cap_positive (by decide) (by norm_num [dyadicFloor])) ?_
    (by norm_num) (by decide) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_twenty_six_midpoint_of_cesaro
    (h : Cesaro (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (135569990521589/250000000000000) (1042130274595957/1296000000000000000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  apply finite_twenty_six_midpoint_of_cover
  apply cover_of_average (by decide)
  refine average_of_cesaro (μ:=994119829117/1000000000)
    (β:=368813186569547/100000000000000)
    (cap_positive (by decide) (by norm_num [dyadicFloor])) ?_
    (by norm_num) (by decide) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]


end
end Erdos287.Scheme13Average
