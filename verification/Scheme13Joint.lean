import Erdos287.Scheme13GroupFiniteness
import Erdos287.Scheme13SignedRows

/-! The signed errors need only satisfy one upper bound, summed across
groups. The orientation may be chosen separately for each pair and
each (presieve cutoff, sample size). No subcritical terms are assumed. -/
namespace Erdos287.Scheme13Joint
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer Scheme11Grouped Scheme11Box
open Scheme12DoubleBox Scheme13System Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments Scheme13Pair Scheme13PairModel Scheme12Transfer
open Scheme11GroupLimits Scheme13TrialAssembly Scheme13ScaledTest Scheme11Applications
open Scheme13Residual Scheme11MidpointApplication Scheme5 Scheme7 Scheme11Product
open Scheme13ContractedBridge Scheme13LowLimit Scheme13SignedLimit Scheme12AuxRows
open Scheme12AuxModel (Sites)
open scoped Classical
open private hits_eq pair_hits_eq from Erdos287.Scheme11GroupLimits
open private exclude_eleven from Erdos287.Scheme11MidpointApplication
noncomputable section
set_option maxHeartbeats 2500000
variable {G m k W d : ℕ} {I J C b δ μ β ρ : ℝ} {A : Fin G × Fin m → ℕ}
  {f : V (k+2) → ℝ} {s : Span}

/-- Only the signed high part, normalized by Nℓ^K/P. -/
def directed (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m) (s : Span)
    (b δ : ℝ) (f : V (k+2) → ℝ) (g : Fin G) (i j : Fin m) (x : Stage) : ℝ :=
  if h : i ≠ j then
    strip true s ((A ∘ e) ∘ markedOrder e g h) (modulusSeed A) b δ f x /
      base (k+2) (modulusSeed A) x
  else 0

def both (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m) (s : Span)
    (b δ : ℝ) (f : V (k+2) → ℝ) (g : Fin G) (i j : Fin m) (x : Stage) :=
  min (directed A e s b δ f g i j x) (directed A e s b δ f g j i x)

def joint (A : Fin G × Fin m → ℕ) (e : Fin (k+2) ≃ Fin G × Fin m) (s : Span)
    (b δ : ℝ) (f : V (k+2) → ℝ) (x : Stage) :=
  ∑ g, ∑ i, ∑ j, both A e s b δ f g i j x

/-- One upper bound with positive allowance ρ relative to the reference
mass. Cofinal choices are needed only for smoothing and the presieve. -/
def Budget (A : Fin G × Fin m → ℕ) (s : Span) (b δ ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (hk : G*m = k+2), ∃ᶠ n in atTop, ∃ᶠ D in atTop, ∀ᶠ N in atTop,
    joint A (indexing hk) s b δ (scaledTest (k+2) δ n) (D,N) ≤
      ρ * (frac s * smoothValue (k+2) δ 0 n)

theorem upper_of_le {u : Stage → ℝ} {v v' : ℝ} (h : Upper u v) (hv : v ≤ v') :
    Upper u v' := by
  obtain ⟨g,t,a⟩ := h
  have e := t.add_const (v'-v)
  rw [show v+(v'-v)=v' by ring] at e
  exact ⟨_,e,a.mono fun x hx => by linarith⟩

theorem upper_of_min {u a b : Stage → ℝ} {v : ℝ}
    (ha : Upper (fun x => u x - a x) v) (hb : Upper (fun x => u x - b x) v) :
    Upper (fun x => u x - min (a x) (b x)) v := by
  obtain ⟨g,t,h⟩ := ha
  obtain ⟨g',t',h'⟩ := hb
  have e := t.max t'
  rw [max_self] at e
  refine ⟨_,e,?_⟩
  filter_upwards [h,h'] with x hx hy
  rcases min_choice (a x) (b x) with z|z
  · rw [z]; exact hx.trans (le_max_left ..)
  · rw [z]; exact hy.trans (le_max_right ..)

theorem upper_sum {ι : Type*} [Fintype ι] {v : ℝ}
    (u : ι → Stage → ℝ) (h : ∀ i, Upper (u i) v) :
    Upper (fun x => ∑ i, u i x) ((Fintype.card ι:ℝ)*v) := by
  unfold Upper at h
  choose g t a using h
  have e := tendsto_finsetSum (univ : Finset ι) (fun i _ => t i)
  simp only [sum_const,card_univ,nsmul_eq_mul] at e
  exact ⟨_,e,(eventually_all.mpr a).mono fun x hx => sum_le_sum fun i _ => hx i⟩

theorem with_error {A : Fin (k+2) → ℕ}
    (hw : 0 < W) (sys : ∀ D, System A (preMod W D))
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1)
    (s : Span) (e : Sites (Fin k) ≃ Fin (k+2)) :
    Upper (fun x => second s W δ A f (e none) (e (some none)) x -
      strip true s (A ∘ e) W b δ f x / base (k+2) W x)
        (frac s * (2/b*mean (paired f))) := by
  have sy := fun D => system_comp (sys D) e
  obtain ⟨g,lim,hg⟩ := Scheme13SignedLimit.limit hw sy t hd hb hc hu
  have loLim := low_limit sy t hd (by linarith) b s
  have h := ((factor_limit s W ((sys 0).slope (e none))).mul lim).add loLim
  rw [add_zero] at h
  refine ⟨_,h,?_⟩
  filter_upwards [majorant sys t hd hb hc hu s e,hg,nTop.eventually (ordered s),
    (mainLogTop W).eventually (eventually_gt_atTop 0),base_pos (k+2) W] with x h₁ h₂ hx hl hp
  apply sub_le_iff_le_add.mpr
  apply h₁.trans
  rw [add_div,add_div]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have hh := factor_nonneg (a:=A (e none)) (P:=sieve W x) hx
  have h₃ := (div_le_iff₀ (pow_pos hl _)).mp h₂
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hh) hp.le).trans_eq ?_
  unfold factor base
  rw [show k+3=k+2+1 by rfl,pow_succ (mainLog W x) (k+2),div_div_eq_mul_div]
  field_simp

def pairCount (A : Fin G × Fin m → ℕ) (s : Span) (w : Stage → ℕ → ℝ) (B : Stage → ℝ)
    (g : Fin G) (i j : Fin m) (x : Stage) : ℝ :=
  if i = j then 0 else
    (∑ n ∈ win s x.2, w x n * (hit A n g i:ℝ) * hit A n g j) / B x

theorem oriented (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1)
    (hi : 0 < I) (hβ : 0 ≤ β) (cost : 2/b*(I*mean (paired f)) < β*J^2)
    (g : Fin G) (i j : Fin m) :
    Upper (fun x =>
      pairCount A s (wgt (modulusSeed A) δ (A ∘ e) f) (base (k+2) (modulusSeed A)) g i j x -
        directed A e s b δ f g i j x) (frac s * (β*J^2 / I)) := by
  by_cases ne : i = j
  · refine ⟨_,tendsto_const_nhds,Eventually.of_forall fun x => ?_⟩
    have := frac_pos s
    simp only [pairCount,directed,ne,if_true,ne_eq,not_true_eq_false,dif_neg,not_false_eq_true,sub_zero]
    positivity
  obtain ⟨u,v⟩ : markedOrder e g ne none = e.symm (g,i) ∧
      markedOrder e g ne (some none) = e.symm (g,j) :=
    Classical.choose_spec (mark (e.symm.injective.ne (show (g,i) ≠ (g,j) by simp [ne])))
  have h := with_error (Nat.factorial_pos _) (fun D => system_comp (system hpos hinj D) e)
    t hd hb hc hu s (markedOrder e g ne)
  rw [u,v] at h
  simp only [pairCount,if_neg ne,directed,dif_pos ne,hit_eq A e]
  apply upper_of_le h
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hi).mpr (by linarith)) (frac_pos s).le

theorem reversed (A : Fin G × Fin m → ℕ) (s : Span) (w : Stage → ℕ → ℝ) (B : Stage → ℝ)
    (g : Fin G) (i j : Fin m) (x : Stage) :
    pairCount A s w B g j i x = pairCount A s w B g i j x := by
  by_cases ne : i = j
  · subst i; rfl
  simp only [pairCount,if_neg ne,if_neg (Ne.symm ne)]
  congr 1
  exact sum_congr rfl fun n _ => by ring

def mOne (A : Fin G × Fin m → ℕ) (s : Span) (w : Stage → ℕ → ℝ) (B : Stage → ℝ)
    (x : Stage) :=
  (∑ n ∈ win s x.2, w x n * ((∑ g, count A n g:ℕ):ℝ)) / B x

def mTwo (A : Fin G × Fin m → ℕ) (s : Span) (w : Stage → ℕ → ℝ) (B : Stage → ℝ)
    (x : Stage) :=
  (∑ n ∈ win s x.2, w x n * ((∑ g, count A n g * (count A n g - 1):ℕ):ℝ)) / B x

theorem sum_two (A : Fin G × Fin m → ℕ) (s : Span) (w : Stage → ℕ → ℝ) (B : Stage → ℝ)
    (x : Stage) :
    mTwo A s w B x = ∑ g, ∑ i, ∑ j, pairCount A s w B g i j x := by
  unfold mTwo
  simp_rw [pair_hits_eq,Nat.cast_sum,Finset.mul_sum]
  rw [sum_comm (s:=win s x.2),sum_div]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm (s:=win s x.2),sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=win s x.2),sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [pairCount,h]
  · simp only [pairCount,if_neg h,Nat.cast_mul,mul_assoc]

theorem sum_one (A : Fin G × Fin m → ℕ) (s : Span) (w : Stage → ℕ → ℝ) (B : Stage → ℝ)
    (x : Stage) :
    mOne A s w B x = ∑ g, ∑ i, (∑ n ∈ win s x.2, w x n * (hit A n g i:ℝ)) / B x := by
  unfold mOne
  simp_rw [hits_eq,Nat.cast_sum,Finset.mul_sum]
  rw [sum_comm (s:=win s x.2),sum_div]
  exact sum_congr rfl fun g _ => by rw [sum_comm (s:=win s x.2),sum_div]

theorem total_one (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hv : 2*δ < 1/2)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J) (s : Span) :
    Tendsto (mOne A s (wgt (modulusSeed A) δ (A ∘ e) f) (base (k+2) (modulusSeed A)))
      stages (𝓝 ((G:ℝ)*(m*(frac s * J)))) := by
  have hw : 0 < modulusSeed A := Nat.factorial_pos _
  have h (g : Fin G) (i : Fin m) :=
    single_convergence hw (fun D => system_comp (system hpos hinj D) e) t hd hv s (e.symm (g,i))
  have c := tendsto_finsetSum univ fun g _ => tendsto_finsetSum univ fun i _ => h g i
  simp only [hJ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at c
  exact c.congr fun x => by rw [sum_one]; simp_rw [hit_eq A e]

theorem total_two (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1)
    (hi : 0 < I) (hβ : 0 ≤ β) (cost : 2/b*(I*mean (paired f)) < β*J^2) (s : Span) :
    Upper (fun x =>
        mTwo A s (wgt (modulusSeed A) δ (A ∘ e) f) (base (k+2) (modulusSeed A)) x -
          joint A e s b δ f x) ((G:ℝ)*(m*(m*(frac s * (β*J^2/I))))) := by
  let w := wgt (modulusSeed A) δ (A ∘ e) f
  let B := base (k+2) (modulusSeed A)
  let u (g : Fin G) (i j : Fin m) (x : Stage) :=
    pairCount A s w B g i j x - both A e s b δ f g i j x
  have h (g : Fin G) (i j : Fin m) : Upper (u g i j) (frac s * (β*J^2/I)) := by
    have v := oriented (s:=s) e hpos hinj t hd hb hc hu hi hβ cost g j i
    simp_rw [reversed A s (wgt (modulusSeed A) δ (A ∘ e) f) (base (k+2) (modulusSeed A)) g i j] at v
    exact upper_of_min (oriented e hpos hinj t hd hb hc hu hi hβ cost g i j) v
  have hh := upper_sum _ (fun g => upper_sum _ (fun i => upper_sum _ (h g i)))
  simp only [Fintype.card_fin] at hh
  simp_rw [sum_two,joint,← sum_sub_distrib]
  exact hh


/-- Inflation of the grouped second moment constant for a fixed
positive error allowance measured in units of the reference mass. -/
def enlarged (G : ℕ) (μ β ρ : ℝ) := β + G * ρ / μ^2

theorem gap {r : ℝ} (hr : 0 < r) (hi : 0 < I) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hG : 0 < G) (lo : μ * I < ((G*m:ℕ):ℝ) * J) :
    G * (r*I) * (G*(m*(m*(r*(β*J^2/I)))) + ρ*(r*I)) <
      enlarged G μ β ρ * (G*(m*(r*J)))^2 := by
  have hl : μ * (r*I) < G*(m*(r*J)) := by
    push_cast at lo
    simpa [mul_assoc,mul_left_comm,mul_comm] using (mul_lt_mul_of_pos_left lo hr)
  have hs : μ^2*(r*I)^2 < (G*(m*(r*J)))^2 := by
    rw [← mul_pow]; exact pow_lt_pow_left₀ hl (by positivity) (by decide)
  have hy := mul_lt_mul_of_pos_left hs (by positivity : (0:ℝ) < G * ρ / μ^2)
  unfold enlarged
  calc
    _ = β * (G*(m*(r*J)))^2 + G*ρ/μ^2 * (μ^2*(r*I)^2) := by field_simp
    _ < _ := by rw [add_mul β]; exact add_lt_add_right hy _

theorem unscale {U : Finset ℕ} {w : ℕ → ℝ} {B : ℝ} (hp : 0 < B)
    (mass : 0 < (∑ n ∈ U, w n) / B)
    (first : μ * ((∑ n ∈ U, w n) / B) <
      (∑ n ∈ U, w n * ((∑ g, count A n g:ℕ):ℝ)) / B)
    (second : G * ((∑ n ∈ U, w n) / B) *
      ((∑ n ∈ U, w n * ((∑ g, count A n g * (count A n g - 1):ℕ):ℝ)) / B) <
      β * ((∑ n ∈ U, w n * ((∑ g, count A n g:ℕ):ℝ)) / B)^2) :
    ControlledMoments μ β U w (count A) := by
  rw [← mul_div_assoc] at first
  rw [← mul_div_assoc (G:ℝ),div_mul_div_comm,div_pow,← mul_div_assoc β,← pow_two B] at second
  exact ⟨(div_pos_iff_of_pos_right hp).mp mass,
    ((div_lt_div_iff_of_pos_right hp).mp first).le,
    ((div_lt_div_iff_of_pos_right (pow_pos hp 2)).mp second).le⟩

theorem controlled (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1)
    (hv : 2*δ < 1/2) (hμ : 0 < μ) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hG : 0 < G)
    (hI : mean (squareTest f) = I) (hi : 0 < I)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (lo : μ * I < ((G*m:ℕ):ℝ) * J)
    (cost : 2/b*(I*mean (paired f)) < β*J^2) (s : Span) :
    ∀ᶠ x in stages, joint A e s b δ f x ≤ ρ * (frac s * I) →
      ∃ w : ℕ → ℝ, (∀ n ∈ win s x.2, 0 ≤ w n) ∧
        ControlledMoments μ (enlarged G μ β ρ) (win s x.2) w (count A) := by
  let W := modulusSeed A
  let w := wgt W δ (A ∘ e) f
  let B := base (k+2) W
  have hw : 0 < W := Nat.factorial_pos _
  have hm := mass_convergence hw (fun D => system_comp (system hpos hinj D) e)
    t hd (by linarith) s
  rw [hI] at hm
  have h1 := total_one e hpos hinj t hd hv hJ s
  obtain ⟨u,h2,hup⟩ := total_two e hpos hinj t hd hb hc hu hi hβ cost s
  have hg := frac_pos s
  have h3 := ((hm.const_mul (G:ℝ)).mul (h2.add_const (ρ*(frac s*I)))).eventually_lt
    ((h1.pow 2).const_mul (enlarged G μ β ρ)) (gap hg hi hμ hρ hG lo)
  have h4 := (hm.const_mul μ).eventually_lt h1 (by
    push_cast at lo
    simpa [mul_assoc,mul_left_comm,mul_comm] using mul_lt_mul_of_pos_left lo hg)
  filter_upwards [base_pos (k+2) W,hm.eventually_const_lt (mul_pos hg hi),hup,h3,h4]
    with x hp hM hu₁ h₂ h₁
  intro h
  have hL : mTwo A s w B x ≤ u x + ρ*(frac s * I) :=
    (sub_le_iff_le_add.mp hu₁).trans (add_le_add le_rfl h)
  exact ⟨w x,fun _ _ => common_nonneg _ _ _ _ _,
    unscale hp hM h₁ (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hL
      (mul_nonneg (Nat.cast_nonneg _) hM.le)) h₂)⟩

theorem supply (size : 2 ≤ G*m) (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hG : 0 < G)
    (hcap : 0 < Scheme10Kernel.cap (G*m))
    (p : Pass (G*m) b δ μ β) (h : Budget A s b δ ρ) :
    ∀ᶠ N in atTop, ∃ w : ℕ → ℝ, (∀ n ∈ win s N, 0 ≤ w n) ∧
      ControlledMoments μ (enlarged G μ β ρ) (win s N) w (count A) := by
  obtain ⟨k,hk⟩ : ∃ k, G*m = k+2 := ⟨G*m-2,by omega⟩
  have hpass := smooth_pass hcap p
  rw [hk] at hpass hcap
  obtain ⟨n,high,h₁⟩ := ((h k hk).and_eventually hpass).exists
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
  filter_upwards [hctrl,hgood] with N hN hN'
  exact hN hN'

theorem finite11 {r : ℕ} (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (p : Pass (11*2^r) b δ μ β)
    (margin : 3*11+3*enlarged 11 μ β ρ*μ < 11*μ)
    (h : Budget (elevenSlopes m) elevenSpan b δ ρ) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have hcap := Scheme13GroupFiniteness.cap (G:=11) hm (by decide) hr
  have a := supply (Scheme13GroupFiniteness.size hm (by decide))
    (fun z => (eleven m).slope_pos z.1 z.2) (eleven m).slope_injective
    hd hb hc hu hv hμ hβ hρ (by decide) hcap (by rw [hm]; exact p) h
  rw [window_eq] at a
  have e : ∀ᶠ N in atTop, ∃ v : ℕ → ℝ, (∀ n ∈ elevenWindow N, 0 ≤ v n) ∧
      MomentSurplus 3 (elevenWindow N) v (eleven m).counts := by
    filter_upwards [a] with N hN
    obtain ⟨v,hv',v'⟩ := hN
    exact ⟨v,hv',moment_surplus_of_controlled (by decide) hμ (by push_cast; exact margin) v'⟩
  obtain ⟨N₀,hs⟩ := eventually_atTop.mp e
  have bound {M : ℕ} (hex : ExceptionalMax M) : M < M11 (eleven m) N₀ :=
    lt_of_not_ge (fun hM => exclude_eleven (eleven m) hs hM hex)
  constructor
  · exact (Set.finite_Iio (M11 (eleven m) N₀)).subset (fun _ ht => bound ht)
  · apply (Set.finite_Iio (M11 (eleven m) N₀)).subset
    rintro _ ⟨A,hA,rfl⟩
    have incl : A ⊆ Finset.Icc 1 (A.max' hA.nonempty) := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hA.two_le a ha), A.le_max' a ha⟩
    have hcard : A.card ≤ A.max' hA.nonempty := by simpa using Finset.card_le_card incl
    exact lt_of_le_of_lt hcard (bound ⟨A,hA,rfl⟩)

theorem finite26 {r : ℕ} (hm : m = 2^r) (hr : 2 ≤ dyadicFloor r)
    (hd : 0 < δ) (hb : 0 < b) (hc : δ ≤ b/3) (hu : b ≤ 1) (hv : 2*δ < 1/2)
    (hμ : 0 < μ) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (p : Pass (26*2^r) b δ μ β)
    (margin : 7*26+7*enlarged 26 μ β ρ*μ < 26*μ)
    (h : Budget (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample b δ ρ) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have hcap := Scheme13GroupFiniteness.cap (G:=26) hm (by decide) hr
  have a := supply (Scheme13GroupFiniteness.size hm (by decide))
    (Scheme11TwentySix.slopes_pos _) (Scheme11TwentySix.slopes_injective _)
    hd hb hc hu hv hμ hβ hρ (by decide) hcap (by rw [hm]; exact p) h
  obtain ⟨N₀,hs⟩ := eventually_atTop.mp a
  exact Scheme11TwentySix.finite_of_moments (m:=m) (N₀:=N₀) hμ margin hs

/-- Keep the dependence on G in log(G/14), using log t ≥ 1−1/t. -/
def logFloor (G r : ℕ) : ℝ := r*0.6931471803+(1-14/(G:ℝ))

theorem better_log {r : ℕ} (hg : 5 ≤ G) :
    logFloor G r ≤ log (Scheme10Kernel.width (G*2^r)) := by
  have gp : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G by omega)
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<14/G)
  rw [show (14:ℝ)/G=((G:ℝ)/14)⁻¹ by field_simp,log_inv] at h
  unfold logFloor Scheme10Kernel.width
  push_cast
  rw [show (G:ℝ)*2^r/14=G/14*2^r by ring,log_mul (by positivity) (by positivity),log_pow]
  rw [inv_div] at h
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) r)]

theorem strong_pass {r : ℕ} (hg : 5 ≤ G) (hl : 2 ≤ logFloor G r)
    (hd : 0 < δ) (hb : 0 < b) (hm : 0 < μ) (hβ : 0 < β)
    (h : μ < Scheme8.retention * (δ * (logFloor G r-11/10)))
    (u : 2/b < β*Scheme8.retention^2) : Pass (G*2^r) b δ μ β := by
  have hn : 1 ≤ (2:ℕ)^r := Nat.one_le_pow _ _ (by decide)
  have hK : 2 ≤ G*2^r := by nlinarith
  have hr : 0 < Scheme8.retention := by norm_num [Scheme8.retention]
  exact product_pass hK (hl.trans (better_log hg)) hd hb hm hβ
    (h.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (better_log hg) _) hd.le) hr.le)) u

theorem finite_eleven_of_joint
    (h : Budget (elevenSlopes (2^100388495)) elevenSpan
      (5457899014/10000000000) (70167224/1000000000000) (1/5000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine finite11 (r:=100388495) (μ:=4882516165807/1000000000)
    (β:=366441372984118/100000000000000) rfl (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [enlarged]) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_twenty_six_of_joint
    (h : Budget (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (5422799621/10000000000) (804112866/1000000000000) (1/500)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine finite26 (r:=1783596) (μ:=994119828869/1000000000)
    (β:=368813186560268/100000000000000) rfl (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [enlarged]) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_eleven_midpoint_of_joint
    (h : Budget (elevenSlopes (2^100388495)) elevenSpan
      (109157980279197/200000000000000) (15156120281083/216000000000000000) (1/10000)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine finite11 (r:=100388495) (μ:=4882516132653/1000000000)
    (β:=366441372986814/100000000000000) rfl (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [enlarged]) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

theorem finite_twenty_six_midpoint_of_joint
    (h : Budget (Scheme11TwentySix.slopes (2^1783596)) Scheme13FixedTrials.sample
      (135569990521589/250000000000000) (1042130274595957/1296000000000000000) (1/500)) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  refine finite26 (r:=1783596) (μ:=994119829117/1000000000)
    (β:=368813186569547/100000000000000) rfl (by norm_num [dyadicFloor])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [enlarged]) h
  apply strong_pass <;> norm_num [logFloor,Scheme8.retention]

/-- Vanishing separately for every ordered mark implies the new
one-sided bound at every positive tolerance. -/
theorem old_implies_budget (hcap : 0 < Scheme10Kernel.cap (G*m))
    (p : Pass (G*m) b δ μ β) (hρ : 0 < ρ) (h : onArray A s b δ) :
    Budget A s b δ ρ := by
  intro k hk
  have hp := smooth_pass hcap p
  rw [hk] at hp
  apply Eventually.frequently
  filter_upwards [h k hk,hp] with n hd hs
  let e := indexing hk
  let F := scaledTest (k+2) δ n
  have hl (g : Fin G) (i j : Fin m) :
      Tendsto (directed A e s b δ F g i j) stages (𝓝 0) := by
    by_cases ne : i ≠ j
    · unfold directed
      simp only [dif_pos ne]
      exact hd g i j ne
    · unfold directed
      simp only [dif_neg ne]
      exact tendsto_const_nhds
  have hh (g : Fin G) (i j : Fin m) :
      Tendsto (both A e s b δ F g i j) stages (𝓝 0) := by
    unfold both
    simpa only [min_self] using (hl g i j).min (hl g j i)
  have lt : Tendsto (joint A e s b δ F) stages (𝓝 0) := by
    unfold joint
    simpa only [sum_const_zero] using (tendsto_finsetSum univ fun g _ =>
      tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => hh g i j)
  exact (eventually_curry_iff.mp (lt.eventually_le_const
    (mul_pos hρ (mul_pos (frac_pos s) hs.2.2.2.2.2.1)))).frequently


end
end Erdos287.Scheme13Joint
