import Erdos287.SharedBasic
import Mathlib.NumberTheory.Bertrand

namespace Erdos287.Scheme2

open Finset

/-- Lower endpoints of consecutive denominators. -/
def unitStepFinset (A : Finset ℕ) : Finset ℕ := A.filter (fun m => m + 1 ∈ A)

def unitSteps (A : Finset ℕ) : ℕ := (unitStepFinset A).card

/-- Unit gaps counted by their lower endpoint, with an inclusive threshold. -/
def stepsAbove (A : Finset ℕ) (T : ℕ) := (unitStepFinset A).filter (T ≤ ·)

theorem five_mul_min_le_two_mul_max
    {A : Finset ℕ} (hA : IsExceptionalSet A) (hM : 200 ≤ A.max' hA.nonempty) :
    5 * A.min' hA.nonempty ≤ 2 * A.max' hA.nonempty := by
  let M := A.max' hA.nonempty
  change 200 ≤ M at hM
  change _ ≤ 2 * M
  by_contra! bad
  let a := 2*M/5
  let b := M/2
  let c := 5*M/8
  let d := 4*M/5
  have ha : 0 < a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hbc : b ≤ c := by dsimp [b,c]; omega
  have hcd : c ≤ d := by dsimp [c,d]; omega
  have hdM : d ≤ M := by dsimp [d]; omega
  have one : 1 ≤ ∑ m ∈ Ioc a M, (1:ℚ)/m := by
    nth_rw 1 [← hA.sum_inv_eq_one]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      have hlo := A.min'_le _ hm
      exact mem_Ioc.mpr ⟨by dsimp [a]; omega, A.le_max' _ hm⟩
    · intros; positivity
  rw [← sum_Ioc_consecutive (fun m => (1:ℚ)/m) (hab.trans (hbc.trans hcd)) hdM,
    ← sum_Ioc_consecutive _ (hab.trans hbc) hcd, ← sum_Ioc_consecutive _ hab hbc] at one
  have ab := harmonic_block_bound (p:=100) (q:=127) ha hab (by decide) (by decide)
    (by dsimp [a,b]; omega)
  have bc := harmonic_block_bound (p:=100) (q:=127) (ha.trans_le hab) hbc (by decide) (by decide)
    (by dsimp [b,c]; omega)
  have cd := harmonic_block_bound (p:=100) (q:=130) (ha.trans_le (hab.trans hbc)) hcd
    (by decide) (by decide) (by dsimp [c,d]; omega)
  have de := harmonic_block_bound (p:=100) (q:=127) (ha.trans_le (hab.trans (hbc.trans hcd)))
    hdM (by decide) (by decide) (by dsimp [d]; omega)
  norm_num at ab bc cd de one
  linarith only [ab,bc,cd,de,one]

theorem mem_iff_parity_of_no_unit_step
    {A : Finset ℕ} (hA : IsExceptionalSet A)
    {a b : ℕ} (ha : A.min' hA.nonempty ≤ a) (hb : b ≤ A.max' hA.nonempty)
    (hno : ∀ m : ℕ, a ≤ m → m < b → ¬ (m ∈ A ∧ m + 1 ∈ A))
    {x : ℕ} (hx1 : a ≤ x) (hx2 : x ≤ b) :
    (x ∈ A) ↔ (Even (x - a) ↔ a ∈ A) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx1
  simp only [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have hkb : a + k < b := by omega
    have cover := hA.gap_le_two (a+k) (by omega) (by omega)
    have exclude := hno (a+k) (by omega) hkb
    have prev := ih (by omega) (by omega)
    rw [Nat.even_add_one]
    change a+k+1 ∈ A ↔ _
    tauto

theorem exists_unit_step_of_two_scale_primes
    {A : Finset ℕ} (hA : IsExceptionalSet A) (hM : 200 ≤ A.max' hA.nonempty)
    {u v : ℕ} (huv : u ≤ v) (hu : A.max' hA.nonempty < 5 * u) (hv : 2 * v ≤ A.max' hA.nonempty)
    (hp1 : ∃ p, Nat.Prime p ∧ u ≤ p ∧ p ≤ v)
    (hp2 : ∃ q, Nat.Prime q ∧ 2 * u ≤ q ∧ q ≤ 2 * v) :
    ∃ m ∈ unitStepFinset A, 2 * u ≤ m ∧ m < 2 * v := by
  obtain ⟨width,rfl⟩ := Nat.exists_eq_add_of_le huv
  by_contra none
  have no (m : ℕ) (lo : 2*u ≤ m) (hi : m < 2*(u+width)) : ¬ (m ∈ A ∧ m+1 ∈ A) :=
    fun pair => none ⟨m,mem_filter.mpr pair,lo,hi⟩
  have hmin := five_mul_min_le_two_mul_max hA hM
  have start : A.min' hA.nonempty ≤ 2*u := by omega
  obtain ⟨p,hp,up,pv⟩ := hp1
  obtain ⟨q,hq,uq,qv⟩ := hp2
  by_cases evenClass : 2*u ∈ A
  · have ev : Even (2*p-2*u) := ⟨p-u, by omega⟩
    have mem := (mem_iff_parity_of_no_unit_step hA start hv no (by omega : 2*u ≤ 2*p)
      (by omega)).mpr (iff_of_true ev evenClass)
    have B : BThreshold 4 = 25 := by decide
    exact prime_multiple_excluded hA (C:=4) hp (by decide) (by omega) (by omega)
      (2*p) mem (dvd_mul_left _ _)
  · have oddq := hq.odd_of_ne_two (by omega)
    have neg : ¬ Even (q-2*u) := by
      rintro ⟨t,ht⟩
      obtain ⟨s,hs⟩ := oddq
      omega
    have mem := (mem_iff_parity_of_no_unit_step hA start hv no uq qv).mpr
      (iff_of_false neg evenClass)
    have B : BThreshold 2 = 3 := by decide
    exact prime_multiple_excluded hA (C:=2) hq (by decide) (by omega) (by omega) q mem dvd_rfl

theorem high_step_pos_of_max_ge_200
    {A : Finset ℕ} (hA : IsExceptionalSet A) (hM : 200 ≤ A.max' hA.nonempty) :
    1 ≤ (stepsAbove A (2*(A.max' hA.nonempty/5+1))).card := by
  let u := A.max' hA.nonempty/5+1
  obtain ⟨p,hp,p₁,p₂⟩ := Nat.exists_prime_lt_and_le_two_mul u (by omega)
  obtain ⟨q,hq,q₁,q₂⟩ := Nat.exists_prime_lt_and_le_two_mul (2*u) (by dsimp [u]; omega)
  obtain ⟨m,hm,lo,_⟩ := exists_unit_step_of_two_scale_primes hA hM (u:=u) (v:=2*u)
    (by omega) (by dsimp [u]; omega) (by dsimp [u]; omega)
    ⟨p,hp,p₁.le,p₂⟩ ⟨q,hq,q₁.le,q₂⟩
  exact card_pos.mpr ⟨m,mem_filter.mpr ⟨hm,lo⟩⟩

theorem unitSteps_pos_of_max_ge_200
    {A : Finset ℕ} (hA : IsExceptionalSet A) (hM : 200 ≤ A.max' hA.nonempty) :
    1 ≤ unitSteps A :=
  (high_step_pos_of_max_ge_200 hA hM).trans (card_le_card (filter_subset _ _))

/-- Each selected block supplies a different step, since the intervals of possible
lower endpoints are half open. -/
private theorem pack {target s : Finset ℕ} {u : ℕ → ℕ}
    (ordered : ∀ i ∈ s, ∀ j ∈ s, i < j → u (i+1) ≤ u j)
    (each : ∀ i ∈ s, ∃ m ∈ target, 2*u i ≤ m ∧ m < 2*u (i+1)) :
    s.card ≤ target.card := by
  classical
  let f i := if hi : i ∈ s then (each i hi).choose else 0
  have spec i (hi : i ∈ s) :
      f i ∈ target ∧ 2*u i ≤ f i ∧ f i < 2*u (i+1) := by
    simpa [f,hi] using (each i hi).choose_spec
  apply card_le_card_of_injOn f (fun i hi => (spec i hi).1)
  intro i hi j hj eq
  have si := spec i hi
  have sj := spec j hj
  rcases lt_trichotomy i j with h|h|h
  · have := ordered i hi j hj h
    omega
  · exact h
  · have := ordered j hj i hi h
    omega

theorem unitSteps_ge_of_chain
    {A : Finset ℕ} (hA : IsExceptionalSet A) (hM : 200 ≤ A.max' hA.nonempty)
    {r : ℕ} (u : ℕ → ℕ) (hmono : StrictMonoOn u (Set.Iic r))
    (hu0 : A.max' hA.nonempty < 5 * u 0) (hur : 2 * u r ≤ A.max' hA.nonempty)
    (hp1 : ∀ i < r, ∃ p, Nat.Prime p ∧ u i ≤ p ∧ p ≤ u (i + 1))
    (hp2 : ∀ i < r, ∃ q, Nat.Prime q ∧ 2 * u i ≤ q ∧ q ≤ 2 * u (i + 1)) :
    r ≤ unitSteps A := by
  have mo := hmono.monotoneOn
  rw [← card_range r]
  apply pack (u:=u)
  · intro i hi j hj hij
    simp only [mem_range] at hi hj
    exact mo (by exact Nat.succ_le_of_lt hi) (by exact hj.le) hij
  · intro i hi
    simp only [mem_range] at hi
    have is : i+1 ≤ r := by omega
    have h0 := mo (a:=0) (b:=i) (by exact Nat.zero_le r) (by exact hi.le) (Nat.zero_le i)
    have hend := mo (a:=i+1) (b:=r) (by exact is) (by exact Nat.le_refl r) is
    exact exists_unit_step_of_two_scale_primes hA hM
      (mo (by exact hi.le) (by exact is) (Nat.le_succ i)) (by omega) (by omega)
      (hp1 i hi) (hp2 i hi)

/-- The next prime after each starting point is at distance at most its
ceiling quotient by (L). All comparisons use natural numbers. -/
def UniformShortIntervalPrimes (M L : ℕ) : Prop :=
  1 ≤ L ∧ ∀ x : ℕ, M / 5 ≤ x → x ≤ M →
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ L * (p - x) ≤ x + L - 1

private theorem uniform_parameter_bound {M L : ℕ} (hM : 200 ≤ M)
    (h : UniformShortIntervalPrimes M L) : 13*L ≤ M := by
  let t := M/30+1
  let x := 6*t+1
  have hl : M/5 ≤ x := by dsimp [x,t]; omega
  have hh : x ≤ M := by dsimp [x,t]; omega
  obtain ⟨p,hp,xp,bd⟩ := h.2 x hl hh
  have big : 4 ≤ p-x := by
    by_contra! small
    have ev := hp.odd_of_ne_two (by dsimp [x,t] at xp; omega)
    obtain ⟨v,hv⟩ := ev
    have eq : p = 6*t+3 := by dsimp [x] at *; omega
    have three : 3 ∣ p := ⟨2*t+1,by omega⟩
    rcases (Nat.dvd_prime hp).mp three with ha|ha <;> dsimp [x,t] at * <;> omega
  have m := Nat.mul_le_mul_left L big
  have smallx : x ≤ M/5+7 := by dsimp [x,t]; omega
  omega

private theorem supply_on_block {M L u d : ℕ} (h : UniformShortIntervalPrimes M L)
    (lo : M/5 ≤ u) (hi : u ≤ M) (size : u ≤ L*d) :
    ∃ p, Nat.Prime p ∧ u ≤ p ∧ p ≤ u+d := by
  obtain ⟨p,hp,up,bound⟩ := h.2 u lo hi
  have lp := h.1
  refine ⟨p,hp,up.le,?_⟩
  by_contra! far
  have small : d+1 ≤ p-u := by omega
  have mul := Nat.mul_le_mul_left L small
  rw [Nat.mul_succ] at mul
  omega

/-- Use two mesh sizes: the lower blocks end below (7M/20), so fewer
integers are lost to rounding than with the mesh for the top of the range. -/
theorem unitSteps_ge_of_uniform_short_primes
    {A : Finset ℕ} (hA : IsExceptionalSet A) (hM : 200 ≤ A.max' hA.nonempty)
    {L : ℕ} (hLM : 2*L ≤ A.max' hA.nonempty)
    (hDusart : UniformShortIntervalPrimes (A.max' hA.nonempty) L) :
    (3*L)/5-2 ≤ unitSteps A := by
  let M := A.max' hA.nonempty
  change 200 ≤ M at hM
  change UniformShortIntervalPrimes M L at hDusart
  have lp := hDusart.1
  have bound := uniform_parameter_bound hM hDusart
  by_cases small : L ≤ 4
  · have : (3*L)/5-2 = 0 := by omega
    simp [this]
  let a := 7*L/20-1
  let b := L/4
  let base := M/5+1
  let d := 7*M/(20*L)+1
  let e := M/(2*L)+1
  have dp : 0 < d := Nat.zero_lt_succ _
  have ep : 1 < e := by
    have : 1 ≤ M/(2*L) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hLM)
    dsimp [e]; omega
  have ac : 20*(a+1) ≤ 7*L := by dsimp [a]; omega
  have bc : 4*b ≤ L := by dsimp [b]; omega
  have dupper : 20*L*d ≤ 7*M+20*L := by
    dsimp [d]; rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  have eupper : 2*L*e ≤ M+2*L := by
    dsimp [e]; rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  have dlarge : 7*M < 20*L*d := Nat.lt_mul_div_succ _ (by omega)
  have elarge : M < 2*L*e := Nat.lt_mul_div_succ _ (by omega)
  have ad : 400*((a+1)*d) ≤ 49*M+140*L := by
    apply Nat.le_of_mul_le_mul_left (c:=L)
    · nlinarith only [Nat.mul_le_mul ac dupper]
    · omega
  have be : 8*(b*e) ≤ M+2*L := by
    apply Nat.le_of_mul_le_mul_left (c:=L)
    · nlinarith only [Nat.mul_le_mul bc eupper]
    · omega
  have mid : 20*(base+a*d) ≤ 7*M := by
    rw [Nat.add_mul] at ad
    simp only [one_mul] at ad
    dsimp [base]; omega
  have top : 2*(base+a*d+b*e) ≤ M := by omega
  let u (i : ℕ) := base + min i a*d + (i-a)*e
  have first (i : ℕ) (hi : i < a) : u (i+1) = u i+d := by
    simp [u,min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi),
      Nat.sub_eq_zero_of_le hi.le,Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hi),Nat.succ_mul]
    omega
  have last (i : ℕ) (hi : a ≤ i) : u (i+1) = u i+e := by
    have sub : i+1-a = (i-a)+1 := by omega
    simp only [u,min_eq_right hi,min_eq_right (hi.trans (Nat.le_succ _)),sub,Nat.succ_mul]
    omega
  have mono : StrictMono u := strictMono_nat_of_lt_succ (fun i => by
    rcases lt_or_ge i a with hi|hi
    · rw [first i hi]; omega
    · rw [last i hi]; omega)
  have init : u 0 = base := by simp [u]
  have middle : u a = base+a*d := by simp [u]
  have endpt : u (a+b) = base+a*d+b*e := by simp [u]
  have covered (i : ℕ) (hi : i < a+b) :
      (∃ p, Nat.Prime p ∧ u i ≤ p ∧ p ≤ u (i+1)) ∧
      (∃ q, Nat.Prime q ∧ 2*u i ≤ q ∧ q ≤ 2*u (i+1)) := by
    have ilow := mono.monotone (Nat.zero_le i)
    rw [init] at ilow
    have imax := mono.monotone hi.le
    rw [endpt] at imax
    have lo : M/5 ≤ u i := by dsimp [base] at ilow; omega
    have hiM : 2*u i ≤ M := by omega
    have pair (w : ℕ) (step : u (i+1) = u i+w) (wsize : u i ≤ L*w) :
        (∃ p, Nat.Prime p ∧ u i ≤ p ∧ p ≤ u (i+1)) ∧
        (∃ q, Nat.Prime q ∧ 2*u i ≤ q ∧ q ≤ 2*u (i+1)) := by
      rw [step,show 2*(u i+w) = 2*u i+2*w by omega]
      exact ⟨supply_on_block hDusart lo (by omega) wsize,
        supply_on_block (d:=2*w) hDusart (by omega) hiM (by nlinarith only [wsize])⟩
    rcases lt_or_ge i a with h|h
    · have hm := mono.monotone h.le
      rw [middle] at hm
      exact pair d (first i h) (by nlinarith only [hm,mid,dlarge])
    · exact pair e (last i h) (by nlinarith only [hiM,elarge])
  have count := unitSteps_ge_of_chain hA hM (r:=a+b) u (mono.strictMonoOn _)
    (by rw [init]; change M < 5*(M/5+1); omega) (by rwa [endpt])
    (fun i hi => (covered i hi).1) (fun i hi => (covered i hi).2)
  exact le_trans (by dsimp [a,b]; omega) count

theorem no_solution_with_bounded_unitSteps
    (hPeng : ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, 2*10^200 < A.max' h.nonempty)
    (hDusart200 : ∀ M : ℕ, 2*10^200 < M → UniformShortIntervalPrimes M (459^3)) :
    ¬ ∃ A : Finset ℕ, IsExceptionalSet A ∧ unitSteps A ≤ 58000000 := by
  rintro ⟨A,hA,small⟩
  have huge := hPeng A hA
  have h := unitSteps_ge_of_uniform_short_primes hA (by omega) (by norm_num; omega)
    (hDusart200 _ huge)
  norm_num at h
  omega

open scoped Classical in
def AlmostAllShortIntervalPrimes (M δ : ℕ) : Prop :=
  2 ≤ δ ∧
  ((Finset.Icc (M/5) M).filter (fun x =>
    ∀ p ∈ Finset.Ioc x (x+δ/2), ¬ Nat.Prime p)).card ≤ M/40

/-- Charge each failed block to distinct starting points of empty intervals. -/
private theorem charge {s t : Finset ℕ} {base stride width : ℕ} (hw : width ≤ stride)
    (maps : ∀ i ∈ s, ∀ j < width, base+i*stride+j ∈ t) :
    s.card*width ≤ t.card := by
  classical
  rw [← card_range width,← card_product]
  let f (x : ℕ × ℕ) := base+x.1*stride+x.2
  apply card_le_card_of_injOn f
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    exact maps i hi j (mem_range.mp hj)
  · rintro ⟨i,j⟩ h ⟨k,l⟩ h' eq
    have hj := mem_range.mp (mem_product.mp h).2
    have hl := mem_range.mp (mem_product.mp h').2
    change base+i*stride+j = base+k*stride+l at eq
    have neq (a b : ℕ) (ab : a < b) : a*stride+stride ≤ b*stride := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right stride (Nat.succ_le_of_lt ab)
    have ik : i=k := by
      rcases lt_trichotomy i k with lt|eq|gt
      · have := neq i k lt; omega
      · exact eq
      · have := neq k i gt; omega
    subst k
    have jl : j=l := by omega
    simp [jl]

theorem high_steps_ge_of_almost_all_short_primes
    {A : Finset ℕ} (hA : IsExceptionalSet A)
    {δ : ℕ} (hM : 1000 ≤ A.max' hA.nonempty) (hδ : 20*δ ≤ A.max' hA.nonempty)
    (hJia : AlmostAllShortIntervalPrimes (A.max' hA.nonempty) δ) :
    A.max' hA.nonempty/(5*δ) ≤
      (stepsAbove A (2*(A.max' hA.nonempty/5+1))).card := by
  classical
  let M := A.max' hA.nonempty
  change 1000 ≤ M at hM
  change 20*δ ≤ M at hδ
  change AlmostAllShortIntervalPrimes M δ at hJia
  change M/(5*δ) ≤ (stepsAbove A (2*(M/5+1))).card
  obtain ⟨dp,budget⟩ := hJia
  let base := M/5+1
  let u (i : ℕ) := base+i*δ
  let R := (M/2-base)/δ
  let empty := (Icc (M/5) M).filter (fun x => ∀ p ∈ Ioc x (x+δ/2), ¬ Nat.Prime p)
  change empty.card ≤ M/40 at budget
  let P (i : ℕ) := ∃ p, Nat.Prime p ∧ u i ≤ p ∧ p ≤ u (i+1)
  let Q (i : ℕ) := ∃ p, Nat.Prime p ∧ 2*u i ≤ p ∧ p ≤ 2*u (i+1)
  let bad₁ := (range R).filter (fun i => ¬ P i)
  let bad₂ := (range R).filter (fun i => ¬ Q i)
  let good := (range R).filter (fun i => P i ∧ Q i)
  have plus (i : ℕ) : u (i+1) = u i+δ := by simp [u,Nat.succ_mul,Nat.add_assoc]
  have start (i : ℕ) : M/5 < u i := by dsimp [u,base]; omega
  have rise : Monotone u := fun i j ij => Nat.add_le_add_left (Nat.mul_le_mul_right δ ij) _
  have avail : base ≤ M/2 := by dsimp [base]; omega
  have last : u R ≤ M/2 := by
    have h := Nat.div_mul_le_self (M/2-base) δ
    change base+((M/2-base)/δ)*δ ≤ M/2
    omega
  have room (i : ℕ) (hi : i < R) : 2*u (i+1) ≤ M := by
    have : u (i+1) ≤ u R := rise (Nat.succ_le_of_lt hi)
    omega
  have charge₁ : bad₁.card*((δ+1)/2) ≤ empty.card := by
    apply charge (base:=base) (stride:=δ) (by omega)
    intro i hi j hj
    obtain ⟨hir,fail⟩ := mem_filter.mp hi
    have hr := room i (mem_range.mp hir)
    have hb := start i
    change u i+j ∈ empty
    rw [plus] at hr
    simp only [empty,mem_filter,mem_Icc]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    intro p hp prime
    obtain ⟨pl,pu⟩ := mem_Ioc.mp hp
    exact fail ⟨p,prime,by omega,by rw [plus]; omega⟩
  have charge₂ : bad₂.card*δ ≤ empty.card := by
    apply charge (base:=2*base) (stride:=2*δ) (by omega)
    intro i hi j hj
    obtain ⟨hir,fail⟩ := mem_filter.mp hi
    have hr := room i (mem_range.mp hir)
    have hb := start i
    have eq : 2*base+i*(2*δ)+j = 2*u i+j := by dsimp [u]; ring
    rw [eq]
    rw [plus] at hr
    simp only [empty,mem_filter,mem_Icc]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    intro p hp prime
    obtain ⟨pl,pu⟩ := mem_Ioc.mp hp
    exact fail ⟨p,prime,by omega,by rw [plus]; omega⟩
  have packs : good.card ≤ (stepsAbove A (2*(M/5+1))).card := by
    apply pack (u:=u)
    · intro i _ j _ h; exact rise (Nat.succ_le_of_lt h)
    · intro i hi
      obtain ⟨hir,p,q⟩ := mem_filter.mp hi
      have low := start i
      obtain ⟨m,hm,hlo,hhi⟩ := exists_unit_step_of_two_scale_primes hA (by omega)
        (rise (Nat.le_succ i)) (by change M < 5*u i; omega) (room i (mem_range.mp hir)) p q
      exact ⟨m,mem_filter.mpr ⟨hm,by omega⟩,hlo,hhi⟩
  have cover : range R ⊆ good ∪ (bad₁ ∪ bad₂) := by
    intro i hi
    by_cases p : P i
    · by_cases q : Q i
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,p,q⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,q⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,p⟩))
  have total : R ≤ good.card+bad₁.card+bad₂.card := by
    have h := card_le_card cover
    rw [card_range] at h
    have h1 := card_union_le good (bad₁ ∪ bad₂)
    have h2 := card_union_le bad₁ bad₂
    omega
  have bad1 : bad₁.card*δ ≤ 2*(M/40) := by
    have e : δ ≤ 2*((δ+1)/2) := by omega
    have le := Nat.mul_le_mul_left bad₁.card e
    nlinarith only [le,charge₁,budget]
  have bad2 := charge₂.trans budget
  have bound := Nat.mul_le_mul_right δ total
  have upperR : M/2-base < (R+1)*δ := by
    simpa only [R,Nat.mul_comm] using Nat.lt_mul_div_succ (M/2-base) (by omega : 0 < δ)
  rw [Nat.succ_mul] at upperR
  simp only [Nat.add_mul] at bound
  have result : M/(5*δ) ≤ good.card := by
    by_contra! short
    have h := (Nat.le_div_iff_mul_le (by positivity : 0 < 5*δ)).mp
      (Nat.succ_le_of_lt short)
    have eq : (good.card+1)*(5*δ) = 5*(good.card*δ)+5*δ := by ring
    rw [eq] at h
    dsimp [base] at upperR
    omega
  exact result.trans packs

theorem unitSteps_ge_of_almost_all_short_primes
    {A : Finset ℕ} (hA : IsExceptionalSet A)
    {δ : ℕ} (hM : 1000 ≤ A.max' hA.nonempty) (hδ : 20*δ ≤ A.max' hA.nonempty)
    (hJia : AlmostAllShortIntervalPrimes (A.max' hA.nonempty) δ) :
    A.max' hA.nonempty/(5*δ) ≤ unitSteps A :=
  (high_steps_ge_of_almost_all_short_primes hA hM hδ hJia).trans
    (card_le_card (filter_subset _ _))

end Erdos287.Scheme2
