import Erdos287.Scheme13TrialAssembly

/-! Unconditional trials below level one half. The degenerate
zero-integral case is also covered by the literal totalized ratios. -/
namespace Erdos287.Scheme13FixedTrials
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer
open Scheme11Grouped Scheme11Box Scheme12AuxRows Scheme12PairCost Scheme12DoubleBox
open Scheme13System Scheme13BasicRows Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments
open Scheme13Pair Scheme12Transfer Scheme11GroupLimits
open Scheme13TrialAssembly Scheme13ScaledTest Scheme11Applications Scheme5
open scoped Classical
noncomputable section

variable {G m k : ℕ} {A : Fin G × Fin m → ℕ} {b δ : ℝ}

theorem room (s : Span) (D : ℕ) : ∀ᶠ N in atTop, lo s N+D+1 ≤ hi s N := by
  have h := (castTop.const_div_atTop ((D:ℝ)+2)).eventually_lt (span_limit s) (frac_pos s)
  filter_upwards [h,eventually_gt_atTop 0] with N he hn
  have hh := (div_lt_div_iff_of_pos_right (by positivity : 0 < (N:ℝ))).mp he
  unfold spanLen at hh
  exact_mod_cast (show (lo s N:ℝ) + D + 1 ≤ hi s N by linarith)

theorem avoid (A : Fin G × Fin m → ℕ) (hp : ∀ z, 0 < A z) (s : Span) :
    ∀ᶠ N in atTop, ∃ r ∈ win s N, ∀ g i, hit A r g i = 0 := by
  let D := ∏ z, (A z+1)
  have hd : 0 < D := prod_pos fun _ _ => Nat.succ_pos _
  filter_upwards [room s D] with N hN
  let q := lo s N / D + 1
  have hq : lo s N < D*q := Nat.lt_mul_div_succ _ hd
  have hl : D*q ≤ lo s N+D := by
    unfold q
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm D]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨D*q+1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  intro g i
  have ha := hp (g,i)
  have h : A (g,i)+1 ∣ D := dvd_prod_of_mem (fun z => A z+1) (mem_univ (g,i))
  have dv : A (g,i)+1 ∣ A (g,i)*(D*q+1)+1 := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    exact dvd_add ((h.trans (dvd_mul_right D q)).trans (dvd_mul_left _ _)) dvd_rfl
  have big : A (g,i)+1 < A (g,i)*(D*q+1)+1 := by
    rw [Nat.mul_add,Nat.mul_one]
    have : 0 < D*q := lt_of_le_of_lt (Nat.zero_le _) hq
    have := Nat.mul_pos ha this
    omega
  unfold hit
  exact if_neg (fun p => (p.eq_one_or_self_of_dvd _ dv).elim (by omega) big.ne)

theorem of_zero (hpos : ∀ z, 0 < A z) (s : Span) (b J C : ℝ) :
    Approximation A (win s) b 0 J C := by
  intro ε he
  filter_upwards [avoid A hpos s] with N hn
  obtain ⟨r,hr,hh⟩ := hn
  refine ⟨fun n => if n = r then 1 else 0,1,⟨zero_lt_one,fun n _ => by by_cases h : n = r <;> simp [h]⟩,
    ?_,?_,?_⟩
  · simpa [hr] using he.le
  · intro g i
    simpa [ite_mul,hr,hh] using he.le
  · intro g i j _
    simpa [ite_mul,hr,hh] using he.le

theorem approximation {f : V (k+2) → ℝ} {I J C : ℝ}
    (hGm : G*m = k+2) (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hb : 0 < b) (hd : 0 < δ) (hu : b+2*δ < 1/2)
    (hI : mean (squareTest f) = I)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (hC : mean (paired f) = C) (s : Span) : Approximation A (win s) b I J C := by
  have h : 0 ≤ I := by
    rw [← hI]
    exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  rcases h.eq_or_lt with h | h
  · rw [← h]
    exact of_zero hpos s b J C
  · let e : Fin (k+2) ≃ Fin G × Fin m := Fintype.equivOfCardEq (by simp [hGm])
    exact of_positive e hpos hinj t hd hb hu hI h hJ hC s

theorem trials_on_span (s : Span)
    (hGm : 2 ≤ G*m) (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hb : 0 < b) (hδ : 0 < δ) (hbd : b+2*δ < 1/2)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) :
    Trials A (win s) b δ := by
  have hu : δ ≤ 1 := by linarith
  obtain ⟨k,hk⟩ : ∃ k, G*m = k+2 := ⟨G*m-2,by omega⟩
  rw [hk] at hcap
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [hk]
  have t : Test (scaledTest (k+2) δ n) δ :=
    ⟨scaled_c1 _ _ _,fun _ => scaled_bounds _,fun x e => scaled_symm x e,scaled_vanish hδ hcap⟩
  exact approximation hk hpos hinj t hb hδ hbd (scaled_I hδ hu hcap) (scaled_J hδ hu hcap)
    (scaled_C hδ hu hcap) s

def sample : Span := ⟨0,10000,by decide⟩

theorem unconditional_trials_below_half
    {G m : ℕ} (hGm : 2 ≤ G * m) {A : Fin G × Fin m → ℕ}
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hbd : b + 2*δ < 1/2)
    (hcap : 0 < Scheme10Kernel.cap (G*m)) :
    Scheme12Transfer.Trials A sampleWindow b δ :=
  trials_on_span sample hGm hpos hinj hb hδ hbd hcap

end
end Erdos287.Scheme13FixedTrials
