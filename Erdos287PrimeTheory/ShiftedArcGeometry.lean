import Erdos287PrimeTheory.ShiftedPairVariance
import Mathlib.MeasureTheory.Group.AddCircle

/-! Integration on the individual rational arcs of the unit circle. -/
namespace Erdos287PrimeTheory.ShiftedPairVariance
open Finset MeasureTheory AddCircle Set
open scoped Classical BigOperators Topology Interval

noncomputable section

def reducedIndices (M : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 M).sigma fun b => (Finset.range b).filter fun a => a.Coprime b

def center (u : Σ _ : ℕ, ℕ) : ℝ := (u.2:ℝ)/u.1

theorem majorArcs_eq_union (N B : ℕ) (M : ℕ) (hM : M=⌊(Real.log N)^B⌋₊) :
    majorArcs N B = ⋃ u ∈ reducedIndices M,
      Metric.closedBall ((center u:ℝ):Circle₁) ((Real.log N)^B/N) := by
  subst M
  ext x
  simp only [majorArcs,Set.mem_iUnion, reducedIndices, Finset.mem_sigma, Finset.mem_filter,
    Finset.mem_Icc,Finset.mem_range, forall_exists_index]
  constructor
  · rintro ⟨b,⟨hb,hM⟩,a,⟨⟨_,ha⟩,hc⟩,hx⟩
    rcases lt_or_eq_of_le ha with hl | he
    · exact ⟨⟨b,a⟩,⟨⟨hb,hM⟩,hl,hc⟩,hx⟩
    · subst a
      have h1 : b=1 := by simpa using hc
      subst b
      refine ⟨⟨1,0⟩,⟨⟨hb,hM⟩,by decide,by decide⟩,?_⟩
      simpa [center,AddCircle.coe_period (1:ℝ)] using hx
  · rintro ⟨⟨b,a⟩,⟨hb,ha,hc⟩,hx⟩
    exact ⟨b,hb,a,⟨⟨Nat.zero_le _,ha.le⟩,hc⟩,hx⟩

private theorem fractions_unique {a b c d : ℕ} (hb : 0<b) (hd : 0<d)
    (ha : a.Coprime b) (hc : c.Coprime d) (h : a*d=c*b) : a=c ∧ b=d := by
  have h1 : b ∣ d := ha.symm.dvd_of_dvd_mul_left ⟨c,h.trans (mul_comm _ _)⟩
  have h2 : d ∣ b := hc.symm.dvd_of_dvd_mul_left ⟨a,h.symm.trans (mul_comm _ _)⟩
  obtain rfl := Nat.dvd_antisymm h1 h2
  exact ⟨Nat.eq_of_mul_eq_mul_right hb h,rfl⟩

theorem disjoint_majorArcs {M : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (sep : 2*δ*(M:ℝ)^2<1) :
    Set.Pairwise (↑(reducedIndices M)) (fun u v => Disjoint
      (Metric.closedBall ((center u:ℝ):Circle₁) δ) (Metric.closedBall ((center v:ℝ):Circle₁) δ)) := by
  rintro ⟨b,a⟩ hu ⟨d,c⟩ hv hne
  obtain ⟨hb,ha⟩ := Finset.mem_sigma.mp hu
  obtain ⟨hd,hc⟩ := Finset.mem_sigma.mp hv
  obtain ⟨ab,cop1⟩ := Finset.mem_filter.mp ha
  obtain ⟨cd,cop2⟩ := Finset.mem_filter.mp hc
  have bp := (Finset.mem_Icc.mp hb).1
  have dp := (Finset.mem_Icc.mp hd).1
  have bp' : (0:ℝ)<b := by exact_mod_cast bp
  have dp' : (0:ℝ)<d := by exact_mod_cast dp
  have ab' : (a:ℝ)/b<1 := (div_lt_one bp').mpr (by exact_mod_cast Finset.mem_range.mp ab)
  have cd' : (c:ℝ)/d<1 := (div_lt_one dp').mpr (by exact_mod_cast Finset.mem_range.mp cd)
  have n1 : 0 ≤ (a:ℝ)/b := by positivity
  have n2 : 0 ≤ (c:ℝ)/d := by positivity
  rw [Set.disjoint_left]
  intro θ h1 h2
  have H := dist_triangle (((a:ℝ)/b:ℝ):Circle₁) θ (((c:ℝ)/d:ℝ):Circle₁)
  rw [dist_comm _ θ] at H
  have hh := H.trans (add_le_add (Metric.mem_closedBall.mp h1) (Metric.mem_closedBall.mp h2))
  rw [dist_eq_norm,← QuotientAddGroup.mk_sub,UnitAddCircle.norm_eq] at hh
  let z := round ((a:ℝ)/b-(c:ℝ)/d)
  change |(a:ℝ)/b-(c:ℝ)/d-z| ≤ δ+δ at hh
  have dm : (d:ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hd).2
  have bm : (b:ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hb).2
  have prod : (b:ℝ)*d ≤ (M:ℝ)^2 := by rw [sq]; exact mul_le_mul bm dm dp'.le (Nat.cast_nonneg _)
  have integral : ((a:ℝ)/b-(c:ℝ)/d-z)*(b*d) = a*d-c*b-(z:ℝ)*b*d := by
    field_simp [bp'.ne',dp'.ne']
  have Hlt : |(a:ℝ)*d-c*b-(z:ℝ)*b*d| < 1 := by
    rw [← integral,abs_mul,abs_of_pos (mul_pos bp' dp')]
    exact (mul_le_mul hh prod (by positivity) (by positivity)).trans_lt (by linarith only [sep])
  have Zlt : |(a:ℤ)*d-c*b-z*b*d| < 1 := by exact_mod_cast Hlt
  have Zzero : (a:ℤ)*d-c*b-z*b*d=0 := by have := abs_lt.mp Zlt; omega
  have Rzero : (a:ℝ)*d-c*b-(z:ℝ)*b*d=0 := by exact_mod_cast Zzero
  rw [← integral] at Rzero
  have hdif := (mul_eq_zero.mp Rzero).resolve_right (mul_pos bp' dp').ne'
  have z0 : z=0 := by
    by_contra hz
    rcases Int.cast_le_neg_one_or_one_le_cast_of_ne_zero ℝ hz with l | l <;> linarith
  rw [z0] at Zzero
  simp only [zero_mul,sub_zero,sub_eq_zero] at Zzero
  obtain ⟨rfl,rfl⟩ := fractions_unique bp dp cop1 cop2 (by exact_mod_cast Zzero)
  exact hne rfl

private theorem integral_ball (F : Circle₁ → ℂ) (a δ : ℝ) (hδ : δ < 1/2) (hd : 0 ≤ δ) :
    (∫ x in Metric.closedBall (a:Circle₁) δ, F x) =
      ∫ t in Set.Icc (-δ) δ, F (((a+t):ℝ):Circle₁) := by
  let w := Set.Ioc (a-1/2) (a+1/2)
  have sub : w ⊆ Metric.closedBall a (|(1:ℝ)|/2) := by
    rw [abs_one, Real.closedBall_eq_Icc]; exact Set.Ioc_subset_Icc_self
  have tiny : Metric.closedBall a δ ⊆ w := by
    rw [Real.closedBall_eq_Icc]
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have pre := AddCircle.coe_real_preimage_closedBall_inter_eq (p:=1) (x:=a) (ε:=δ) w sub
  rw [abs_one,if_pos hδ,Set.inter_eq_left.mpr tiny] at pre
  let s := Metric.closedBall (a:Circle₁) δ
  have pr : (fun t : ℝ => s.indicator F (t:Circle₁)) =
      ((fun t : ℝ => (t:Circle₁)) ⁻¹' s).indicator (fun t => F (t:Circle₁)) := by
    funext t
    by_cases h : (t:Circle₁) ∈ s <;> simp [h]
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← AddCircle.integral_preimage 1 (a-1/2),show a-1/2+1=a+1/2 by ring]
  change (∫ t in w, s.indicator F (t:Circle₁)) = _
  rw [pr,setIntegral_indicator (Metric.isClosed_closedBall.measurableSet.preimage AddCircle.measurable_mk'),
    Set.inter_comm,show ((↑) ⁻¹' s ∩ w : Set ℝ) = Metric.closedBall a δ from pre,
    Real.closedBall_eq_Icc,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a-δ≤a+δ),
    ← intervalIntegral.integral_of_le (by linarith : -δ≤δ),
    intervalIntegral.integral_comp_add_left (fun t => F (t:Circle₁))]
  congr 1 <;> ring

def shiftedIntegrand (N : ℕ) (h : ℤ) (x : Circle₁) : ℂ :=
  fourier (-h) x * (highSum N x * lowSum N x)

/-- Exact decomposition of the restricted coefficient. The reduced frequency
zero at denominator one appears exactly once. -/
theorem majorCoeff_sum_arcs (N B : ℕ) (h : ℤ)
    (L δ : ℝ) (hL : L=(Real.log N)^B) (hd : δ=L/N) (hδ : 0 ≤ δ) (small : δ<1/2)
    (sep : 2*δ*(⌊L⌋₊:ℝ)^2<1) :
    MajorArcMainTerm N (majorArcs N B) h =
      ∑ u ∈ reducedIndices ⌊L⌋₊, ∫ β in Set.Icc (-δ) δ,
         shiftedIntegrand N h (((center u+β):ℝ):Circle₁) := by
  let A := majorArcs N B
  let F := shiftedIntegrand N h
  have Fc : Continuous F := (fourier _).continuous.mul (continuous_product N)
  have hμ : (@haarAddCircle 1 inferInstance) = volume := by
    simpa using (volume_eq_smul_haarAddCircle (T:=1)).symm
  have calcA : MajorArcMainTerm N A h = ∫ x in A, F x := by
    unfold MajorArcMainTerm fourierCoeff
    rw [hμ,← integral_indicator (measurable_majorArcs N B)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ A <;> simp [A] at hx ⊢ <;>
      simp [hx,F,shiftedIntegrand,smul_eq_mul]
  have eqA : A = ⋃ u ∈ reducedIndices ⌊L⌋₊, Metric.closedBall ((center u:ℝ):Circle₁) δ := by
    simpa [hd,hL] using majorArcs_eq_union N B ⌊L⌋₊ (by rw [hL])
  rw [calcA,eqA,integral_biUnion_finset _ (fun _ _ => Metric.isClosed_closedBall.measurableSet)
    (disjoint_majorArcs hδ sep) (fun _ _ => (Fc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn)]
  exact sum_congr rfl (fun u _ => integral_ball F _ _ small hδ)

end
end Erdos287PrimeTheory.ShiftedPairVariance
