import Divisors287.Normalization

/-! Quantitative use of the sieve estimates in Peng's Lean proof.
The window, grouped counts and numerical estimates are imported from
Erdos287.ClassicalDI. Rather than select one nonempty fibre, retain
a positive proportion of the weighted mass. -/
namespace Erdos287.ClassicalDI.DivisorBounds
open Finset Denominator SieveModel Dispersion
noncomputable section
set_option maxHeartbeats 1800000
attribute [local irreducible] sieveDimension M0 blockSize groupCount

variable {L M : ℕ} (G : Template145.GroupedTemplateConstruction L)
  (hdim : 145 * L = sieveDimension)

def width (L : ℕ) : ℝ := 40 * (Template145.groupTemplateDistanceScale L:ℝ)

theorem width_one (hl : 0 < L) : 1 ≤ width L := by
  have a : (1:ℝ) ≤ Template145.groupTemplateDistanceScale L := by
    exact_mod_cast Template145.groupTemplateDistanceScale_pos hl
  unfold width
  linarith

theorem scale (hM : M0 ≤ M)
    (hd : G.template.modulus ≤ 2 ^ (sieveDimension ^ 10)) (hl : 0 < L) :
    (M0 : ℝ) ^ (1/4:ℝ) ≤ G.sieveParameter M ∧ G.sieveParameter M ≤ width L * M := by
  have a := Threshold.scale_bounds (by exact_mod_cast hM : (M0:ℝ) ≤ M)
    (by exact_mod_cast G.template.modulus_pos : (0:ℝ) < G.template.modulus)
    (by exact_mod_cast hd : (G.template.modulus:ℝ) ≤ 2 ^ (sieveDimension ^ 10))
    (show (1:ℝ) ≤ Template145.groupTemplateDistanceScale L by
      exact_mod_cast Template145.groupTemplateDistanceScale_pos hl)
  have hm : (1:ℝ) ≤ M0 := by exact_mod_cast Threshold.one_lt_M0.le
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (1/4:ℝ) ≤ 1/2)).trans
    (a.2.trans a.1),(parameter_bounds G hl M).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by norm_num : (1:ℝ) ≤ 40)) (Nat.cast_nonneg _)

include hdim in
theorem moments (pair : PairMomentBudget)
    (A : IntegerTemplate sieveDimension) (hd : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (N : ℝ) (hN : (M0 : ℝ) ^ (1/4:ℝ) ≤ N) (h : 1 < N)
    (grp : Fin sieveDimension → Fin 145)
    (hg : ∀ g, (Moments145.groupFiber grp g).card = L) :
    let t := sieveSet A N
    let w := weight A N h
    let X := Moments145.primeGroupCount A grp
    0 < groupFirstMoment t w X ∧
      145 * (∑ i ∈ t, w i) * groupSecondMoment t w X /
        groupFirstMoment t w X ^ 2 ≤ 37163 / 10000 := by
  have hlarge := Dispersion.thousand_le_of_quarter_le hN
  have hf := firstMomentBudget A hd N hN
  refine ⟨Moments145.actualSieve_groupFirst_pos A hlarge grp hf,?_⟩
  exact (Moments145.actualSieve_groupRatio_of_moment_bounds A hlarge grp L hdim hg
    (zeroMomentBudget A hd N hN) hf
      (fun _ i _ j _ hij => pair A hd N hN i j hij)).trans
    Moments145.groupMomentRatioBound_lt_37163.le

def rate := gain sieveDimension (width L) (eta (castTemplate hdim G.template))

theorem rate_pos : 0 < rate G hdim := by
  have hl : 0 < L := by have := sieveDimension_pos; omega
  exact gain_pos sieveDimension_pos (width_one hl) (eta_pos _)

/-- The same pair of indices works for every element of the chosen
subfamily on a given scale. -/
theorem many_pairs (pair : PairMomentBudget) (hM : M0 ≤ M) :
    ∃ b Z, family G.template.modulus M b Z ∧ Z.Nonempty ∧
      rate G hdim * M ≤ Z.card * Denominator.loss M ^ Denominator.order sieveDimension := by
  let A := castTemplate hdim G.template
  let group := castGroup hdim (Template145.consecutiveGroups L)
  let N := G.sieveParameter M
  let t := sieveSet A N
  have hd : G.template.modulus ≤ 2 ^ (sieveDimension ^ 10) := by
    rw [← hdim]
    exact G.modulus_le_dyadic (by rw [hdim]; exact sieveDimension_ge_million)
  have eq : A.modulus = G.template.modulus := castTemplate_modulus hdim G.template
  have hd' : A.modulus ≤ 2 ^ (sieveDimension ^ 10) := eq ▸ hd
  have hl : 0 < L := by have := sieveDimension_pos; omega
  have hm : (1:ℝ) ≤ M := by exact_mod_cast Threshold.M0_pos.trans_le hM
  obtain ⟨hN,hX⟩ := scale G hM hd hl
  have h : 1 < N := Moments145.one_lt_of_thousand_le (Dispersion.thousand_le_of_quarter_le hN)
  let w := weight A N h
  have ht : t ⊆ G.sieveInterval M := G.finiteSieveWindow_subset_sieveInterval M (modulus A)
  have hc : ∀ g, (Moments145.groupFiber group g).card = L := by
    intro g
    rw [castGroup_fiber_card]
    exact Moments145.groupFiber_consecutiveGroups_card L g
  have hr := moments hdim pair A hd' N hN h group hc
  have eqX : Moments145.primeGroupCount A group =
      Moments145.primeGroupCount G.template (Template145.consecutiveGroups L) :=
    castTemplate_primeGroupCount hdim G.template (Template145.consecutiveGroups L)
  dsimp only at hr
  rw [eqX] at hr
  let X := Moments145.primeGroupCount G.template (Template145.consecutiveGroups L)
  have hw : ∀ r ∈ t, 0 ≤ w r := fun n _ => weight_nonneg A N h n
  have hx : ∀ r ∈ t, ∀ g, 0 ≤ X r g :=
    fun n _ g => Moments145.primeGroupCount_nonneg _ _ n g
  have z := normalized A hd' hN hX (x:=M) (by rw [eq]; exact (parameter_bounds G hl M).1) h
  have hz : 0 < ∑ r ∈ t, w r :=
    pos_of_mul_pos_left ((mul_pos (eta_pos _) (one_pos.trans_le hm)).trans_le z)
      (pow_nonneg (loss_pos (h.le.trans hX)).le _)
  obtain ⟨b,Z,hf,hn,hc'⟩ := extract G hdim hM t ht (present hw hx hr.1 hr.2 hz)
  have hv := variance A h hX (fun n hn => by
    have he := Nat.cast_le (α:=ℝ) |>.mpr (mem_Ioc.mp (ht hn)).2
    refine (he.trans (Template145.sieveWindow_bounds
      (Dispersion.thousand_le_of_quarter_le hN)).2.1).trans ?_
    unfold width
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (parameter_bounds G hl M).2 (by norm_num))
  exact ⟨b,Z,hf,hn,estimate sieveDimension_pos (width_one hl) hm (eta_pos A) z hv
    (abundance hw hx hr.1 hr.2) hc'⟩

end
end Erdos287.ClassicalDI.DivisorBounds
