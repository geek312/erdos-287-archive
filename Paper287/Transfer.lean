import Paper287.Thermodynamic
import Paper287.Rounded

/-!
# From typical independent deletions to distinct weighted solutions

This file connects the rational model to the finite Gibbs distribution.
All cardinality estimates are finite. No independence of individual
decisions is assumed under the nearest-neighbour constraint.
-/

noncomputable section

namespace Paper287.Transfer

open scoped Classical
open Finset Filter Topology Real Paper287.Chains Paper287.Pressure

/-- Removing the endpoints gives the unrestricted deletion model of §5. -/
theorem independent_eq (L M : ℕ) :
    Rounded.independent L M = deletions (Ioc L M \ {L+1,M}) := by
  ext D
  simp only [Rounded.independent, mem_filter, mem_powerset, mem_deletions]
  constructor
  · rintro ⟨h,hl,hr,iso⟩
    exact ⟨fun n hn => mem_sdiff.mpr ⟨h hn, by
      simp only [mem_insert, mem_singleton]
      rintro (rfl|rfl)
      · contradiction
      · contradiction⟩,iso⟩
  · rintro ⟨h,iso⟩
    exact ⟨h.trans sdiff_subset, fun hm => (mem_sdiff.mp (h hm)).2 (by simp),
      fun hm => (mem_sdiff.mp (h hm)).2 (by simp),iso⟩

theorem mass_eq (D : Finset ℕ) : Rounded.mass D = mass D := by
  simp [Rounded.mass, mass]

theorem partition_eq (L M : ℕ) (b : ℝ) :
    Rounded.partition L M b = partition (Ioc L M \ {L+1,M}) M b := by
  simp only [Rounded.partition, independent_eq, mass_eq, partition_eq_sum]

theorem lower_ratio {ρ : ℝ} (hρ : 1 < ρ) :
    Tendsto (fun M : ℕ => (Rounded.lower ρ M : ℝ) / M) atTop (𝓝 ρ⁻¹) := by
  have hp : 0 < ρ := by linarith
  simpa only [Rounded.lower, Function.comp_def, div_eq_inv_mul] using
    (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr hp.le)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem endpoints_sparse (L : ℕ → ℕ) :
    Tendsto (fun M : ℕ => (({L M + 1,M} : Finset ℕ).card : ℝ) / M) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  · exact Eventually.of_forall fun _ => by positivity
  exact Eventually.of_forall fun M => div_le_div_of_nonneg_right
    (by exact_mod_cast (show ({L M+1,M} : Finset ℕ).card ≤ 2 by
      simpa using card_insert_le (L M+1) {M})) (Nat.cast_nonneg _)

/-- Bulk deletions that fall in a fixed window about the actual tilt mean. -/
def typical (S : Finset ℕ) (M : ℕ) (b δ : ℝ) : Finset (Finset ℕ) :=
  (deletions S).filter fun D => |mass D - mean S M b| ≤ δ

/-- Chebyshev's inequality in unnormalized form for the Gibbs distribution. -/
theorem typical_weight {S : Finset ℕ} {M : ℕ} {b δ : ℝ} (hδ : 0 < δ)
    (hv : 2 * variance S M b ≤ δ^2) :
    partition S M b / 2 ≤ ∑ D ∈ typical S M b δ, weight M b D := by
  have hz := partition_pos S M b
  have upper : 2 * moment S M (fun D => (mass D - mean S M b)^2) b ≤
      δ^2 * partition S M b := by
    unfold variance at hv
    rw [← mul_div_assoc, div_le_iff₀ hz] at hv
    exact hv
  have point : δ^2 * partition S M b ≤
      moment S M (fun D => (mass D - mean S M b)^2) b +
        δ^2 * (∑ D ∈ typical S M b δ, weight M b D) := by
    rw [partition_eq_sum, typical, sum_filter, mul_sum, moment, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro D _
    have pos : 0 ≤ weight M b D := (exp_pos _).le
    change δ^2 * weight M b D ≤ _
    split
    · exact le_add_of_nonneg_left (mul_nonneg pos (sq_nonneg _))
    · rename_i h
      have hsq := pow_le_pow_left₀ hδ.le (le_of_not_ge h) 2
      rw [sq_abs] at hsq
      rw [mul_zero, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left hsq pos
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hδ)
  linarith only [point,upper]

/-- Counting the typical deletions, allowing either sign of the tilt. -/
theorem typical_count {S : Finset ℕ} {M : ℕ} {b δ : ℝ} (hδ : 0 < δ)
    (hv : 2 * variance S M b ≤ δ^2) :
    partition S M b / 2 ≤ ((typical S M b δ).card : ℝ) *
      exp (-b * M * mean S M b + |b| * M * δ) := by
  apply (typical_weight hδ hv).trans
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun D hD => exp_le_exp.mpr ?_
  have h1 := (mem_filter.mp hD).2
  have h2 : -b * (mass D - mean S M b) ≤ |b| * δ :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) M)]

/-- Arithmetic completion confined to a reservoir T. Here V includes the
mandatory omissions B, so the sum is measured from the full interval. -/
def Fillable (L M X Y : ℕ) (B T D : Finset ℕ) : Prop :=
  ∃ V ∈ deletions T, B ⊆ V ∧
    (∑ n ∈ V, Rounded.weight M X (Rounded.oddLcm Y) n) =
      (∑ n ∈ Ioc L M, Rounded.weight M X (Rounded.oddLcm Y) n) -
      (∑ n ∈ D, Rounded.weight M X (Rounded.oddLcm Y) n) - 1

/-- A single reservoir completion gives a weighted solution, from which
the original bulk deletion set can be read off by restriction to S. -/
theorem recover_bulk {L M X Y : ℕ} {S T B D : Finset ℕ}
    (span : L < M) (hs : S ⊆ Ioo (L+1) M) (ht : T ⊆ Ioo (L+1) M)
    (sep : Separated S T) (hd : D ∈ deletions S) (hf : Fillable L M X Y B T D) :
    ∃ A ∈ Rounded.weighted L M X Y B, S \ A = D := by
  obtain ⟨V,hv,hB,eq⟩ := hf
  obtain ⟨ds,di⟩ := mem_deletions.mp hd
  obtain ⟨vt,vi⟩ := mem_deletions.mp hv
  let I := Ioc L M
  let A := I \ (D ∪ V)
  have dis : Disjoint D V := disjoint_left.mpr fun n hn hn' => by
    have := sep n (ds hn) n (vt hn')
    omega
  have interior {n : ℕ} (hn : n ∈ D ∪ V) : L+1 < n ∧ n < M := by
    rcases mem_union.mp hn with h|h
    · exact mem_Ioo.mp (hs (ds h))
    · exact mem_Ioo.mp (ht (vt h))
  have sub : D ∪ V ⊆ I := by
    intro n hn
    have := interior hn
    exact mem_Ioc.mpr (by omega)
  have iso : ∀ n ∈ D ∪ V, n+1 ∉ D ∪ V := by
    intro n hn hm
    rcases mem_union.mp hn with h|h <;> rcases mem_union.mp hm with k|k
    · exact di n h k
    · have := sep _ (ds h) _ (vt k)
      omega
    · have := sep _ (ds k) _ (vt h)
      omega
    · exact vi n h k
  have ha : A ⊆ I \ B := by
    intro n hn
    obtain ⟨h,k⟩ := mem_sdiff.mp hn
    exact mem_sdiff.mpr ⟨h, fun hb => k (mem_union_right _ (hB hb))⟩
  have cov : Rounded.Covers L M A := by
    refine ⟨mem_sdiff.mpr ⟨mem_Ioc.mpr (by omega), fun h => lt_irrefl _ (interior h).1⟩,
      mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨span,le_rfl⟩, fun h => lt_irrefl _ (interior h).2⟩, ?_⟩
    intro n lo hi
    by_cases hn : n ∈ D ∪ V
    · exact Or.inr (mem_sdiff.mpr ⟨mem_Ioc.mpr (by omega),iso n hn⟩)
    exact Or.inl (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨lo,hi.le⟩,hn⟩)
  refine ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha,cov,?_⟩,?_⟩
  · unfold A
    rw [sum_sdiff_eq_sub sub, sum_union dis, eq]
    unfold I
    ring
  · ext n
    constructor
    · intro hn
      obtain ⟨hn,na⟩ := mem_sdiff.mp hn
      have := mem_Ioo.mp (hs hn)
      by_contra h
      exact na (mem_sdiff.mpr ⟨mem_Ioc.mpr (by omega), fun hi =>
        by have := sep n hn n (vt ((mem_union.mp hi).resolve_left h)); omega⟩)
    · exact fun hn => mem_sdiff.mpr ⟨ds hn,fun ha => (mem_sdiff.mp ha).2 (mem_union_left _ hn)⟩

/-- Cardinality transfer avoids choosing an arbitrary completion function. -/
theorem card_weighted_lower {L M X Y : ℕ} {S T B : Finset ℕ} {b δ : ℝ}
    (span : L < M) (hs : S ⊆ Ioo (L+1) M) (ht : T ⊆ Ioo (L+1) M)
    (sep : Separated S T) (fill : ∀ D ∈ typical S M b δ, Fillable L M X Y B T D) :
    (typical S M b δ).card ≤ (Rounded.weighted L M X Y B).card := by
  apply le_trans _ (card_image_le (f := fun A => S \ A))
  refine card_le_card fun D hd => mem_image.mpr ?_
  exact recover_bulk span hs ht sep (mem_filter.mp hd).1 (fill D hd)

/-- Exact finite entropy bound. The only counting penalty is log 2 from
the guaranteed half of the Gibbs weight retained by the typical event. -/
theorem entropy_lower {L M X Y : ℕ} {S T B : Finset ℕ} {b δ : ℝ}
    (span : L < M) (hs : S ⊆ Ioo (L+1) M) (ht : T ⊆ Ioo (L+1) M)
    (sep : Separated S T) (fill : ∀ D ∈ typical S M b δ, Fillable L M X Y B T D)
    (hδ : 0 < δ) (hv : 2 * variance S M b ≤ δ^2) :
    (Rounded.weighted L M X Y B).Nonempty ∧
    pressure S M b + b * mean S M b - |b| * δ - log 2 / M ≤
      log (Rounded.weighted L M X Y B).card / M := by
  have hz := partition_pos S M b
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := (typical_count hδ hv).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_weighted_lower span hs ht sep fill)) (exp_pos _).le)
  have hpos : 0 < (Rounded.weighted L M X Y B).card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_mul] at h
    linarith only [hz,h]
  refine ⟨card_pos.mp hpos,?_⟩
  have hlog := Real.log_le_log (half_pos hz) h
  rw [Real.log_div hz.ne' (by norm_num), Real.log_mul (Nat.cast_pos.mpr hpos).ne'
    (exp_pos _).ne',Real.log_exp] at hlog
  unfold pressure
  rw [le_div_iff₀ hM,sub_mul,sub_mul,add_mul,div_mul_cancel₀ _ hM.ne',div_mul_cancel₀ _ hM.ne']
  linarith only [hlog]

/-- Moving the tilt costs at most the full mass of the ambient interval
times the change in the tilt. This one-sided estimate suffices below. -/
theorem pressure_shift {M L : ℕ} {S : Finset ℕ} (hM : 0 < M)
    (hs : S ⊆ Ioc L M) (b t : ℝ) :
    pressure S M b - |t-b| * Rounded.mass (Ioc L M) ≤ pressure S M t := by
  let u := |t-b| * Rounded.mass (Ioc L M)
  have h : partition S M b ≤ exp (u * M) * partition S M t := by
    rw [partition_eq_sum, partition_eq_sum, mul_sum]
    apply sum_le_sum
    intro D hD
    have mpos : 0 ≤ mass D := sum_nonneg fun _ _ => by positivity
    have mb : mass D ≤ Rounded.mass (Ioc L M) := by
      rw [mass_eq]
      exact sum_le_sum_of_subset_of_nonneg ((mem_deletions.mp hD).1.trans hs)
        (fun _ _ _ => by positivity)
    have h1 : (t-b) * mass D ≤ u :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) mpos).trans
        (mul_le_mul_of_nonneg_left mb (abs_nonneg _))
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) M)]
  have hl := Real.log_le_log (partition_pos S M b) h
  rw [Real.log_mul (exp_pos _).ne' (partition_pos _ _ _).ne',log_exp] at hl
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold pressure
  rw [le_div_iff₀ hm,sub_mul,div_mul_cancel₀ _ hm.ne']
  unfold u at hl
  linarith only [hl]

/-- All inputs at one M for the lower estimate. The arithmetic content is
isolated in the reservoir equation for each typical D, with no counting
or multiplicity assumption on its fillings. -/
structure Bulk (L M X Y : ℕ) (S T B : Finset ℕ) (t δ : ℝ) : Prop where
  span : L < M
  free : S ⊆ Ioo (L+1) M
  reserve : T ⊆ Ioo (L+1) M
  sep : Separated S T
  positive : 0 < δ
  concentration : 2 * variance S M t ≤ δ^2
  fill : ∀ D ∈ typical S M t δ, Fillable L M X Y B T D

/-- The same exponential rate for the weighted and unweighted families,
given the stated hypotheses on the arithmetic reservoir and finite tilts.
Only pressure at one fixed parameter enters this implication. -/
theorem rates_of_bulk {ρ b P : ℝ} (hρ : 1 < ρ)
    (S T B : ℕ → Finset ℕ) (t δ : ℕ → ℝ)
    (bulk : ∀ᶠ M in atTop,
      Bulk (Rounded.lower ρ M) M (Rounded.paperX M) (Rounded.paperY M)
        (S M) (T M) (B M) (t M) (δ M))
    (tilts : Tendsto t atTop (𝓝 b))
    (targets : Tendsto (fun M => mean (S M) M (t M)) atTop (𝓝 (log ρ - 1)))
    (shrinks : Tendsto δ atTop (𝓝 0))
    (free : Tendsto (fun M => pressure (S M) M b) atTop (𝓝 P))
    (full : Tendsto (fun M => pressure (Ioc (Rounded.lower ρ M) M \
      {Rounded.lower ρ M+1,M}) M b) atTop (𝓝 P)) :
    Tendsto (fun M => log (Rounded.weighted (Rounded.lower ρ M) M (Rounded.paperX M)
      (Rounded.paperY M) (B M)).card / M) atTop (𝓝 (P + b * (log ρ - 1))) ∧
    Tendsto (fun M => log (Rounded.unweighted (Rounded.lower ρ M) M (Rounded.paperX M)
      (Rounded.paperY M)).card / M) atTop (𝓝 (P + b * (log ρ - 1))) := by
  have low := ((((free.sub (((tilts.sub_const b).abs).mul (Rounded.mass_tendsto hρ))).add
    (tilts.mul targets)).sub (tilts.abs.mul shrinks)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (log 2)))
  simp only [sub_self,abs_zero,zero_mul,mul_zero,sub_zero] at low
  have high := (full.add (((Rounded.mass_tendsto hρ).sub_const 1).const_mul b)).add
    (Rounded.paper_grid.const_mul |b|)
  rw [mul_zero,add_zero] at high
  have size := bulk.mono fun M h => entropy_lower h.span h.free h.reserve h.sep
    h.fill h.positive h.concentration
  have hw : Tendsto (fun M => log (Rounded.weighted (Rounded.lower ρ M) M
      (Rounded.paperX M) (Rounded.paperY M) (B M)).card / M)
      atTop (𝓝 (P + b * (log ρ - 1))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    · filter_upwards [bulk,size,eventually_gt_atTop 0] with M h hc hm
      have sub : S M ⊆ Ioc (Rounded.lower ρ M) M := by
        intro n hn
        have := mem_Ioo.mp (h.free hn)
        exact mem_Ioc.mpr (by omega)
      exact le_trans (by gcongr; exact pressure_shift hm sub b (t M)) hc.2
    · filter_upwards [Rounded.paper_inclusion,size,eventually_gt_atTop 0] with M inc hc hm
      have sub := inc (Rounded.lower ρ M) (B M)
      have logsub := Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr hc.1))
        (Nat.cast_le.mpr (card_le_card sub))
      have ub := Rounded.log_card_bound b hm (hc.1.mono sub)
      rw [partition_eq] at ub
      exact (div_le_div_of_nonneg_right logsub (Nat.cast_nonneg _)).trans ub
  refine ⟨hw,Rounded.paper_rate hρ B (size.mono fun _ h => h.1) hw ?_⟩
  simpa only [partition_eq,pressure] using full

/-- The total rounded mass, before or after deleting sites. -/
def W (M X Y : ℕ) (V : Finset ℕ) : ℚ :=
  ∑ n ∈ V, Rounded.weight M X (Rounded.oddLcm Y) n

/-- Uniform rounding estimate even when the chosen deletion set is empty. -/
theorem rounding_cost {M X Y : ℕ} {D : Finset ℕ} (sub : D ⊆ Icc 1 M) :
    0 ≤ mass D - W M X Y D ∧ mass D - W M X Y D ≤ (M : ℝ) / Rounded.oddLcm Y := by
  let Q := Rounded.oddLcm Y
  have hQ := (Rounded.oddLcm_valid Y).1
  have bounds : ∀ n ∈ D, 0 ≤ 1 / (n : ℚ) - Rounded.weight M X Q n ∧
      1 / (n : ℚ) - Rounded.weight M X Q n < 1 / (Q : ℚ) :=
    fun _ hn => Rounded.weight_error hQ (mem_Icc.mp (sub hn)).1
  have hl := sum_nonneg (s := D) fun n hn => (bounds n hn).1
  have hu : (∑ n ∈ D, (1 / (n : ℚ) - Rounded.weight M X Q n)) ≤ (M : ℚ) / Q := by
    calc
      _ ≤ ∑ _n ∈ D, 1 / (Q : ℚ) := sum_le_sum fun n hn => (bounds n hn).2.le
      _ = (D.card : ℚ) / Q := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      _ ≤ _ := by
        have hc : D.card ≤ M := (card_le_card sub).trans (by simp)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
  have a := (Rat.cast_le (K := ℝ)).mpr hl
  have b := (Rat.cast_le (K := ℝ)).mpr hu
  rw [← mass_eq]
  simpa only [sum_sub_distrib, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
    Rounded.mass, Q, W] using And.intro a b

def residual (L M X Y : ℕ) (B D : Finset ℕ) : ℚ :=
  W M X Y (Ioc L M \ B) - W M X Y D - 1

/-- Step 2 at the numerical window widths of the manuscript. -/
theorem typical_residual {L M X Y : ℕ} {S B D : Finset ℕ} {t : ℝ} {H : ℚ}
    (hs : S ⊆ Ioo (L+1) M)
    (grid : (M : ℚ) / Rounded.oddLcm Y ≤ H/80)
    (tilt : mean S M t = (W M X Y (Ioc L M \ B) : ℝ) - 1 - H/2)
    (hd : D ∈ typical S M t (H/80)) :
    |residual L M X Y B D - H/2| ≤ H/40 := by
  obtain ⟨mem,bound⟩ := mem_filter.mp hd
  have sub : D ⊆ Icc 1 M := by
    intro n hn
    have := mem_Ioo.mp (hs ((mem_deletions.mp mem).1 hn))
    exact mem_Icc.mpr (by omega)
  have h := (Rat.cast_le (K := ℝ)).mpr grid
  push_cast at h
  obtain ⟨lo,hi⟩ := rounding_cost (X := X) (Y := Y) sub
  rw [tilt, abs_le] at bound
  apply (Rat.cast_le (K := ℝ)).mp
  unfold residual
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- The finite clearing requirement. R denotes the smooth odd denominators
reserved for the last step. The set C contains all earlier clearing deletions,
with the final lattice test written over the integers. -/
def Cleared (M X Y : ℕ) (B T R : Finset ℕ) (H β : ℚ) : Prop :=
  ∃ C : Finset ℕ, Disjoint C B ∧ Disjoint (B ∪ C) R ∧ B ∪ C ∪ R ∈ deletions T ∧
    0 ≤ W M X Y C ∧ W M X Y C ≤ 3*H/40 ∧
    ∃ z : ℤ, (Rounded.oddLcm Y : ℚ) * (β - W M X Y C) = z

/-- Only the existence part of the proposed local limit estimate is used. -/
def Hits (Y : ℕ) (R : Finset ℕ) (H : ℚ) : Prop :=
  ∀ β : ℚ, H/4 ≤ β → β ≤ 3*H/4 → (∃ z : ℤ, (Rounded.oddLcm Y : ℚ) * β = z) →
    ∃ U ⊆ R, (∑ n ∈ U, 1 / (n : ℚ)) = β

/-- Combining the clearing budget with one exact smooth-lattice hit preserves
the frozen independent-set constraint, without any multiplicity requirement. -/
theorem fill_of_cleared {L M X Y : ℕ} {B T D R : Finset ℕ} {H : ℚ}
    (hB : B ⊆ Ioc L M) (hH : 0 < H)
    (window : |residual L M X Y B D - H/2| ≤ H/40)
    (clear : Cleared M X Y B T R H (residual L M X Y B D))
    (exactR : ∀ n ∈ R, Rounded.ExactSite M X n) (hit : Hits Y R H) :
    Fillable L M X Y B T D := by
  obtain ⟨C,dc,dr,all,lo,hi,lattice⟩ := clear
  rw [abs_le] at window
  obtain ⟨U,sub,amount⟩ := hit _ (by linarith) (by linarith) lattice
  have edit : W M X Y U = residual L M X Y B D - W M X Y C := by
    refine (sum_congr rfl fun n hn => ?_).trans amount
    exact if_pos (exactR n (sub hn))
  have vsub : B ∪ C ∪ U ⊆ B ∪ C ∪ R := union_subset_union Subset.rfl sub
  obtain ⟨vt,vi⟩ := mem_deletions.mp all
  refine ⟨B ∪ C ∪ U,mem_deletions.mpr ⟨vsub.trans vt, fun n hn hn' =>
    vi n (vsub hn) (vsub hn')⟩,subset_union_left.trans subset_union_left,?_⟩
  rw [sum_union (Disjoint.mono_right sub dr),sum_union dc.symm]
  unfold residual W at edit
  rw [sum_sdiff_eq_sub hB] at edit
  linarith only [edit]

/-- Steps 2–3 combined. A construction of the clearing sets and the lattice
hits supplies exactly the arithmetic input of the finite entropy lower bound. -/
theorem bulk_of_reservoir {L M X Y : ℕ} {S T B R : Finset ℕ} {H : ℚ} {t : ℝ}
    (span : L < M) (hs : S ⊆ Ioo (L+1) M) (ht : T ⊆ Ioo (L+1) M)
    (sep : Separated S T) (hB : B ⊆ Ioc L M) (hH : 0 < H)
    (grid : (M : ℚ) / Rounded.oddLcm Y ≤ H/80)
    (tilt : mean S M t = (W M X Y (Ioc L M \ B) : ℝ) - 1 - H/2)
    (hv : 2 * variance S M t ≤ ((H : ℝ)/80)^2)
    (clear : ∀ D ∈ deletions S, |residual L M X Y B D - H/2| ≤ H/40 →
      Cleared M X Y B T R H (residual L M X Y B D))
    (exactR : ∀ n ∈ R, Rounded.ExactSite M X n) (hit : Hits Y R H) :
    Bulk L M X Y S T B t (H/80) := by
  refine ⟨span,hs,ht,sep,by positivity,hv,?_⟩
  intro D hd
  have window := typical_residual hs grid tilt hd
  exact fill_of_cleared hB hH window (clear D (mem_filter.mp hd).1 window) exactR hit

/-- Dimer entropy at a specified tilt, in terms of the integral in §1. -/
def entropy (ρ b : ℝ) := Thermodynamic.limit ρ⁻¹ b + b * (log ρ - 1)

theorem endpoint_pressure {ρ : ℝ} (hρ : 1 < ρ) (b : ℝ) :
    Tendsto (fun M => pressure (Ioc (Rounded.lower ρ M) M \ {Rounded.lower ρ M+1,M}) M b)
      atTop (𝓝 (Thermodynamic.limit ρ⁻¹ b)) := by
  have hp : 0 < ρ := by linarith
  exact Thermodynamic.pressure_limit (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hρ)
    b (Rounded.lower ρ) (lower_ratio hρ) _ (endpoints_sparse (Rounded.lower ρ))

/-- Theorem 1.2 from the weighted count alone, at the actual parameters.
The pressure limit is proved, not supplied as an external hypothesis. -/
theorem unweighted_of_weighted {ρ b : ℝ} (hρ : 1 < ρ) (B : ℕ → Finset ℕ)
    (exists_w : ∀ᶠ M in atTop, (Rounded.weighted (Rounded.lower ρ M) M
      (Rounded.paperX M) (Rounded.paperY M) (B M)).Nonempty)
    (rate : Tendsto (fun M => log (Rounded.weighted (Rounded.lower ρ M) M
      (Rounded.paperX M) (Rounded.paperY M) (B M)).card / M)
      atTop (𝓝 (entropy ρ b))) :
    Tendsto (fun M => log (Rounded.unweighted (Rounded.lower ρ M) M
      (Rounded.paperX M) (Rounded.paperY M)).card / M) atTop (𝓝 (entropy ρ b)) := by
  refine Rounded.paper_rate (b := b) (P := Thermodynamic.limit ρ⁻¹ b) hρ B exists_w rate ?_
  simpa only [partition_eq,pressure] using endpoint_pressure hρ b

/-- Both rates for sparse frozen sets, conditional on the finite arithmetic
and concentration hypotheses of Bulk and the indicated tilt limits. -/
theorem sparse_rates {ρ b : ℝ} (hρ : 1 < ρ)
    (F T B : ℕ → Finset ℕ) (t δ : ℕ → ℝ)
    (sparse : Tendsto (fun M : ℕ => ((F M).card : ℝ) / M) atTop (𝓝 0))
    (bulk : ∀ᶠ M in atTop,
      Bulk (Rounded.lower ρ M) M (Rounded.paperX M) (Rounded.paperY M)
        (Ioc (Rounded.lower ρ M) M \ F M) (T M) (B M) (t M) (δ M))
    (tilts : Tendsto t atTop (𝓝 b))
    (targets : Tendsto (fun M => mean (Ioc (Rounded.lower ρ M) M \ F M) M (t M))
      atTop (𝓝 (log ρ - 1))) (shrinks : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun M => log (Rounded.weighted (Rounded.lower ρ M) M (Rounded.paperX M)
      (Rounded.paperY M) (B M)).card / M) atTop (𝓝 (entropy ρ b)) ∧
    Tendsto (fun M => log (Rounded.unweighted (Rounded.lower ρ M) M (Rounded.paperX M)
      (Rounded.paperY M)).card / M) atTop (𝓝 (entropy ρ b)) := by
  have hp : 0 < ρ := by linarith
  exact rates_of_bulk hρ _ _ _ _ _ bulk tilts targets shrinks
    (Thermodynamic.pressure_limit (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hρ)
      b (Rounded.lower ρ) (lower_ratio hρ) F sparse) (endpoint_pressure hρ b)

end Paper287.Transfer

end
