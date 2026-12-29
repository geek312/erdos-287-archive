import Erdos287.Scheme9PropagationPaths
import Erdos287.Scheme10IsolationBridge

/-!
# Shorter cofactor rows and a propagation path above 100000

The lower-endpoint input is explicit. In the finite example a third,
lower edge certifies the cutoff directly, without an asymptotic onset.
-/
namespace Erdos287.Scheme10HighRow

open Finset Scheme4 Scheme9Paths Scheme9Isolation Scheme10Isolation

/-- Use the lower scale L for the strict cutoff and U for the upper bound. -/
def highRow (L U p : ℕ) : Finset ℕ := Icc (332*L/(1000*p)+1) (U/p)

theorem highRow_subset {A : Finset ℕ} (h : IsExceptionalSet A) {L U p : ℕ}
    (hp : 0 < p) (lo : L ≤ A.max' h.nonempty) (hi : A.max' h.nonempty ≤ U)
    (cut : 332*A.max' h.nonempty < 1000*A.min' h.nonempty) :
    cofactorSet A p ⊆ highRow L U p := by
  intro j hj
  have hit := (mem_cofactorSet hp).mp hj
  have lower := A.min'_le _ hit
  have upper := (A.le_max' _ hit).trans hi
  refine mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp).mpr upper⟩
  apply (Nat.div_lt_iff_lt_mul (show 0 < 1000*p by positivity)).mpr
  rw [← Nat.mul_assoc, Nat.mul_comm j 1000, Nat.mul_assoc]
  omega

/-- Only the first-denominator estimate is needed from the moment input. -/
theorem highRow_of_moments {m N₀ : ℕ} (F : Grid 1032 m)
    (input : MomentSupply F (initial (G:=701) (by decide)) N₀ 1000000 (40045/10000))
    {A : Finset ℕ} (h : IsExceptionalSet A) {p : ℕ} (hp : 0 < p)
    (big : fineStart F N₀ ≤ A.max' h.nonempty) :
    cofactorSet A p ⊆ highRow (A.max' h.nonempty) (A.max' h.nonempty) p := by
  apply highRow_subset h hp le_rfl le_rfl
  have := first_701 F input h big
  have := h.two_le _ (A.min'_mem h.nonempty)
  omega

/-- The test branches only on the unmarked sites. -/
def highForbids (L U p i j : ℕ) : Prop :=
  ∀ S ∈ (((highRow L U p).erase i).erase j).powerset,
    ¬ p ∣ cofactorNumerator (U/p) (insert i (insert j S))

instance (L U p i j : ℕ) : Decidable (highForbids L U p i j) := by
  unfold highForbids
  infer_instance

theorem highRow_excludes {A : Finset ℕ} (h : IsExceptionalSet A)
    {L U p i j : ℕ} (hp : p.Prime)
    (hi : A.max' h.nonempty ≤ U) (sub : cofactorSet A p ⊆ highRow L U p)
    (test : highForbids L U p i j) (hit : i*p ∈ A) : j*p ∉ A := by
  intro hit'
  let T := cofactorSet A p
  have si : i ∈ T := (mem_cofactorSet hp.pos).mpr hit
  have sj : j ∈ T := (mem_cofactorSet hp.pos).mpr hit'
  have st : (T.erase i).erase j ⊆ ((highRow L U p).erase i).erase j :=
    erase_subset_erase _ (erase_subset_erase _ sub)
  have eq : insert i (insert j ((T.erase i).erase j)) = T := by
    ext k
    simp only [mem_insert,mem_erase]
    grind
  have block := test _ (mem_powerset.mpr st)
  rw [eq] at block
  have b : ∀ a ∈ A, 0 < a ∧ a ≤ U :=
    fun a ha => ⟨lt_of_lt_of_le (by decide) (h.two_le _ ha), (A.le_max' _ ha).trans hi⟩
  exact block (prime_dvd_cofactorNumerator (fun a ha => (b a ha).1) h.sum_inv_eq_one hp
    (cofactorSet_subset b hp.pos))

/-- The old M/8 test allows a simultaneous hit throughout [167344,177802].
On the shortened row the two individual hits remain possible. -/
theorem distinct_patterns :
    highRow 167344 177802 10459 = Icc 6 16 ∧
    ({4,7,9,12,13,14,16} : Finset ℕ) ⊆ Icc (177802/(8*10459)+1) (167344/10459) ∧
    10459 ∣ cofactorNumerator 16 {4,7,9,12,13,14,16} ∧
    ({6,7,9,10,13,14,15,16} : Finset ℕ) ⊆ highRow 177802 167344 10459 ∧
    10459 ∣ cofactorNumerator 16 {6,7,9,10,13,14,15,16} ∧
    ({6,8,11,12,13,15} : Finset ℕ) ⊆ highRow 177802 167344 10459 ∧
    10459 ∣ cofactorNumerator 16 {6,8,11,12,13,15} := by
  decide +kernel

set_option maxRecDepth 48000 in
theorem row10459 : highForbids 157516 177802 10459 7 12 := by
  decide +kernel

private theorem endpoint_absent {A : Finset ℕ} (h : IsExceptionalSet A)
    (hi : A.max' h.nonempty ≤ 177802) {p i : ℕ}
    (hp : p.Prime) (test : RowForbids 177802 p i i) : i*p ∉ A := by
  have b : ∀ a ∈ A, 0 < a ∧ a ≤ 177802 :=
    fun a ha => ⟨lt_of_lt_of_le (by decide) (h.two_le _ ha), (A.le_max' _ ha).trans hi⟩
  exact fun hit => row_excludes b h.sum_inv_eq_one hp test hit hit

/-- Two edges propagate forced hits onto a single shortened internal row. -/
theorem high_path_false {A : Finset ℕ} (h : IsExceptionalSet A)
    (lo : 125508 ≤ A.max' h.nonempty) (hi : A.max' h.nonempty ≤ 177802)
    (sub : cofactorSet A 10459 ⊆ highRow 157516 177802 10459) : False := by
  have min : A.min' h.nonempty ≤ 73213 := by
    have b := (Scheme3.min_transcendental_sandwich h).2
    have x := (lt_div_iff₀' (Real.exp_pos 1)).mpr b
    have y := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ A.max' h.nonempty)
        (by norm_num : (0:ℝ)<5/2) (show (5/2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
    have z : (A.max' h.nonempty : ℝ) ≤ 177802 := by exact_mod_cast hi
    exact_mod_cast (show (A.min' h.nonempty : ℝ) ≤ 73213 by linarith)
  have left : 73214 ∉ A :=
    endpoint_absent h hi (p:=36607) (i:=2) (by norm_num) (by decide +kernel)
  have right : 125507 ∉ A :=
    endpoint_absent h hi (p:=125507) (i:=1) (by norm_num) (by decide +kernel)
  exact highRow_excludes h (by norm_num : Nat.Prime 10459) hi sub row10459
    ((h.gap_le_two 73213 min (by omega)).resolve_right left)
    ((h.gap_le_two 125507 (by omega) (by omega)).resolve_left right)

theorem conditional_interval {A : Finset ℕ} (h : IsExceptionalSet A)
    (lo : 157516 ≤ A.max' h.nonempty) (hi : A.max' h.nonempty ≤ 177802)
    (cut : 332*A.max' h.nonempty < 1000*A.min' h.nonempty) : False :=
  high_path_false h (by omega) hi (highRow_subset h (by decide) lo hi cut)

/-- At this scale the independent lower edge also certifies the cutoff. -/
theorem forced_first {A : Finset ℕ} (h : IsExceptionalSet A)
    (lo : 59054 ≤ A.max' h.nonempty) (hi : A.max' h.nonempty ≤ 177802) :
    59053 < A.min' h.nonempty ∧ 332*A.max' h.nonempty < 1000*A.min' h.nonempty := by
  have a : 59053 ∉ A :=
    endpoint_absent h hi (p:=59053) (i:=1) (by norm_num) (by decide +kernel)
  have b : 59054 ∉ A :=
    endpoint_absent h hi (p:=29527) (i:=2) (by norm_num) (by decide +kernel)
  have lower : 59053 < A.min' h.nonempty := by
    by_contra! bad
    exact (h.gap_le_two 59053 bad lo).elim a b
  exact ⟨lower,by omega⟩

theorem exclude_125508_177802 {M : ℕ} (lo : 125508 ≤ M) (hi : M ≤ 177802) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,h,rfl⟩
  obtain ⟨first,cut⟩ := forced_first h (by omega) hi
  by_cases large : 157516 ≤ A.max' h.nonempty
  · exact conditional_interval h large hi cut
  apply high_path_false h lo hi
  intro j hj
  have hit := (mem_cofactorSet (by decide : 0 < 10459)).mp hj
  have lower := A.min'_le _ hit
  have upper := (A.le_max' _ hit).trans hi
  change j ∈ Icc 6 16
  exact mem_Icc.mpr (by omega)

/-- The low edge alone rules out smaller maxima. This also connects
the new path to the previous interval ending at 100000. -/
theorem exclude_59054_177802 {M : ℕ} (lo : 59054 ≤ M) (hi : M ≤ 177802) :
    ¬ ExceptionalMax M := by
  by_cases large : 125508 ≤ M
  · exact exclude_125508_177802 large hi
  rintro ⟨A,h,rfl⟩
  have lower : (59053:ℝ) < A.min' h.nonempty := by
    exact_mod_cast (forced_first h lo hi).1
  have x := (lt_div_iff₀' (Real.exp_pos 1)).mpr (Scheme3.min_transcendental_sandwich h).2
  have y := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ A.max' h.nonempty)
    (by norm_num : (0:ℝ)<5/2) (show (5/2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
  have z : (A.max' h.nonempty : ℝ) < 125508 := by exact_mod_cast (lt_of_not_ge large)
  linarith

/- Independent comparison with the full Scheme 9 cofactor range 1..13.
The two marks 6 and 12 are each possible, but never simultaneously. -/
set_option maxRecDepth 48000 in
private theorem row11941 : RowForbids 167173 11941 12 6 := by
  intro S hs hi hj
  let R := ((Icc 1 (167173/11941)).erase 12).erase 6
  have test : ∀ T ∈ R.powerset,
      ¬ 11941 ∣ cofactorNumerator (167173/11941) (insert 12 (insert 6 T)) := by
    dsimp [R]
    decide +kernel
  have sub : (S.erase 12).erase 6 ⊆ R :=
    erase_subset_erase _ (erase_subset_erase _ (mem_powerset.mp hs))
  have eq : insert 12 (insert 6 ((S.erase 12).erase 6)) = S := by
    ext k
    simp only [mem_insert,mem_erase]
    grind
  have no := test _ (mem_powerset.mpr sub)
  rwa [eq] at no

theorem full_path : IsPrimePropagationWitness 167173 [71647,11941,143291]
    {71646,143291} := by
  apply IsPrimePropagationWitness.close (m:=71646) (p:=71647) (i:=1) (x:=6*11941)
    (by norm_num) (by decide +kernel) (by norm_num [Connects])
  apply BlockedPath.prepend (m:=143291) (E:=∅) (p:=11941) (i:=12) (j:=6)
    (x:=1*143291) (by norm_num) row11941 (by norm_num [Connects])
  exact BlockedPath.terminal (p:=143291) (j:=1) (by norm_num) (by decide +kernel)

theorem full_path_interval {M : ℕ} (lo : 143292 ≤ M) (hi : M ≤ 167173) :
    ¬ ExceptionalMax M := by
  refine path_excludes_interval full_path ?_ lo hi
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  have r : (71646:ℝ) ≤ m := by exact_mod_cast (show 71646 ≤ m by omega)
  constructor
  · have z := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 167173)
      (by norm_num : (0:ℝ)<5/2) (show (5/2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
    norm_num at z
    linarith
  · omega

end Erdos287.Scheme10HighRow
