import verification.Scheme13MassBands

/-! Generalize the pair count of Scheme 3 and quadratic inequality of
Scheme 9 to segments carrying arbitrary real reciprocal mass. -/
namespace Erdos287.Scheme13Segment
open Finset Real Scheme2
open private log_strict step_majorant from Erdos287.Scheme9GRHIsolatedScales
noncomputable section
set_option maxHeartbeats 1250000

structure Segment (A : Finset ℕ) : Prop where
  nonempty : A.Nonempty
  two_le : ∀ a ∈ A, 2 ≤ a
  gap_le_two : ∀ m : ℕ, A.min' nonempty ≤ m → m < A.max' nonempty → m ∈ A ∨ m+1 ∈ A

theorem pair_weight_bounds {A : Finset ℕ} (hA : Segment A)
    (f : ℕ → ℝ) (dec : ∀ m, A.min' hA.nonempty ≤ m → f (m+1) ≤ f m) :
    let a := A.min' hA.nonempty
    let M := A.max' hA.nonempty
    let total := 2 * (∑ m ∈ A, f m) - f a - f M
    (∑ m ∈ Ioc a M, f m) + (∑ m ∈ unitStepFinset A, f m) ≤ total ∧
    total ≤ (∑ m ∈ Ioc a M, f m) + f a - f M +
      (∑ m ∈ unitStepFinset A, f (m+1)) := by
  intro a M total
  let g (m : ℕ) := if m ∈ A then f m else 0
  have amin : a ∈ A := A.min'_mem _
  have amax : M ∈ A := A.max'_mem _
  have le : a ≤ M := A.min'_le _ amax
  have left : (Ico a M).filter (· ∈ A) = A.erase M := by
    ext m
    simp only [mem_filter,mem_Ico,mem_erase]
    exact ⟨fun ⟨⟨_,lt⟩,mem⟩ => ⟨lt.ne,mem⟩,
      fun ⟨ne,mem⟩ => ⟨⟨A.min'_le _ mem,lt_of_le_of_ne (A.le_max' _ mem) ne⟩,mem⟩⟩
  have steps : (Ico a M).filter (· ∈ unitStepFinset A) = unitStepFinset A := by
    ext m
    rw [mem_filter]
    refine and_iff_right_of_imp ?_
    intro hm
    obtain ⟨hl,hr⟩ := mem_filter.mp hm
    exact mem_Ico.mpr ⟨A.min'_le _ hl,A.le_max' _ hr⟩
  have shift (F : ℕ → ℝ) :
      (∑ m ∈ Ico a M, F (m+1)) - (∑ m ∈ Ico a M, F m) = F M - F a := by
    rw [← sum_sub_distrib, sum_Ico_sub _ le]
  have single : (∑ m ∈ Ico a M, g m) = (∑ m ∈ A, f m) - f M := by
    dsimp [g]
    rw [← sum_filter, left, sum_erase_eq_sub amax]
  have double : (∑ m ∈ Ico a M, (g m + g (m+1))) = total := by
    have telescoped := shift g
    rw [show g M = f M by simp [g,amax], show g a = f a by simp [g,amin]] at telescoped
    rw [sum_add_distrib]
    dsimp [total]
    linarith only [single,telescoped]
  have right : (∑ m ∈ Ico a M, f (m+1)) = ∑ m ∈ Ioc a M, f m := by
    rw [sum_Ico_add' f a M 1]
    congr 1
    ext m
    simp only [mem_Ico,mem_Ioc]
    omega
  have bounds (m : ℕ) (hm : m ∈ Ico a M) :
      f (m+1) + (if m ∈ unitStepFinset A then f m else 0) ≤ g m + g (m+1) ∧
      g m + g (m+1) ≤ f m + (if m ∈ unitStepFinset A then f (m+1) else 0) := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hm
    have cover := hA.gap_le_two m lo hi
    by_cases hl : m ∈ A
    · by_cases hr : m+1 ∈ A
      · simp [g,unitStepFinset,hl,hr,add_comm]
      · simp [g,unitStepFinset,hl,hr,dec m lo]
    · have hr := cover.resolve_left hl
      simp [g,unitStepFinset,hl,hr,dec m lo]
  have lower := sum_le_sum (s := Ico a M) fun m hm => (bounds m hm).1
  have upper := sum_le_sum (s := Ico a M) fun m hm => (bounds m hm).2
  rw [double,sum_add_distrib,← sum_filter,steps,right] at lower
  rw [double,sum_add_distrib,← sum_filter,steps] at upper
  refine ⟨lower,?_⟩
  rw [← right]
  linarith only [shift f,upper]

theorem identity
    {A : Finset ℕ} (hA : Segment A) :
    A.min' hA.nonempty + 2 * (A.card - 1) = A.max' hA.nonempty + unitSteps A := by
  obtain ⟨lower,upper⟩ := pair_weight_bounds hA (fun _ => 1) (fun _ _ => le_rfl)
  have le := A.min'_le _ (A.max'_mem hA.nonempty)
  have hc := card_pos.mpr hA.nonempty
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.cast_sub le] at lower upper
  unfold unitSteps
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ A.card from hc)]
  push_cast
  linarith only [lower,upper]

theorem reciprocal_decreases {A : Finset ℕ} (hA : Segment A)
    (m : ℕ) (lo : A.min' hA.nonempty ≤ m) : (1:ℝ) / (m+1) ≤ (1:ℝ) / m := by
  have pos := (hA.two_le _ (A.min'_mem hA.nonempty)).trans lo
  exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m by omega)) (by linarith)

theorem harmonic_unitStep_upper
    {A : Finset ℕ} (hA : Segment A) :
    2 * (∑ m ∈ A, (1:ℝ)/m) ≤ (2 : ℝ) / (A.min' hA.nonempty) +
      (∑ m ∈ Finset.Ioc (A.min' hA.nonempty) (A.max' hA.nonempty), (1 : ℝ) / m) +
      (∑ m ∈ unitStepFinset A, (1 : ℝ) / (m + 1)) := by
  have upper := (pair_weight_bounds hA (fun m => 1 / m)
    (fun m lo => by push_cast; exact reciprocal_decreases hA m lo)).2
  simp only [Nat.cast_add,Nat.cast_one] at upper
  simp only [div_eq_mul_inv,one_mul] at upper ⊢
  linarith only [upper]

theorem quadratic {A : Finset ℕ} {w : ℝ} (ha : Segment A)
    (mass : w ≤ ∑ m ∈ A, (1:ℝ)/m) :
    let a := (A.min' ha.nonempty : ℝ)
    let M := (A.max' ha.nonempty : ℝ)
    Real.exp (2*w) * (a-1)^2 < M*(2*(a-1)+2*A.card-M) := by
  let a := A.min' ha.nonempty
  let M := A.max' ha.nonempty
  let U := unitSteps A
  have al : 2 ≤ a := ha.two_le _ (A.min'_mem _)
  have am : a ≤ M := A.min'_le _ (A.max'_mem _)
  have steps := step_majorant (a:=a) (unitStepFinset A)
    (fun n hn => A.min'_le _ (mem_filter.mp hn).1)
  have upper := harmonic_unitStep_upper ha
  have h : 2*w < Real.log ((M:ℝ)/((a:ℝ)-1)) +
      Real.log (((a+U:ℕ):ℝ)/((a:ℝ)-1)) := by
    refine lt_of_le_of_lt ?_ (add_lt_add (log_strict al am) (log_strict al (Nat.le_add_right a U)))
    dsimp [a,M,U,unitSteps] at *
    rw [show (2:ℝ)/(A.min' ha.nonempty : ℝ) = 1/(A.min' ha.nonempty : ℝ)+1/(A.min' ha.nonempty : ℝ) by ring] at upper
    linarith only [upper,steps,mass]
  have haR : (1:ℝ) < a := by exact_mod_cast (show 1<a by omega)
  have ap : (0:ℝ) < (a:ℝ)-1 := by linarith
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have up : (0:ℝ)<(a+U:ℕ) := by exact_mod_cast (show 0<a+U by omega)
  rw [← Real.log_mul (by positivity) (by positivity), div_mul_div_comm, ← pow_two] at h
  have result := (lt_div_iff₀ (pow_pos ap _)).mp ((Real.lt_log_iff_exp_lt (by positivity)).mp h)
  have identity : (a:ℝ)+2*(A.card:ℝ) = (M:ℝ)+U+2 := by
    have step : a + 2*(A.card-1) = M + U := identity ha
    have pos := card_pos.mpr ha.nonempty
    exact_mod_cast (show a + 2*A.card = M+U+2 by omega)
  rw [Nat.cast_add,show (a:ℝ)+U = 2*((a:ℝ)-1)+2*A.card-M by linarith] at result
  exact result

end
end Erdos287.Scheme13Segment
