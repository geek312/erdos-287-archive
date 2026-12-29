import Mathlib

namespace Erdos287GapTheory.AffineSieve
open Finset

noncomputable def harmonicPrefix (P n : ℕ) : ℝ :=
  ∑ i ∈ (range n).filter (P.Coprime ·), (i:ℝ)⁻¹
noncomputable def harmonicBlock (P b : ℕ) : ℝ :=
  ∑ i ∈ (range P).filter (P.Coprime ·), ((P*b+i:ℕ):ℝ)⁻¹
noncomputable def residueDensity (P : ℕ) : ℝ := P.totient/P

private theorem prefix_mono (P : ℕ) : Monotone (harmonicPrefix P) := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_mono h))
    (fun i _ _ => by positivity)

private theorem prefix_add_block (P b : ℕ) :
    harmonicPrefix P (P*(b+1)) = harmonicPrefix P (P*b) + harmonicBlock P b := by
  simp only [harmonicPrefix,harmonicBlock,sum_filter,Nat.mul_succ,sum_range_add]
  simp only [Nat.coprime_mul_left_add_right]

private theorem residue_bounds {P : ℕ} (hp : 0<P) :
    0 ≤ residueDensity P ∧ residueDensity P ≤ 1 := by
  refine ⟨by unfold residueDensity; positivity,?_⟩
  exact (div_le_one (by exact_mod_cast hp : (0:ℝ)<P)).mpr (by exact_mod_cast Nat.totient_le P)

private theorem block_bounds {P b : ℕ} (hp : 0<P) (hb : 0<b) :
    residueDensity P/(b+1) ≤ harmonicBlock P b ∧ harmonicBlock P b ≤ residueDensity P/b := by
  let S := (range P).filter (P.Coprime ·)
  have card : S.card = P.totient := rfl
  have p : 0 < (P:ℝ) := by exact_mod_cast hp
  have q : 0 < (b:ℝ) := by exact_mod_cast hb
  have lo (i : ℕ) (hi : i ∈ S) : (((P:ℝ)*(b+1))⁻¹) ≤ ((P*b+i:ℕ):ℝ)⁻¹ := by
    have hn := mem_range.mp (mem_filter.mp hi).1
    have hn' : (i:ℝ) ≤ P := by exact_mod_cast hn.le
    push_cast
    apply inv_anti₀ (by positivity)
    linarith
  have up (i : ℕ) (_ : i ∈ S) : ((P*b+i:ℕ):ℝ)⁻¹ ≤ ((P:ℝ)*b)⁻¹ := by
    push_cast; apply inv_anti₀ (by positivity); linarith [Nat.cast_nonneg (α:=ℝ) i]
  constructor
  · calc
      _ = ∑ _i ∈ S, ((P:ℝ)*(b+1))⁻¹ := by simp [card,residueDensity,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
      _ ≤ _ := sum_le_sum lo
  · calc
      _ ≤ ∑ _i ∈ S, ((P:ℝ)*b)⁻¹ := sum_le_sum up
      _ = _ := by simp [card,residueDensity,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

private theorem prefix_base {P : ℕ} (_hp : 0<P) : harmonicPrefix P P ≤ 1 + Real.log P := by
  have hsub : (range P).filter (P.Coprime ·) ⊆ insert 0 (Icc 1 P) := by
    intro i hi
    have hh := mem_range.mp (mem_filter.mp hi).1
    simp only [mem_insert,mem_Icc]; omega
  calc
    _ ≤ ∑ i ∈ insert 0 (Icc 1 P), (i:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = (harmonic P:ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := harmonic_le_one_add_log P

private theorem full_upper {P : ℕ} (hp : 0<P) (b : ℕ) :
    harmonicPrefix P (P*(b+1)) ≤ 1+Real.log P + residueDensity P*(harmonic b:ℝ) := by
  induction b with
  | zero => simpa using prefix_base hp
  | succ b ih =>
    rw [prefix_add_block,harmonic_succ]
    push_cast
    have hh := (block_bounds hp (Nat.succ_pos b)).2
    push_cast at hh
    simp only [div_eq_mul_inv] at hh ⊢
    linarith

private theorem full_lower {P : ℕ} (hp : 0<P) (b : ℕ) :
    residueDensity P*((harmonic b:ℝ)-1) ≤ harmonicPrefix P (P*b) := by
  induction b with
  | zero => simpa [harmonicPrefix] using (residue_bounds hp).1
  | succ b ih =>
    cases b with
    | zero => simp [harmonicPrefix,Finset.sum_nonneg,inv_nonneg.mpr]
    | succ b =>
      rw [prefix_add_block,harmonic_succ]
      push_cast
      have hh := (block_bounds hp (Nat.succ_pos b)).1
      push_cast at hh
      simp only [div_eq_mul_inv] at hh ⊢
      linarith

/-- A uniform coprime harmonic estimate without dependence on the number of
divisors of P. It holds for every real cutoff, including y smaller than P. -/
theorem periodic_harmonic {P : ℕ} (hp : 0<P) {y : ℝ} (hy : 1≤y) :
    |harmonicPrefix P (⌊y⌋₊+1) - residueDensity P*Real.log y| ≤ 2+Real.log P := by
  let b := ⌊y⌋₊/P
  have hρ := residue_bounds hp
  have hlog := Real.log_nonneg (show (1:ℝ)≤P by exact_mod_cast hp)
  have hy0 : 0≤y := by linarith
  have hfloor := Nat.floor_le hy0
  have h1 : P*b ≤ ⌊y⌋₊ := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have h2 : ⌊y⌋₊ < P*(b+1) := by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self b)
  have hreal : y < (P:ℝ)*(b+1) := by
    have hh := Nat.lt_floor_add_one y
    have hh' : (⌊y⌋₊:ℝ)+1 ≤ (P:ℝ)*(b+1) := by exact_mod_cast h2
    linarith
  have hly : Real.log y ≤ Real.log P + (harmonic b:ℝ) := by
    have hh := Real.log_le_log (by linarith : 0<y) hreal.le
    rw [Real.log_mul (by positivity) (by positivity)] at hh
    have hh' := log_add_one_le_harmonic b
    push_cast at hh'
    linarith
  have hb : (b:ℝ) ≤ y := (by exact_mod_cast Nat.div_le_self ⌊y⌋₊ P : (b:ℝ) ≤ ⌊y⌋₊).trans hfloor
  have hH : (harmonic b:ℝ) ≤ 1+Real.log y := by
    by_cases h : b=0
    · simp [h]; linarith [Real.log_nonneg hy]
    · exact (harmonic_le_one_add_log b).trans (by linarith [Real.log_le_log (by positivity : 0<(b:ℝ)) hb])
  have hU := (prefix_mono P (show ⌊y⌋₊+1 ≤ P*(b+1) by omega)).trans (full_upper hp b)
  have hL := (full_lower hp b).trans (prefix_mono P (show P*b ≤ ⌊y⌋₊+1 by omega))
  have hL' := mul_le_mul_of_nonneg_left hly hρ.1
  have hU' := mul_le_mul_of_nonneg_left hH hρ.1
  have hρlog := mul_le_mul_of_nonneg_right hρ.2 hlog
  rw [abs_le]
  constructor <;> nlinarith

theorem coprime_harmonic_uniform {P : ℕ} {N y : ℝ} (hp : 0<P) (hy : 1≤y)
    (hlog : 1≤Real.log (Real.log N))
    (hP : (P:ℝ) ≤ (Real.log N)^5) :
    |harmonicPrefix P (⌊y⌋₊+1) - residueDensity P*Real.log y| ≤ 7*Real.log (Real.log N) := by
  have h := Real.log_le_log (show 0<(P:ℝ) by exact_mod_cast hp) hP
  rw [Real.log_pow] at h
  exact (periodic_harmonic hp hy).trans (by norm_num at h; linarith)

end Erdos287GapTheory.AffineSieve
