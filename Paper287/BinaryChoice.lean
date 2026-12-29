import Paper287.EvenReserve
import Paper287.PrimeBand
import Paper287.OddDense

/-!
# Choosing all binary clearing sites inside the middle half

For each allowable exponent i, scale the open middle interval by 2^(-i).
A divisor of the odd lattice in a multiplicative interval of ratio 3/2
then gives the required cofactor. The lower endpoint is shifted by one
before division to make the integer inequalities strict.
-/

noncomputable section
namespace Paper287.BinaryChoice

open Finset Filter Paper287.Rounded Paper287.Schedule

variable {L M Y : ℕ}

def Middle (L M : ℕ) (V : Finset ℕ) : Prop :=
  ∀ n ∈ V, M + 3*L < 4*n ∧ 4*n < 3*M + L

theorem cap_small (hm : 20^12 ≤ M) {i : ℕ} (hi : i ≤ cap M 2) :
    20 * 2^i ≤ M := by
  have hM : 40 ≤ M := by omega
  by_cases h : 2 ≤ i
  · have hs : (2^i)^12 ≤ M^11 := by
      unfold cap at hi
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i*12 ≤ Nat.log 2 (M^11) by omega)).trans
        (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : M ≠ 0)))
    apply (Nat.pow_le_pow_iff_left (by decide : (12:ℕ) ≠ 0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul hm hs).trans_eq (by rw [pow_succ M 11, mul_comm])
  · exact (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show i ≤ 1 by omega))).trans hM

private theorem select_site
    (dense : ∀ {x : ℝ}, 5 ≤ x → x ≤ (oddLcm Y : ℝ)/5 →
      ∃ u : ℕ, u ∣ oddLcm Y ∧ x ≤ u ∧ (u : ℝ) ≤ 3*x/2)
    (hm : 20^12 ≤ M) (hL : 7*L + 3 < 3*M) (hq : M^2 ≤ oddLcm Y)
    {i : ℕ} (hi : i ≤ cap M 2) :
    ∃ u : ℕ, u ∣ oddLcm Y ∧ M + 3*L < 4*(2^i*u) ∧ 4*(2^i*u) < 3*M + L := by
  let d := (2:ℕ)^i
  let x := ((M:ℝ) + 3*L + 1) / (4*d)
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (by unfold d; positivity)
  have hd' : 1 ≤ (d:ℝ) := by
    exact_mod_cast (show 1 ≤ d from Nat.one_le_iff_ne_zero.mpr (by unfold d; positivity))
  have h₁ : 20 * (d:ℝ) ≤ M := by exact_mod_cast cap_small hm hi
  have h₂ : 7*(L:ℝ) + 3 < 3*M := by exact_mod_cast hL
  have h₃ : 5*(M:ℝ) ≤ oddLcm Y := by
    have h4 : 5*M ≤ M^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast h4.trans hq
  have hx : 5 ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity : 0 < 4*(d:ℝ))]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hu : x ≤ (oddLcm Y : ℝ)/5 := by
    apply le_trans (b := (M:ℝ)) _ (by linarith)
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) M),
      Nat.cast_nonneg (α := ℝ) L]
  obtain ⟨u,hdiv,ha,hb⟩ := dense hx hu
  have he : x * (4*d) = (M:ℝ) + 3*L + 1 := div_mul_cancel₀ _ (by positivity)
  have h₄ : (M:ℝ) + 3*L < 4*(d*u:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right ha hd.le]
  have h₅ : 4*(d*u:ℝ) < 3*(M:ℝ) + L := by
    linarith [mul_le_mul_of_nonneg_right hb hd.le]
  exact ⟨u,hdiv,by exact_mod_cast h₄,by exact_mod_cast h₅⟩

/-- Simultaneous selection for a finite grid of sufficient size. -/
theorem exists_reserve (hy : 23 ≤ Y)
    (hm : 20^12 ≤ M) (hL : 7*L + 3 < 3*M) (hq : M^2 ≤ oddLcm Y) :
    ∃ V, EvenReserve.Valid L M Y V ∧ Middle L M V := by
  have select (i : ℕ) (hi : i ≤ cap M 2) := select_site (OddDense.dense hy) hm hL hq hi
  choose! u hu using select
  let V := (Icc 1 (cap M 2)).image (fun i => 2^i * u i)
  have mid : Middle L M V := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact (hu i (mem_Icc.mp hi).2).2
  refine ⟨V,⟨?_,?_,?_⟩,mid⟩
  · intro n hn
    have h := mid n hn
    refine ⟨mem_Ioo.mpr (by omega),?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_left
      (dvd_pow_self 2 (Nat.ne_of_gt (mem_Icc.mp hi).1)) _)
  · intro i lo hi
    exact ⟨u i,(hu i hi).1,mem_image.mpr ⟨i,mem_Icc.mpr ⟨lo,hi⟩,rfl⟩⟩
  · exact card_image_le.trans (by simp [Nat.card_Icc])

private theorem lower_room {ρ : ℝ} (lo : Real.exp 1 < ρ) (hm : 20^12 ≤ M) :
    7*lower ρ M + 3 < 3*M := by
  have hr : 5/2 < ρ := by linarith [Real.exp_one_gt_d9]
  have hpos : 0 < ρ := by linarith
  have h1 : (lower ρ M : ℝ) * ρ ≤ M :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity))
  have h2 : (20:ℝ) ≤ M := by exact_mod_cast (show 20 ≤ M by omega)
  have h3 := mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg (α := ℝ) (lower ρ M))
  have h4 : 7 * (lower ρ M : ℝ) + 3 < 3*M := by linarith
  exact_mod_cast h4

/-- The binary reserve exists for every sufficiently large size in the paper. -/
theorem eventual {ρ : ℝ} (lo : Real.exp 1 < ρ) :
    ∀ᶠ M in atTop, ∃ V,
      EvenReserve.Valid (lower ρ M) M (paperY M) V ∧ Middle (lower ρ M) M V := by
  filter_upwards [paperY_bounds,PrimeBand.grows.eventually (eventually_ge_atTop 23),
    eventually_ge_atTop (20^12)] with M h hg hm
  have hy : 23 ≤ paperY M := Nat.le_floor
    (show ((23 : ℕ) : ℝ) ≤ PrimeBand.cut M by simpa using hg)
  exact exists_reserve hy hm (lower_room lo hm) h.2

end Paper287.BinaryChoice

end
