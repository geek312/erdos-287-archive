import Erdos287PrimeTheory.ShiftedMinorArcs
import Erdos287PrimeTheory.Sieve.RoughParameters

namespace Erdos287PrimeTheory.ShiftedPairVariance
open Finset Filter Real
open scoped Classical
noncomputable section

private theorem twin_le_one : ErdosSeriesLimit.twinPrimeConstant ≤ 1 := by
  apply le_of_tendsto_of_tendsto RoughSieve.twin_product_limit tendsto_const_nhds
  filter_upwards with z
  change (Erdos287RefinedConstants.product z : ℝ) ≤ 1
  suffices Erdos287RefinedConstants.product z ≤ 1 by exact_mod_cast this
  unfold Erdos287RefinedConstants.product
  apply Finset.prod_le_one
  · intro p hp
    have low := (mem_Icc.mp (mem_filter.mp hp).1).1
    have two : (2:ℚ) ≤ p := by exact_mod_cast (show 2≤p by omega)
    have one : (1:ℚ)≤(p:ℚ)-1 := by linarith
    unfold Erdos287RefinedConstants.factor
    exact sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ one) (by positivity))
  · intro p _
    unfold Erdos287RefinedConstants.factor
    exact sub_le_self _ (by positivity)

/-- Indexing the central odd shifts h by m=(h+1)/2. -/
def centralIndices (N : ℕ) : Finset ℤ :=
  (Icc (-(N:ℤ)) N).filter fun m => |((2*m-1:ℤ):ℝ)| ≤ (N:ℝ)/4

private theorem index_mem {N : ℕ} (hN : 1≤N) {m : ℤ}
    (h : |((2*m-1:ℤ):ℝ)|≤(N:ℝ)/4) : m ∈ centralIndices N := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ?_,h⟩
  have wide := h.trans (show (N:ℝ)/4≤N by linarith [Nat.cast_nonneg (α:=ℝ) N])
  obtain ⟨lo,hi⟩ := abs_le.mp wide
  have left : -(N:ℤ) ≤ 2*m-1 := by exact_mod_cast lo
  have right : 2*m-1 ≤ (N:ℤ) := by exact_mod_cast hi
  omega

/-- A uniform major-arc lower bound and the checked minor-arc estimate
leave at most O_A(N/log^A N) exceptional odd shifts in the central band. -/
theorem central_shifts_of_major_lower (A : ℕ)
    (hmain : ∀ᶠ N : ℕ in atTop, ∀ h : ℤ, Odd h → |(h:ℝ)| ≤ (N:ℝ)/4 →
      (N:ℝ)/3 ≤ (MajorArcMainTerm N (majorArcs N (2*((A+2)+3)+2)) h).re) :
    ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℤ,
      (E.card:ℝ) ≤ (144*4016^2:ℝ)*N/(log N)^A ∧
      ∀ h : ℤ, Odd h → |(h:ℝ)|≤(N:ℝ)/4 → h∉E →
        ErdosSeriesLimit.twinPrimeConstant/4*N ≤ W_shift N h ∧
        ErdosSeriesLimit.twinPrimeConstant/16*N/(log N)^2 ≤ pairCount N h := by
  let B := 2*((A+2)+3)+2
  filter_upwards [hmain,eventually_minor_arc_prime_sum (A+2),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with N main minor hL hN
  let L := log (N:ℝ)
  change 1≤L at hL
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have lp : 0<L := by linarith
  let E := (centralIndices N).filter fun m => W_shift N (2*m-1) < (N:ℝ)/4
  have b := exceptional_shifts N (measurable_majorArcs N B) (by positivity : 0≤4016*N/L^(A+2))
    (by positivity : 0<(N:ℝ)/12) minor (centralIndices N)
    (T:=(N:ℝ)/4) (fun m hm => by
      have h := main (2*m-1) ⟨m-1,by ring⟩ (mem_filter.mp hm).2
      linarith only [h])
  change (E.card:ℝ) * ((N:ℝ)/12)^2 ≤ (4016*N/L^(A+2))^2*((N:ℝ)*L^2) at b
  have ecard : (E.card:ℝ) ≤ (144*4016^2:ℝ)*N/L^A := by
    have cap : L^2*L^A ≤ (L^(A+2))^2 := by
      rw [←pow_add,←pow_mul]
      exact pow_le_pow_right₀ hL (by omega)
    calc
      _ ≤ ((4016*N/L^(A+2))^2*((N:ℝ)*L^2))/((N:ℝ)/12)^2 :=
        (le_div_iff₀ (by positivity)).mpr b
      _ = ((144*4016^2:ℝ)*N*L^2)/(L^(A+2))^2 := by field_simp; ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left cap (show 0≤(144*4016^2:ℝ)*N by positivity)]
  refine ⟨E.image (fun m => 2*m-1), ?_, ?_⟩
  · exact (Nat.cast_le.mpr card_image_le).trans ecard
  · intro h oddh center outside
    obtain ⟨k,hk⟩ := oddh
    let m := k+1
    have he : h=2*m-1 := by dsimp [m]; omega
    have hm : m ∈ centralIndices N := index_mem (by omega) (he ▸ center)
    have lower : (N:ℝ)/4 ≤ W_shift N h := by
      by_contra! low
      exact outside (mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,he ▸ low⟩,he.symm⟩)
    have cn := mul_le_mul_of_nonneg_right twin_le_one np.le
    have cnt := W_shift_le_pairCount hN h
    constructor
    · linarith only [cn,lower]
    · apply (div_le_iff₀ (pow_pos lp 2)).mpr
      change _ ≤ (pairCount N h:ℝ)*L^2
      change W_shift N h ≤ (pairCount N h:ℝ)*(2*L^2) at cnt
      linarith only [cnt,lower,cn,np.le]

end
end Erdos287PrimeTheory.ShiftedPairVariance