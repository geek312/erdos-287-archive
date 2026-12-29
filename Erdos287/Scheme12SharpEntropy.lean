import Erdos287.Scheme12LongBands
import Erdos287.Scheme12Geometric
import Erdos287.Scheme12Packing
import Erdos287.Scheme12Bands
import Erdos287.Scheme12WeightedLoss

namespace Erdos287.Scheme12SharpEntropy
open Finset Filter Real Scheme11Truncation Scheme12Packing
open scoped Classical
noncomputable section

theorem gain : 0 < 1 - 2*exp (-1) := by
  rw [exp_neg,← div_eq_mul_inv]
  exact sub_pos.mpr ((div_lt_one (exp_pos 1)).mpr (by linarith [exp_one_gt_d9]))

theorem mass_from_bands
    (bands : ∀ {a b t : ℝ}, exp (-1) < a → a < b → b ≤ 1 → 0 < t → t < 1 →
      ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ, Band M a b t H)
    {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ, Loss M (c*v M) H := by
  let t := (1+c)/2
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := by unfold t; linarith
  have hct : c < t*t := by unfold t; nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]
  obtain ⟨n,b,hb,hb0,hbn,h1,h2⟩ := Scheme12Geometric.partition ht ht1
  have all : ∀ᶠ M : ℕ in atTop, ∀ i ∈ range n, ∃ H : Finset ℕ, Band M (b i) (b (i+1)) t H := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    exact bands (hb0.trans_le (hb.monotone (Nat.zero_le i))) (hb (Nat.lt_succ_self _))
      ((hb.monotone (show i+1 ≤ n from mem_range.mp hi)).trans_eq hbn) ht ht1
  have mt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have near := v_scales.2.2.eventually_lt_const ((one_lt_div hc).mpr hct)
  filter_upwards [all,near,scales 0,mt.eventually_ge_atTop (1/(b 0-exp (-1))),
    eventually_gt_atTop 0] with M hM hnear hs hbig hm
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have hr := hs.2.2.2.2.1
  have gap : exp (-1)*M + 1 ≤ b 0*M := by
    linarith [(div_le_iff₀ (sub_pos.mpr hb0)).mp hbig]
  choose! H hH using hM
  obtain ⟨hi,hx,hy,hd⟩ := pack hm' hr ht hb hb0 hbn gap h1 h2 hH
  have lt : c*v M < t*t*rate M := by
    have z := (div_lt_div_iff₀ hr hc).mp hnear
    rwa [mul_comm c]
  exact ⟨_,hi,lt.le.trans hx,(mul_le_mul_of_nonneg_left lt.le (mul_nonneg gain.le hm'.le)).trans hy,hd⟩

theorem short_omissions {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ, Loss M (c*v M) H :=
  mass_from_bands (fun ha hb hu ht ht1 => Scheme12Bands.band_holes ha hb hu ht ht1) hc hu

theorem sharp_omissions {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ, Loss M (c*v M) H :=
  mass_from_bands (fun ha hb hu ht ht1 => Scheme12LongBands.band_holes ha hb hu ht ht1) hc hu

theorem sharp_reciprocal_mass {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∃ H : Finset ℕ,
      (∀ n ∈ H, exp (-1)*M + 1 ≤ (n:ℝ) ∧ n ≤ M) ∧
      (1-ε)*(log (log M) + log (log (log M))) / log M ≤ (∑ n ∈ H, (1:ℝ)/n) ∧
      ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M → Disjoint H A := by
  let c := max (1-ε) (1/2)
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hu : c < 1 := max_lt (by linarith) (by norm_num)
  filter_upwards [sharp_omissions hc hu,v_scales.2.1.eventually_gt_atTop 0] with M holes hp
  have vp : 0 < v M := pos_of_mul_pos_right hp (Nat.cast_nonneg _)
  obtain ⟨H,hi,hx,_,hs⟩ := holes
  refine ⟨H,hi,?_,hs⟩
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) vp.le).trans hx

theorem unconditional_sharp_entropy_envelope {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : IsExceptionalSet A, A.max' h.nonempty = M →
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-(1-ε)*v M) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*(1-ε)*v M := by
  let d := max (1-ε) (1/2)
  let c := (1+d)/2
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hd1 : d < 1 := max_lt (by linarith) (by norm_num)
  have hdc : d < c := by unfold c; linarith
  have hc : c < 1 := by unfold c; linarith
  obtain ⟨hv,hmv,_⟩ := v_scales
  filter_upwards [sharp_omissions (hd.trans hdc) hc,
    Scheme12WeightedLoss.weighted_loss hv hmv hd hdc hc, hmv.eventually_gt_atTop 0]
    with M holes hw hp A h hm
  have vp : 0 < v M := pos_of_mul_pos_right hp (Nat.cast_nonneg _)
  obtain ⟨H,hi,hx,hy,hs⟩ := holes
  have hy' : (1-2*exp (-1))*c*M*v M ≤ ∑ n ∈ H, (1-exp (-1)*M/(n:ℝ)) :=
    (le_of_eq (by ring : (1-2*exp (-1))*c*M*v M = (1-2*exp (-1))*M*(c*v M))).trans hy
  obtain ⟨ha,hk⟩ := hw H hi hx hy' A h hm (hs A h hm)
  have du : 1-ε ≤ d := le_max_left _ _
  exact ⟨ha.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right du vp.le) _) (exp_pos _).le),
    hk.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left du gain.le) vp.le) _)⟩

end
end Erdos287.Scheme12SharpEntropy
