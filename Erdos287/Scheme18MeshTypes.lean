import Erdos287.Scheme18MeshBins
import Erdos287.Scheme18WitnessTrim
namespace Erdos287.Scheme18Witness
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

variable {i j X : ℕ} {v : Tuple}

def live (X i : ℕ) := (factorizations 8 (i+1)).filter (fun v => weight X v ≠ 0)
def boxes (X j : ℕ) := (interior X j).biUnion
  (fun i => (live X i).image (key (meshCut X j)))

theorem factor_pos (hv : v ∈ live X i) (k : Fin 8) : 0 < v k := by
  have e := fact_product (mem_filter.mp hv).1
  apply Nat.pos_of_ne_zero
  intro h
  have : ∏ k, v k = 0 := prod_eq_zero (mem_univ _) h
  omega

theorem rough_factors (hi : i ∈ interior X j) (hv : v ∈ live X i)
    (k : Fin 8) (p : ℕ) (hp : p.Prime) (pd : p ∣ v k) :
    roughCut X < p := by
  apply (mem_filter.mp hi).2 p hp
  rw [← fact_product (mem_filter.mp hv).1]
  exact pd.trans (dvd_prod_of_mem _ (mem_univ _))

theorem size_lower {J : ℕ} (b : wide X J) (xp : 1 < X) (jp : 1 ≤ J)
    (n : X/J < i+1) (hv : v ∈ live X i) :
    25*log X ≤ 26 * size J (key J v) := by
  have near : X < (i+1)*J := (Nat.div_lt_iff_lt_mul jp).mp n
  have xr := Nat.cast_pos (α:=ℝ) |>.mpr (show 0 < X by omega)
  have h := Real.log_le_log xr (y:=(↑(i+1:ℕ):ℝ)*J) (by exact_mod_cast near.le)
  rw [Real.log_mul (by positivity) (by positivity),←fact_product (mem_filter.mp hv).1,
    Nat.cast_prod,Real.log_prod (fun k _ => (Nat.cast_pos.mpr (factor_pos hv k)).ne')] at h
  have z := Finset.sum_le_sum (s:=univ) fun k _ => (endpoint_log jp (factor_pos hv k)).2.le
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at z
  push_cast at z
  unfold wide at b
  unfold size
  linarith

def typed (X j : ℕ) (b : Tuple) (ρ : ℝ) : Prop :=
  let a := coeff (meshCut X j) b
  Scheme7.BoxI univ a (fun i => 4 ≤ i.val) ρ ∨ Scheme7.BoxII univ a (1-3*ρ) (29/100)

theorem box_type {β α t q ξ : ℝ} (p : Strip β α t) (d : Domain β α t q ξ)
    (xp : 1 < X) (jp : 1 ≤ meshCut X j) (w : wide X (meshCut X j))
    {b : Tuple} (hb : b ∈ boxes X j) : typed X j b (σ β α t ξ) := by
  obtain ⟨i,hi,hv0⟩ := mem_biUnion.mp hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hv0
  have ik := mem_sdiff.mp (mem_filter.mp hi).1
  have n : X / meshCut X j < i+1 := by
    by_contra! h
    exact ik.2 (mem_filter.mpr ⟨ik.1,Or.inr (Or.inl h)⟩)
  let J := meshCut X j
  have s := size_lower w xp jp n hv
  have sl : 0 < size J (key J v) := by
    have h := log_pos (show 1 < (X:ℝ) by exact_mod_cast xp)
    unfold J
    linarith
  apply Scheme15Poly.partition p d
  · intro k _
    exact div_nonneg (log_nonneg (one_le_pow₀ (ratio_pos jp).le)) sl.le
  · unfold coeff
    rw [← sum_div]
    exact div_self sl.ne'
  · intro k _ h
    apply Scheme8.hb4_normalized_cap sl s
    have r := truncated_support (show 1≤X by omega) (mem_filter.mp hv).2 (i:=k) (lt_of_not_ge h)
    have u := log_le_log (Nat.cast_pos.mpr (factor_pos hv k)) r
    rw [log_rpow (by positivity)] at u
    linarith [(endpoint_log jp (factor_pos hv k)).1]

theorem boxes_classified {β α t : ℝ} (p : Strip β α t) (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ b ∈ boxes X j, ∀ q ξ : ℝ, Domain β α t q ξ →
      typed X j b (σ β α t ξ) := by
  filter_upwards [eventual_width j] with X h
  exact fun _ hb _ _ d => box_type p d h.1 h.2.1 h.2.2 hb

end
end Erdos287.Scheme18Witness

