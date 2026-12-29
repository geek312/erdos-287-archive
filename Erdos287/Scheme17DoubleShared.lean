import Erdos287.Scheme17DoubleGcd

/-! With a large divisor d common to s and a residual r factor,
s and the long congruence each supply a saving of 1/d. -/
namespace Erdos287.Scheme17Double
open Finset Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def band (S d : ℕ) := (Ioc S (2*S)).filter (d ∣ ·)

theorem band_card {S d : ℕ} (dp : 0 < d) :
    ((band S d).card:ℝ) ≤ 2*S/(d:ℝ) := by
  have le : (band S d).card ≤ (Icc 1 (2*S/d)).card := by
    apply card_le_card_of_injOn (fun s => s/d)
    · intro s hs
      obtain ⟨hs,dv⟩ := mem_filter.mp hs
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hs
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) dv) dp,
        Nat.div_le_div_right hi⟩
    intro s hs t ht eq
    exact (Nat.mul_div_cancel' (mem_filter.mp hs).2).symm.trans
      ((congrArg (d*·) eq).trans (Nat.mul_div_cancel' (mem_filter.mp ht).2))
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at le
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right d le).trans (Nat.div_mul_le_self _ _)

theorem sum_band {D S : ℕ} (dp : 0 < D) {C : ℝ} (cp : 0 ≤ C) (w : ℕ → ℕ → ℝ)
    (hw : ∀ d ∈ Ioc D (2*S), ∀ s ∈ band S d, w d s ≤ C/d) :
    (∑ d ∈ Ioc D (2*S), ∑ s ∈ band S d, w d s) ≤ 2*S*C/D := by
  rw [← mul_one_div]
  apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal_tail dp (T:=2*S)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have lo := dp.trans (mem_Ioc.mp hd).1
  apply le_trans (sum_le_sum (hw d hd))
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (band_card lo) (by positivity : 0 ≤ C/d)).trans_eq
    (by field_simp)

theorem shared_actual {q S A b J M W V n D : ℕ}
    (qp : 0 < q) (sp : 0 < S) (dp : 0 < D)
    (longRoom : q*(2*S)*(2*S) ≤ J) (shortRoom : q*(2*S) ≤ V)
    (T : ℕ → ℕ → Finset (ℕ × ℕ))
    (sub : ∀ d ∈ Ioc D (2*S), ∀ s ∈ band S d, T d s ⊆ range J ×ˢ range V)
    (event : ∀ d ∈ Ioc D (2*S), ∀ s ∈ band S d, ∀ z ∈ T d s, ∃ r u : ℕ,
      d ∣ r ∧ Row q s A b r (M+z.1) n ∧ Row q s A b u (M+z.1) (W+z.2)) :
    (∑ d ∈ Ioc D (2*S), ∑ s ∈ band S d, ((T d s).card:ℝ)) ≤
      8*J*V / ((q:ℝ)^2*S*D) := by
  let C : ℝ := 4*J*V / ((q:ℝ)*S)^2
  have cp : 0 ≤ C := by unfold C; positivity
  refine le_trans (sum_band (S:=S) dp cp (fun d s => ((T d s).card:ℝ)) ?_)
    (le_of_eq (by unfold C;field_simp;ring))
  intro d hd s hs
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hd
  obtain ⟨l,h⟩ := mem_Ioc.mp (mem_filter.mp hs).1
  have p := dp.trans lo
  have u := sp.trans l
  have r := Nat.mul_pos qp u
  have a : T d s ⊆ rectangle q s A b M J W V n d 1 := by
    intro z hz
    obtain ⟨j,k⟩ := mem_product.mp (sub d hd s hs hz)
    obtain ⟨x,y,dv,g,f⟩ := event d hd s hs z hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨j,g.restrict dv⟩,
      mem_filter.mpr ⟨k,g.short f (one_dvd _) (one_dvd _)⟩⟩
  have h1 := (Nat.mul_le_mul (Nat.mul_le_mul_left q h) hi).trans longRoom
  have h2 : q*s*1 ≤ V := by rw [mul_one]; exact (Nat.mul_le_mul_left q h).trans shortRoom
  apply le_trans (Nat.cast_le.mpr (card_le_card a))
  apply (rectangle_le (Nat.mul_pos r p) (Nat.mul_pos r Nat.one_pos) h1 h2).trans
  rw [Nat.cast_one,mul_one]
  unfold C
  gcongr

theorem shared_zero {D S R : ℕ} (dp : 0 < D) (rp : 0 < R) :
    (∑ d ∈ Ioc D (2*S), ∑ _s ∈ band S d,
      ∑ k ∈ Icc 1 (R/d), (1:ℝ)/(d*k:ℕ)) ≤ 2*S*(1+Real.log R)/D := by
  have lp := Real.log_nonneg (by exact_mod_cast rp : (1:ℝ) ≤ R)
  apply sum_band dp (by positivity)
  intro d hd s hs
  have sub : Icc 1 (R/d) ⊆ Icc 1 R := Icc_subset_Icc le_rfl (Nat.div_le_self R d)
  have harmonic : (∑ j ∈ Icc 1 R, (1:ℝ)/j) ≤ 1+Real.log R := by
    simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log R
  apply le_trans _ (div_le_div_of_nonneg_right harmonic (Nat.cast_nonneg d))
  rw [sum_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros;positivity))
  apply sum_le_sum
  intro k hk
  rw [Nat.cast_mul,mul_comm (d:ℝ),div_mul_eq_div_div]

end
end Erdos287.Scheme17Double
