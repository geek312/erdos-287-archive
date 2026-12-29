import Erdos287.Scheme15SmoothInduction

/-! Uniform positive density with unrestricted real interval endpoints. -/
namespace Erdos287.Scheme15Smooth
open Finset Filter Real
noncomputable section
set_option maxHeartbeats 1100000

variable {X T Z a b : ℝ} {p r : ℕ}

theorem first_block (ha : 0<a) (hab : a<b) (ht : 0<T) (wide : 16 ≤ (b-a)*T)
    (t : T ≤ Z) (small : Z ≤ T*X^2) (hb : b*T ≤ X)
    (hp : p.Prime) (hr : r<2) (hc : p=2 → r=1) :
    (b-a)/16*Z ≤ (candidates a b X Z p r).card := by
  have hz := ht.trans_le t
  have w := wide.trans (mul_le_mul_of_nonneg_left t (sub_pos.mpr hab).le)
  obtain ⟨S,hS,mem⟩ := interval ha hab hz w hp hr hc
  refine hS.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro n hn
  obtain ⟨lo,hi,e,cop⟩ := mem n hn
  refine mem_candidates.mpr ⟨lo,hi,e,cop,?_⟩
  intro q _ dv
  have np : 0<n := Nat.cast_pos.mp ((mul_pos ha hz).trans lo)
  have u : b*Z ≤ X^3 := calc
    _ ≤ b*(T*X^2) := mul_le_mul_of_nonneg_left small (ha.trans hab).le
    _ = b*T*X^2 := (mul_assoc ..).symm
    _ ≤ X*X^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = _ := by ring
  exact (Nat.cast_le.mpr (Nat.le_of_dvd np dv)).trans (hi.le.trans u)

theorem by_scale (ha : 0<a) (hab : a<b) (ht : 0<T) (wide : 16 ≤ (b-a)*T)
    (hx : 2≤X) (hb : b*T ≤ X) (mass : 1/4 ≤ ∑ q ∈ band X p, (q:ℝ)⁻¹)
    (hp : p.Prime) (hr : r<2) (hc : p=2 → r=1)
    (k : ℕ) (hk : k ≤ 28) (t : T ≤ Z) (cap : Z ≤ T * X^(k+2)) :
    (b-a)/16/124^k*Z ≤ (candidates a b X Z p r).card := by
  have hX : 1 ≤ X := by linarith
  have c : 0 < b-a := sub_pos.mpr hab
  induction k generalizing Z with
  | zero =>
    rw [pow_zero,div_one]
    exact first_block ha hab ht wide t cap hb hp hr hc
  | succ k ih =>
    have hz := ht.trans_le t
    by_cases sm : Z ≤ T*X^2
    · have v := first_block ha hab ht wide t sm hb hp hr hc
      exact (mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 124))) hz.le).trans v
    have top : b*Z ≤ X^31 := calc
      _ ≤ b*(T*X^(k+1+2)) := mul_le_mul_of_nonneg_left cap (ha.trans hab).le
      _ = b*T*X^(k+1+2) := (mul_assoc ..).symm
      _ ≤ X*X^(k+1+2) := mul_le_mul_of_nonneg_right hb
        (pow_nonneg (zero_le_one.trans hX) _)
      _ = X^(k+1+2+1) := (pow_succ' X _).symm
      _ ≤ X^31 := pow_le_pow_right₀ hX (by omega)
    rw [pow_succ,div_mul_eq_div_div]
    refine count_step hx hz ha top (by positivity) hp mass ?_
    intro q hq
    obtain ⟨_,lo,hi,_⟩ := band_mem (by linarith : 0<X) hq
    have qp : 0 < (q:ℝ) := by linarith
    refine ih (by omega) ((le_div_iff₀ qp).mpr
      ((mul_le_mul_of_nonneg_left hi ht.le).trans (le_of_not_ge sm))) ?_
    rw [div_le_iff₀ qp]
    refine cap.trans ?_
    rw [show k+1+2 = k+2+1 by omega,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_left lo.le (mul_nonneg ht.le (pow_nonneg (zero_le_one.trans hX) _))

theorem smooth_supply (ha : 0<a) (hab : a<b) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ Z : ℝ in atTop, ∀ p r : ℕ, p.Prime → r<2 → (p=2 → r=1) →
      ∃ S : Finset ℕ, c*Z ≤ S.card ∧ ∀ n ∈ S,
        a*Z<n ∧ (n:ℝ)<b*Z ∧ n%2=r ∧ ¬ p∣n ∧
          ∀ q : ℕ, q.Prime → q∣n → (q:ℝ)≤Z^((1:ℝ)/10) := by
  have h := sub_pos.mpr hab
  let T := max 1 (16/(b-a))
  have ht : 1 ≤ T := le_max_left _ _
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have wide : 16 ≤ (b-a)*T := by
    rw [mul_comm]
    exact (div_le_iff₀ h).mp (le_max_right _ _)
  have lim := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/30)
  refine ⟨(b-a)/16/124^28, by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T, lim.eventually_ge_atTop 2,
    lim.eventually_ge_atTop (b*T),lim.eventually band_mass] with Z hz hx hb hm
  let X := Z^((1:ℝ)/30)
  have hZ := ht'.trans_le hz
  have e : X^30 = Z := by
    unfold X
    rw [← Real.rpow_mul_natCast hZ.le]
    norm_num
  have f : X^3 = Z^((1:ℝ)/10) := by
    unfold X
    rw [← Real.rpow_mul_natCast hZ.le]
    norm_num
  intro p r hp hr hc
  have cap : Z ≤ T*X^30 := by rw [e]; exact le_mul_of_one_le_left hZ.le ht
  refine ⟨candidates a b X Z p r, by_scale ha hab ht' wide hx hb (hm p) hp hr hc 28 le_rfl hz cap,?_⟩
  intro n hn
  rw [← f]
  exact mem_candidates.mp hn

end
end Erdos287.Scheme15Smooth
