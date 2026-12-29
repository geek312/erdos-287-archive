import Erdos287.Scheme15SmoothSupply

/-! The scaled terminal interval has length of order √M. We need cofactors
smooth to a smaller exponent than in the unscaled construction.
The prime-factor induction now uses 88 steps and charging factor 364. -/
namespace Erdos287.Scheme16PinSupply
open Erdos287.Scheme15Smooth Real Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p r n : ℕ} {X Z a b c T : ℝ}

theorem few_large (hx : 1<X) (hn : 0<n) (hu : (n:ℝ) < X^91) (p : ℕ) :
    ((band X p).filter (fun q => q ∣ n)).card ≤ 91 := by
  let Q := (band X p).filter (fun q => q ∣ n)
  have prime (q : ℕ) (hq : q ∈ Q) := band_mem (zero_lt_one.trans hx) (mem_filter.mp hq).1
  have hd : ∏ q ∈ Q, q ∣ n := prod_primes_dvd _
    (fun q hq => (prime q hq).1.prime) (fun _ h => (mem_filter.mp h).2)
  have h : X^Q.card ≤ (n:ℝ) := by
    calc
      _ = ∏ _q ∈ Q, X := by rw [prod_const]
      _ ≤ ∏ q ∈ Q, (q:ℝ) := prod_le_prod (fun _ _ => zero_le_one.trans hx.le)
        (fun q hq => (prime q hq).2.1.le)
      _ ≤ _ := by simpa only [Nat.cast_prod] using
        (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd hn hd)
  by_contra! large
  exact hu.not_ge ((pow_le_pow_right₀ hx.le large.le).trans h)

theorem long_step (hx : 2≤X) (hz : 0<Z) (ha : 0<a) (hu : b*Z ≤ X^91)
    (hc : 0<c) (hp : p.Prime) (mass : 1/4 ≤ ∑ q ∈ band X p, (q:ℝ)⁻¹)
    (ih : ∀ q ∈ band X p, c*(Z/q) ≤ (candidates a b X (Z/q) p r).card) :
    c/364*Z ≤ (candidates a b X Z p r).card := by
  let S := candidates a b X Z p r
  let Q := band X p
  have lower (q : ℕ) (hq : q ∈ Q) :
      c*Z*(q:ℝ)⁻¹ ≤ ((S.filter (fun n => q ∣ n)).card:ℝ) := by
    let A := candidates a b X (Z/q) p r
    have sub : A.image (q*·) ⊆ S.filter (fun n => q ∣ n) := by
      intro _ h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨grow hx hp hq hm,dvd_mul_right _ _⟩
    have inj : Function.Injective (q*·) :=
      fun _ _ => Nat.eq_of_mul_eq_mul_left (band_mem (by linarith : 0<X) hq).1.pos
    have ub := card_le_card sub
    rw [card_image_of_injective _ inj] at ub
    rw [← div_eq_mul_inv,mul_div_assoc]
    exact (ih q hq).trans (Nat.cast_le.mpr ub)
  have up (n : ℕ) (hn : n ∈ S) : ((Q.filter (fun q => q ∣ n)).card:ℝ) ≤ 91 := by
    have h := mem_candidates.mp hn
    have npos : 0<n := Nat.cast_pos.mp ((mul_pos ha hz).trans h.1)
    exact_mod_cast few_large (by linarith : 1<X) npos (h.2.1.trans_le hu) p
  have top : c*Z*(1/4) ≤ S.card * (91:ℝ) := by
    calc
      _ ≤ c*Z * ∑ q ∈ Q, (q:ℝ)⁻¹ := mul_le_mul_of_nonneg_left mass (mul_pos hc hz).le
      _ ≤ ∑ q ∈ Q, ((S.filter (fun n => q ∣ n)).card:ℝ) := by
        rw [Finset.mul_sum]
        exact sum_le_sum lower
      _ = ∑ n ∈ S, ((Q.filter (fun q => q ∣ n)).card:ℝ) := by
        simp only [natCast_card_filter]
        rw [sum_comm]
      _ ≤ ∑ _n ∈ S, (91:ℝ) := sum_le_sum up
      _ = _ := by simp
  change _ ≤ (S.card:ℝ)
  linarith only [top]

theorem long_scale (ha : 0<a) (hab : a<b) (ht : 0<T) (wide : 16 ≤ (b-a)*T)
    (hx : 2≤X) (hb : b*T ≤ X) (mass : 1/4 ≤ ∑ q ∈ band X p, (q:ℝ)⁻¹)
    (hp : p.Prime) (hr : r<2) (hc : p=2 → r=1)
    (k : ℕ) (hk : k ≤ 88) (t : T ≤ Z) (cap : Z ≤ T * X^(k+2)) :
    (b-a)/16/364^k*Z ≤ (candidates a b X Z p r).card := by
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
        (div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 364))) hz.le).trans v
    have top : b*Z ≤ X^91 := calc
      _ ≤ b*(T*X^(k+1+2)) := mul_le_mul_of_nonneg_left cap (ha.trans hab).le
      _ = b*T*X^(k+1+2) := (mul_assoc ..).symm
      _ ≤ X*X^(k+1+2) := mul_le_mul_of_nonneg_right hb
        (pow_nonneg (zero_le_one.trans hX) _)
      _ = X^(k+1+2+1) := (pow_succ' X _).symm
      _ ≤ X^91 := pow_le_pow_right₀ hX (by omega)
    rw [pow_succ,div_mul_eq_div_div]
    refine long_step hx hz ha top (by positivity) hp mass ?_
    intro q hq
    obtain ⟨_,lo,hi,_⟩ := band_mem (by linarith : 0<X) hq
    have qp : 0 < (q:ℝ) := by linarith
    refine ih (by omega) ((le_div_iff₀ qp).mpr
      ((mul_le_mul_of_nonneg_left hi ht.le).trans (le_of_not_ge sm))) ?_
    rw [div_le_iff₀ qp]
    refine cap.trans ?_
    rw [show k+1+2 = k+2+1 by omega,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_left lo.le (mul_nonneg ht.le (pow_nonneg (zero_le_one.trans hX) _))

theorem long_supply (ha : 0<a) (hab : a<b) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ Z : ℝ in atTop, ∀ p r : ℕ, p.Prime → r<2 → (p=2 → r=1) →
      ∃ S : Finset ℕ, c*Z ≤ S.card ∧ ∀ n ∈ S,
        a*Z<n ∧ (n:ℝ)<b*Z ∧ n%2=r ∧ ¬ p∣n ∧
          ∀ q : ℕ, q.Prime → q∣n → (q:ℝ)≤Z^((1:ℝ)/30) := by
  have h := sub_pos.mpr hab
  let T := max 1 (16/(b-a))
  have ht : 1 ≤ T := le_max_left _ _
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have wide : 16 ≤ (b-a)*T := by
    rw [mul_comm]
    exact (div_le_iff₀ h).mp (le_max_right _ _)
  have lim := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/90)
  refine ⟨(b-a)/16/364^88, by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T, lim.eventually_ge_atTop 2,
    lim.eventually_ge_atTop (b*T),lim.eventually band_mass] with Z hz hx hb hm
  let X := Z^((1:ℝ)/90)
  have hZ := ht'.trans_le hz
  have e : X^90 = Z := by
    unfold X
    rw [← Real.rpow_mul_natCast hZ.le]
    norm_num
  have f : X^3 = Z^((1:ℝ)/30) := by
    unfold X
    rw [← Real.rpow_mul_natCast hZ.le]
    norm_num
  intro p r hp hr hc
  have cap : Z ≤ T*X^90 := by rw [e]; exact le_mul_of_one_le_left hZ.le ht
  refine ⟨candidates a b X Z p r, long_scale ha hab ht' wide hx hb (hm p) hp hr hc 88 le_rfl hz cap,?_⟩
  intro n hn
  rw [← f]
  exact mem_candidates.mp hn

theorem lcm_supply (ha : 0<a) (hab : a<b) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ Z : ℝ in atTop, ∀ p r : ℕ, p.Prime → r<2 → (p=2 → r=1) →
      ∃ S : Finset ℕ, c*Z ≤ S.card ∧ ∀ n ∈ S,
        a*Z<n ∧ (n:ℝ)<b*Z ∧ n%2=r ∧ ¬ p∣n ∧ n ∣ Nat.lcmUpto ⌊Z^((1:ℝ)/30)⌋₊ := by
  obtain ⟨c,hc,h⟩ := long_supply ha hab
  have hb := ha.trans hab
  have lim := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/30)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h, eventually_ge_atTop 1,lim.eventually_ge_atTop ((16*b/c)^2)]
    with Z main hz hy
  intro p r hp hr cp
  obtain ⟨S,sz,props⟩ := main p r hp hr cp
  let Y := Z^((1:ℝ)/30)
  have xp := zero_lt_one.trans_le hz
  have yp : 1 ≤ Y := one_le_rpow hz (by norm_num)
  have root : 16*b/c ≤ √Y := (Real.le_sqrt (by positivity) (zero_le_one.trans yp)).mpr hy
  let M := ⌊b*Z⌋₊
  let V := (Ioc 0 M).filter (proper Y)
  have vu : (V.card:ℝ) ≤ c/2*Z := by
    refine (proper_count yp M).trans ?_
    rw [div_le_iff₀ (Real.sqrt_pos_of_pos (zero_lt_one.trans_le yp))]
    have m : (M:ℝ) ≤ b*Z := Nat.floor_le (by positivity)
    have v := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp root) xp.le
    linarith only [m,v]
  refine ⟨S \ V,?_,?_⟩
  · have w : S ⊆ S \ V ∪ V := fun n hn => by
      by_cases e : n ∈ V
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,e⟩)
    have t : (S.card:ℝ) ≤ (S \ V).card + (V.card:ℝ) :=
      by exact_mod_cast (card_le_card w).trans (card_union_le _ _)
    linarith only [t,vu,sz]
  intro n hn
  obtain ⟨u,v⟩ := mem_sdiff.mp hn
  obtain ⟨l,h',e,nd,small⟩ := props n u
  have pos := Nat.cast_pos.mp ((mul_pos ha xp).trans l)
  exact ⟨l,h',e,nd,lcm_of_smooth pos yp small
    (fun bad => v (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,Nat.le_floor h'.le⟩,bad⟩))⟩

end
end Erdos287.Scheme16PinSupply
