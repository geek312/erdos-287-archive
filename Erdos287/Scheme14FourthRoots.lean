import Erdos287.Scheme14FourthMasks

/-! Count a simultaneous root only on the specified parameter set.
The 15 entries at each site form one Cartesian harmonic box. -/
namespace Erdos287.Scheme14FourthMoment
open Finset Erdos287GapTheory.AffineSieve
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {ι : Type*} [Fintype ι]
  {A : ι → ℕ} {X : ℝ} {t : Finset ℕ}

theorem root_step {q : ι → ℕ} {n m : ℕ}
    (hc : Pairwise fun i j => (form A i n).Coprime (form A j n))
    (hn : ∀ i, q i ∣ form A i n) (hm : ∀ i, q i ∣ form A i m) :
    (∏ i, q i) ∣ n-m := by
  have all (i : ι) : q i ∣ n-m := by
    have hcop : (A i).Coprime (form A i n) := by
      change (A i).Coprime (A i * n + 1)
      simp
    apply ((hcop.of_dvd_right (hn i)).symm).dvd_of_dvd_mul_left
    have z := Nat.dvd_sub (hn i) (hm i)
    change q i ∣ A i * n + 1 - (A i * m + 1) at z
    rwa [Nat.add_sub_add_right,← Nat.mul_sub] at z
  suffices ∀ t : Finset (ι), (∏ i ∈ t, q i) ∣ n-m from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_prod_right_iff.mpr ?_) (all i) ih
    exact fun j hj => Nat.Coprime.of_dvd (hn i) (hn j)
      (hc (i:=i) (j:=j) (fun e => hi (e.symm ▸ hj)))

theorem root_card (q : ι → ℕ) (hq : ∀ i, 0 < q i) {t : Finset ℕ}
    (hc : ∀ n ∈ t, Pairwise fun i j => (form A i n).Coprime (form A j n))
    {X : ℝ} (ht : ∀ n ∈ t, (n:ℝ) ≤ X) (hQ : ((∏ i, q i:ℕ):ℝ) ≤ X) :
    ((t.filter (fun n => ∀ i, q i ∣ form A i n)).card:ℝ) ≤
       2 * X / (∏ i, q i:ℕ) := by
  let Q := ∏ i, q i
  have hp : 0 < Q := prod_pos fun i _ => hq i
  have hr : (0:ℝ) < Q := by exact_mod_cast hp
  let T := t.filter (fun n => ∀ i, q i ∣ form A i n)
  have h : T.card ≤ (range (⌊X/(Q:ℝ)⌋₊ + 1)).card := by
    refine card_le_card_of_injOn (fun n => n/Q) ?_ ?_
    · intro n hn
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
      exact (Nat.cast_div_le).trans (div_le_div_of_nonneg_right
        (ht n (mem_filter.mp hn).1) hr.le)
    · intro n hn m hm e
      have h₁ := (mem_filter.mp (show n ∈ T from hn)).2
      have h₂ := (mem_filter.mp (show m ∈ T from hm)).2
      have d : n % Q = m % Q := by
        cases le_total n m with
        | inl h => exact (Nat.modEq_iff_dvd' h).mpr (root_step (hc m (mem_filter.mp (show m ∈ T from hm)).1) h₂ h₁)
        | inr h => exact ((Nat.modEq_iff_dvd' h).mpr (root_step (hc n (mem_filter.mp (show n ∈ T from hn)).1) h₁ h₂)).symm
      change n / Q = m / Q at e
      exact (Nat.div_add_mod n Q).symm.trans (by rw [e,d,Nat.div_add_mod])
  rw [card_range] at h
  have z : (T.card:ℝ) ≤ (⌊X/(Q:ℝ)⌋₊:ℝ) + 1 := by exact_mod_cast h
  have l : 1 ≤ X / Q := (one_le_div hr).mpr hQ
  change (T.card:ℝ) ≤ 2 * X / Q
  rw [mul_div_assoc]
  linarith only [l,z,Nat.floor_le (by linarith : (0:ℝ) ≤ X/Q)]

theorem harmonic_box (hX : 1 ≤ X) :
    (∑ f ∈ Fintype.piFinset (fun _ : ι × Mask => Icc 1 ⌊X⌋₊),
      ((∏ i, f i : ℕ):ℝ)⁻¹) ≤ (1 + Real.log X) ^ (15 * Fintype.card ι) := by
  have hf : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr hX
  have hle : (harmonic ⌊X⌋₊:ℝ) ≤ 1 + Real.log X :=
    (harmonic_le_one_add_log _).trans (by
      have hl := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hf)
        (Nat.floor_le (zero_le_one.trans hX))
      linarith)
  have nn : 0 ≤ (harmonic ⌊X⌋₊:ℝ) := by
    rw [harmonic_eq_sum_Icc]
    positivity
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ nn hle (15 * Fintype.card ι))
  simp_rw [Nat.cast_prod, ← prod_inv_distrib]
  rw [← prod_univ_sum (fun _ : ι × Mask => Icc 1 ⌊X⌋₊)
    (fun _ (n : ℕ) => (n:ℝ)⁻¹)]
  rw [prod_const, card_univ, Fintype.card_prod, masks_card, mul_comm, harmonic_eq_sum_Icc]
  push_cast
  rfl

theorem sum_reciprocals (hX : 1 ≤ X) {B : Finset (Fin 4 → ι → ℕ)}
    (hd : ∀ d ∈ B, ∀ j i, d j i ≠ 0)
    (hQ : ∀ d ∈ B, ((∏ i, freq d i:ℕ):ℝ) ≤ X) :
    (∑ d ∈ B, ((∏ i, freq d i:ℕ):ℝ)⁻¹) ≤ (1 + Real.log X)^(15 * Fintype.card ι) := by
  let h := fun f : ι × Mask → ℕ => ((∏ x, f x:ℕ):ℝ)⁻¹
  have inj : Set.InjOn encode B := fun _ hu _ hv eq => encode_inj (hd _ hu) (hd _ hv) eq
  have sub : B.image encode ⊆ Fintype.piFinset (fun _ : ι × Mask => Icc 1 ⌊X⌋₊) := by
    intro e he
    obtain ⟨d,hb,rfl⟩ := mem_image.mp he
    apply Fintype.mem_piFinset.mpr
    intro x
    have pos : 0 < ∏ y, encode d y := by
      rw [encode_prod (hd _ hb)]
      exact prod_pos fun i _ => Nat.pos_of_ne_zero
        (lcm_ne_zero_iff.mpr (fun j _ => hd d hb j i))
    have bound := hQ d hb
    rw [← encode_prod (hd _ hb)] at bound
    have dvd := dvd_prod_of_mem (encode d) (mem_univ x)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvd pos,
      (Nat.le_of_dvd pos dvd).trans (Nat.le_floor bound)⟩
  refine le_trans ?_ (harmonic_box (ι:=ι) hX)
  calc
    _ = ∑ e ∈ B.image encode, h e := by
      rw [sum_image inj]
      exact sum_congr rfl fun d hb => by dsimp [h]; rw [encode_prod (hd _ hb)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by dsimp [h]; positivity

end
end Erdos287.Scheme14FourthMoment