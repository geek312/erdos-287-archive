import Erdos287.Scheme13SignedRows

/-! Group each pair of Selberg divisors by its full coordinatewise lcm.
On a fixed label the two divisors have at most tau(q)^2 choices. -/
namespace Erdos287.Scheme13VectorWeight
open Finset Erdos287GapTheory.AffineSieve LocalModel Scheme11Grouped
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ} {i j : ι}
  {d e v : ι → ℕ} {l : (ι → ℕ) → ℝ} {H : ℝ}

def q (v : ι → ℕ) := ∏ h, v h

def pairs (T P : ℕ) (i j : ι) :=
  ((marked T P i j) ×ˢ (marked T P i j)).filter (fun w => compatible (lcms w.1 w.2))

def labels (T P : ℕ) (i j : ι) :=
  (pairs T P i j).image (fun w => lcms w.1 w.2)

def fiber (T P : ℕ) (i j : ι) (v : ι → ℕ) :=
  (pairs T P i j).filter (fun w => lcms w.1 w.2 = v)

def gamma (T P : ℕ) (i j : ι) (l : (ι → ℕ) → ℝ) (v : ι → ℕ) :=
  ∑ w ∈ fiber T P i j v, l w.1 * l w.2

structure Label (P : ℕ) (i j : ι) (v : ι → ℕ) : Prop where
  erase₁ : v i = 1
  erase₂ : v j = 1
  separate : compatible v
  free : Squarefree (q v)
  good : (q v).Coprime P

theorem data (h : v ∈ labels T P i j) : Label P i j v ∧ q v ≤ T^2 := by
  obtain ⟨⟨d,e⟩,hm,rfl⟩ := mem_image.mp h
  obtain ⟨hde,hc⟩ := mem_filter.mp hm
  obtain ⟨hd,he⟩ := mem_product.mp hde
  obtain ⟨d₀,d₁,d₂⟩ := mem_filter.mp hd
  obtain ⟨e₀,e₁,e₂⟩ := mem_filter.mp he
  have sp := modulus_specs (v:=(d,e)) d₀ e₀ hc
  exact ⟨⟨Nat.lcm_eq_one_iff.mpr ⟨d₁,e₁⟩,Nat.lcm_eq_one_iff.mpr ⟨d₂,e₂⟩,hc,
    sp.1,sp.2.2.1⟩,sp.2.1⟩

omit [Fintype ι] in
theorem count_div (h : compatible v) (s : Finset ι) :
    ∏ a ∈ s, (v a).divisors.card = (∏ a ∈ s, v a).divisors.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have cp : Nat.Coprime (v a) (∏ b ∈ s, v b) :=
      Nat.coprime_prod_right_iff.mpr (fun b hb => h (fun e => ha (e.symm ▸ hb)))
    rw [prod_insert ha,prod_insert ha,ih,cp.card_divisors_mul]

theorem label_card (h : Label P i j v) :
    (fiber T P i j v).card ≤ (q v).divisors.card^2 := by
  let U := Fintype.piFinset (fun a => (v a).divisors)
  have b : U.card = (q v).divisors.card := by
    unfold U
    rw [Fintype.card_piFinset,count_div h.separate]
    rfl
  have sub : fiber T P i j v ⊆ U ×ˢ U := by
    rintro ⟨d,e⟩ hh
    have eq : lcms d e = v := (mem_filter.mp hh).2
    have nz (a : ι) : v a ≠ 0 := fun z =>
      h.free.ne_zero (prod_eq_zero (mem_univ a) z)
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun a => ?_,
      Fintype.mem_piFinset.mpr fun a => ?_⟩
    · exact Nat.mem_divisors.mpr ⟨by rw [← eq]; exact Nat.dvd_lcm_left _ _,nz a⟩
    · exact Nat.mem_divisors.mpr ⟨by rw [← eq]; exact Nat.dvd_lcm_right _ _,nz a⟩
  simpa only [card_product,b,sq] using card_le_card sub

theorem gamma_bound (h : Label P i j v) (hl : ∀ r ∈ marked T P i j, |l r| ≤ H) :
    |gamma T P i j l v| ≤ ((q v).divisors.card:ℝ)^2 * H^2 := by
  have cap : ((fiber T P i j v).card:ℝ) ≤ ((q v).divisors.card:ℝ)^2 := by
    exact_mod_cast label_card h
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cap (sq_nonneg H))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun w hw => ?_
  have u := mem_product.mp (mem_filter.mp (mem_filter.mp hw).1).1
  rw [abs_mul,sq]
  exact mul_le_mul (hl w.1 u.1) (hl w.2 u.2) (abs_nonneg _)
    ((abs_nonneg _).trans (hl w.1 u.1))

theorem regroup (T P : ℕ) (i j : ι) (l : (ι → ℕ) → ℝ) (W : (ι → ℕ) → ℝ) :
    (∑ d ∈ marked T P i j, ∑ e ∈ marked T P i j,
      if compatible (lcms d e) then l d * l e * W (lcms d e) else 0) =
    ∑ v ∈ labels T P i j, gamma T P i j l v * W v := by
  let f (w : (ι → ℕ) × (ι → ℕ)) := lcms w.1 w.2
  let g (w : (ι → ℕ) × (ι → ℕ)) := l w.1 * l w.2 * W (f w)
  have t : ∀ w ∈ pairs T P i j, f w ∈ labels T P i j :=
    fun w hw => mem_image_of_mem f hw
  calc
    _ = ∑ w ∈ pairs T P i j, g w := by
      rw [pairs,Finset.sum_filter,Finset.sum_product]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to t]
      refine sum_congr rfl fun v _ => ?_
      rw [gamma,Finset.sum_mul]
      exact sum_congr rfl fun w hw => by
        have e : f w = v := (mem_filter.mp hw).2
        unfold g
        rw [e]


end
end Erdos287.Scheme13VectorWeight
