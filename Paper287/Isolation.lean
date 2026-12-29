import Paper287.Descent

/-! A minimal frozen neighbourhood of the sites actually used in §5.3.
It need not contain the entire top strip. -/

namespace Paper287.Isolation

open Finset Filter Topology Paper287.Chains Paper287.Transfer Paper287.Rounded

variable {M L X Y : ℕ} {B U R T : Finset ℕ}

def freeze (L M : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T ∪ T.image (· + 1) ∪ T.image (· - 1) ∪ {L+1,M}

theorem frozen (L M : ℕ) (T : Finset ℕ) : T ⊆ freeze L M T :=
  fun _ hx => mem_union_left _ (mem_union_left _ (mem_union_left _ hx))

theorem interior (L M : ℕ) (T : Finset ℕ) :
    Ioc L M \ freeze L M T ⊆ Ioo (L+1) M := by
  intro n hn
  obtain ⟨hn,hf⟩ := mem_sdiff.mp hn
  obtain ⟨a,b⟩ := mem_Ioc.mp hn
  have ne : n ∉ ({L+1,M} : Finset ℕ) := fun h => hf (mem_union_right _ h)
  simp only [mem_insert, mem_singleton] at ne
  exact mem_Ioo.mpr (by omega)

theorem separated (L M : ℕ) (T : Finset ℕ) :
    Separated (Ioc L M \ freeze L M T) T := by
  intro x hx y hy
  have hf := (mem_sdiff.mp hx).2
  have h0 : y ≠ x := fun e => hf (frozen L M T (e ▸ hy))
  have h1 : y + 1 ≠ x := fun e =>
    hf (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y,hy,e⟩))))
  have h2 : y - 1 ≠ x := fun e =>
    hf (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y,hy,e⟩)))
  omega

theorem size (L M : ℕ) (T : Finset ℕ) : (freeze L M T).card ≤ 3*T.card + 2 := by
  have h : ({L+1,M} : Finset ℕ).card ≤ 2 := by simpa using card_insert_le (L+1) {M}
  unfold freeze
  exact (card_union_le _ _).trans (by
    have a := (card_union_le T (T.image (· + 1))).trans
      (Nat.add_le_add_left card_image_le _)
    have b := (card_union_le (T ∪ T.image (· + 1)) (T.image (· - 1))).trans
      (Nat.add_le_add a card_image_le)
    omega)

theorem from_mass (hT : T ⊆ Ioc L M) : (T.card : ℝ) / M ≤ (Layers.mass T : ℝ) := by
  have h : (T.card : ℚ) / M ≤ Layers.mass T := by
    calc
      _ = ∑ _n ∈ T, (1 : ℚ) / M := by rw [sum_const,nsmul_eq_mul,mul_one_div]
      _ ≤ _ := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨lo, hi⟩ := mem_Ioc.mp (hT hn)
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n by omega))
          (by exact_mod_cast hi)
  simpa using (Rat.cast_le (K := ℝ)).mpr h

theorem sparse_freeze (L : ℕ → ℕ) (B U R : ℕ → Finset ℕ)
    (sparse : Tendsto (fun M => ((B M).card : ℝ) / M) atTop (𝓝 0))
    (shrink : Tendsto (fun M => (Layers.mass (R M) : ℝ)) atTop (𝓝 0))
    (bound : ∀ᶠ M in atTop, B M ∪ U M ∪ R M ⊆ Ioc (L M) M ∧
      Layers.mass (U M) ≤ 3*Layers.mass (R M)/40) :
    Tendsto (fun M => ((freeze (L M) M (B M ∪ U M ∪ R M)).card : ℝ) / M)
      atTop (𝓝 0) := by
  have lim := ((sparse.add (((tendsto_const_nhds (x := (3:ℝ))).mul shrink).div_const 40)
    |>.add shrink).const_mul 3).add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  simp only [mul_zero,zero_div,add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun M => by positivity
  filter_upwards [bound] with M h
  obtain ⟨sub,hu⟩ := h
  have hs := size (L M) M (B M ∪ U M ∪ R M)
  have hcard : (freeze (L M) M (B M ∪ U M ∪ R M)).card ≤
      3*((B M).card + (U M).card + (R M).card) + 2 := by
    have := card_union_le (B M) (U M)
    have := card_union_le (B M ∪ U M) (R M)
    omega
  have hu' := from_mass (T := U M) (L := L M) (M := M)
    (fun _ hn => sub (mem_union_left _ (mem_union_right _ hn)))
  have hr := from_mass (T := R M) (L := L M) (M := M)
    (fun _ hn => sub (mem_union_right _ hn))
  calc
    _ ≤ (3*(((B M).card : ℝ) + (U M).card + (R M).card) + 2) / M :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ _ := by
      have h' : (Layers.mass (U M) : ℝ) ≤ 3*Layers.mass (R M)/40 := by exact_mod_cast hu
      simp only [add_div, mul_div_assoc]
      linarith

/-- Prime powers in the odd lattice are bounded by Y. -/
theorem grid_power {p g : ℕ} (hp : p.Prime) (hy : 0 < Y)
    (h : p^g ∣ oddLcm Y) : p^g ≤ Y := by
  have hv : oddLcm Y ∣ Nat.lcmUpto Y :=
    Finset.lcm_dvd (fun n hn => dvd_lcm (f := id) (mem_filter.mp hn).1)
  have le := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero Y)).mp (dvd_trans h hv)
  rw [Nat.factorization_lcmUpto Y hp] at le
  exact (Nat.pow_le_pow_right hp.pos le).trans (Nat.pow_log_le_self _ hy.ne')

theorem exact_grid {n : ℕ} (hy : 0 < Y) (hx : Y ≤ X) (hM : Y^2 ≤ M)
    (hn : n ∣ oddLcm Y) : ExactSite M X n := by
  refine ⟨fun p hp h => ?_, fun p g hp hg h => ?_⟩
  · exact (grid_power (g := 1) hp hy (by simpa using dvd_trans h hn)).trans hx |>.trans' (by simp)
  · have h1 := grid_power hp hy (dvd_trans h hn)
    have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
    calc
      _ ≤ p^(g*18) := Nat.pow_le_pow_right hp.pos (by omega)
      _ = ((p^g)^2)^9 := by rw [← pow_mul,← pow_mul]
      _ ≤ M^9 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left h1 2).trans hM) _
      _ ≤ M^11 := Nat.pow_le_pow_right hm (by decide)

end Paper287.Isolation
