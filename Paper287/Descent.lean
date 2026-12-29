import Paper287.Transfer
import Paper287.Tilted

/-! Integer descent for §5.3. The denominator is an upper bound, so a layer
can be removed even if its prime has cancelled in the current fraction. -/

namespace Paper287.Descent

open Finset Paper287.Transfer Paper287.Rounded Paper287.Chains
open scoped Classical

def Grid (d : ℕ) (β : ℚ) : Prop := ∃ z : ℤ, (d : ℚ) * β = z

variable {Q q d M L X Y : ℕ} {U E B S T R D : Finset ℕ} {β γ H : ℚ}

private theorem sub_grid (h : Grid d β) (g : Grid d γ) : Grid d (β - γ) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := g
  exact ⟨z-w, by rw [mul_sub, hz, hw, Int.cast_sub]⟩

/-- The rounded branch is on the odd lattice regardless of the prime factors
of the site. The exact branch uses only divisibility of the site itself. -/
theorem sum_grid (hQ : Q ∣ d) (hpos : 0 < Q)
    (hd : ∀ n ∈ D, ExactSite M X n → n ∣ d) :
    Grid d (∑ n ∈ D, weight M X Q n) := by
  have aux (n : ℕ) (hn : n ∈ D) : ∃ z : ℤ, (d : ℚ) * weight M X Q n = z := by
    unfold weight
    split
    · next he =>
        refine ⟨↑(d / n), ?_⟩
        rw [mul_one_div, Int.cast_natCast, Nat.cast_div_charZero (hd n hn he)]
    · obtain ⟨k,hk⟩ := hQ
      refine ⟨↑(k * (Q / n)), ?_⟩
      rw [hk, Nat.cast_mul, Int.cast_natCast, Nat.cast_mul]
      have : (Q : ℚ) ≠ 0 := by positivity
      field_simp
  choose z hz using aux
  refine ⟨∑ n ∈ D.attach, z n n.property, ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_attach D (fun n => (d : ℚ) * weight M X Q n), Int.cast_sum]
  exact sum_congr rfl fun n _ => hz n n.property

theorem residual_grid (hQ : oddLcm Y ∣ d) (hd : ∀ n ∈ Ioc L M, ExactSite M X n → n ∣ d)
    (hD : D ⊆ Ioc L M) : Grid d (residual L M X Y B D) := by
  have aux (V : Finset ℕ) (hv : V ⊆ Ioc L M) : Grid d (W M X Y V) :=
    sum_grid hQ (oddLcm_valid Y).1 fun n hn => hd n (hv hn)
  exact sub_grid (sub_grid (aux _ sdiff_subset) (aux D hD)) ⟨↑d, by simp⟩

/-- A site carries the full current q-part, so it cannot occur after
the transition from qd to d. -/
def Full (q d n : ℕ) : Prop := n ∣ q*d ∧ ¬ q ∣ q*d/n

theorem no_reuse {n : ℕ} (h : Full q d n) : ¬ n ∣ d := by
  intro hn
  exact h.2 ((Nat.dvd_div_iff_mul_dvd h.1).mpr (by rw [mul_comm n]; exact mul_dvd_mul_left q hn))

/-- Residues are in units of the current grid, including the cofactor
common to all the terms of the layer. -/
def Layer (q d : ℕ) (U : Finset ℕ) : Prop :=
  ∀ b : ZMod q, ∃ E ⊆ U, (∀ n ∈ E, Full q d n) ∧ (Tilted.grid (q*d) E : ZMod q) = b

theorem one_step (hp : q.Prime) (hl : Layer q d U) (h : Grid (q*d) β) :
    ∃ E ⊆ U, (∀ n ∈ E, Full q d n) ∧ Grid d (β - Layers.mass E) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨E,hE,he,ht⟩ := hl z
  have diff : (q : ℤ) ∣ z - (Tilted.grid (q*d) E : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    rw [Int.cast_sub, Int.cast_natCast, ht, sub_self]
  obtain ⟨w,hw⟩ := diff
  refine ⟨E,hE,he,w,?_⟩
  apply mul_left_cancel₀ (show (q : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [← mul_assoc, ← Nat.cast_mul, mul_sub, hz, ← Tilted.grid_mass (fun n hn => (he n hn).1)]
  exact_mod_cast hw

/-- The list is read from left to right. At each site the *suffix*
product times Q is the next denominator. -/
def Along (P : ℕ → ℕ → Finset ℕ → Prop) (Q : ℕ) (U : Finset ℕ) : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ P q (qs.prod * Q) U ∧ Along P Q U qs

theorem append {P : ℕ → ℕ → Finset ℕ → Prop} {a b : List ℕ}
    (ha : Along P (b.prod * Q) U a) (hb : Along P Q U b) : Along P Q U (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons p ps ih =>
    simp only [Along] at ha
    exact ⟨ha.1, by change P p ((ps ++ b).prod * Q) U; rw [List.prod_append, mul_assoc]; exact ha.2.1, ih ha.2.2⟩

theorem descend {qs : List ℕ} (plan : Along Layer Q U qs) (h : Grid (qs.prod * Q) β) :
    ∃ E ⊆ U, (∀ n ∈ E, n ∣ qs.prod * Q) ∧ Grid Q (β - Layers.mass E) := by
  induction qs generalizing β with
  | nil => exact ⟨∅,empty_subset _, by simp, by simpa [Layers.mass] using h⟩
  | cons q qs ih =>
    rw [List.prod_cons, mul_assoc] at h ⊢
    obtain ⟨hp,hl,ht⟩ := plan
    obtain ⟨A,hA,ha,hg⟩ := one_step hp hl h
    obtain ⟨E,hE,he,hr⟩ := ih ht hg
    have dis : Disjoint A E := disjoint_left.mpr fun n hn hn' => no_reuse (ha n hn) (he n hn')
    refine ⟨A ∪ E, union_subset hA hE, ?_, ?_⟩
    · intro n hn
      rcases mem_union.mp hn with hn|hn
      · exact (ha n hn).1
      · exact dvd_mul_of_dvd_right (he n hn) _
    · unfold Layers.mass at *
      rw [sum_union dis, ← sub_sub]
      exact hr

/-- A single budget for the union of all permitted sites. No summation of
separate error estimates over the primes is necessary. -/
theorem clear {qs : List ℕ} (plan : Along Layer (oddLcm Y) U qs)
    (init : Grid (qs.prod * oddLcm Y) β) (exactU : ∀ n ∈ U, ExactSite M X n)
    (cost : Layers.mass U ≤ 3*H/40) (hUB : Disjoint U B)
    (hR : Disjoint (B ∪ U) R) (ok : B ∪ U ∪ R ∈ deletions T) :
    Cleared M X Y B T R H β := by
  obtain ⟨C,hC,_,hc⟩ := descend plan init
  have sub : B ∪ C ⊆ B ∪ U := union_subset_union (Subset.refl _) hC
  have sub' : B ∪ C ∪ R ⊆ B ∪ U ∪ R := union_subset_union sub (Subset.refl _)
  obtain ⟨ht,hi⟩ := mem_deletions.mp ok
  have eq : W M X Y C = Layers.mass C :=
    sum_congr rfl fun n hn => if_pos (exactU n (hC hn))
  refine ⟨C,hUB.mono_left hC,hR.mono_left sub,mem_deletions.mpr
    ⟨sub'.trans ht,fun n hn h => hi n (sub' hn) (sub' h)⟩, ?_, ?_, ?_⟩
  · rw [eq]
    exact sum_nonneg fun _ _ => by positivity
  · rw [eq]
    exact (sum_le_sum_of_subset_of_nonneg hC (fun _ _ _ => by positivity)).trans cost
  · rw [eq]
    exact hc

/-- Strip and even-site costs can be certified by counts and lower endpoints. -/
theorem budget {J V : Finset ℕ} {a b : ℕ} (hU : U ⊆ J ∪ V)
    (hJ : ∀ n ∈ J, a < n) (hV : ∀ n ∈ V, b < n)
    (bound : (J.card : ℚ) / (a+1) + V.card / ((b : ℚ)+1) ≤ 3*H/40) :
    Layers.mass U ≤ 3*H/40 := by
  have aux {A : Finset ℕ} {c : ℕ} (h : ∀ n ∈ A, c < n) :
      Layers.mass A ≤ (A.card : ℚ) / (c+1) := by
    calc
      _ ≤ A.card • (1 / ((c : ℚ)+1)) := by
        apply sum_le_card_nsmul
        intro n hn
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h n hn)
      _ = _ := by rw [nsmul_eq_mul, mul_one_div]
  apply le_trans _ bound
  have h1 : Layers.mass U ≤ Layers.mass (J ∪ V) :=
    sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => by positivity)
  apply le_trans h1
  have h2 : Layers.mass (J ∪ V) + Layers.mass (J ∩ V) = Layers.mass J + Layers.mass V :=
    sum_union_inter
  have h3 : 0 ≤ Layers.mass (J ∩ V) := sum_nonneg fun _ _ => by positivity
  linarith [aux hJ, aux hV]

end Paper287.Descent
