import Erdos287.Scheme11GroupLimits

/-!
# Quantitative extraction from grouped moments

Only the first and ordered within-group factorial moments occur in the
trial estimates. Cauchy's inequality applied to the active groups shows
that the strict margin forces a positive fraction of the mass on parameters
hitting more than d groups. A second application transfers this fraction
to a counting bound. Cyclic independence and averaging then fix two sites.
-/

namespace Erdos287.Scheme14Retention
open Finset Scheme5 Scheme11GroupLimits
noncomputable section

variable {G d m : ℕ} {T : Finset ℕ} {w : ℕ → ℝ} {S : ℕ → Fin G → ℕ}
variable {μ β η : ℝ}

def active (s : Fin G → ℕ) := univ.filter fun g => 0 < s g

def useful (d : ℕ) (T : Finset ℕ) (S : ℕ → Fin G → ℕ) :=
  T.filter fun n => d < (active (S n)).card

def first (T : Finset ℕ) (w : ℕ → ℝ) (S : ℕ → Fin G → ℕ) :=
  ∑ n ∈ T, w n * ((∑ g, S n g : ℕ) : ℝ)

def second (T : Finset ℕ) (w : ℕ → ℝ) (S : ℕ → Fin G → ℕ) :=
  ∑ n ∈ T, w n * (((∑ g, S n g) + ∑ g, S n g * (S n g - 1) : ℕ) : ℝ)

private theorem row_bound (s : Fin G → ℕ) :
    (∑ g, s g)^2 ≤ (active s).card * ((∑ g, s g) + ∑ g, s g * (s g - 1)) := by
  have h : ∑ g ∈ active s, s g = ∑ g, s g := by
    refine sum_subset (subset_univ _) ?_
    intro g _ hg
    simpa [active] using hg
  have e (g : Fin G) : s g ^ 2 = s g + s g * (s g - 1) := by
    cases s g with
    | zero => decide
    | succ t => simp only [Nat.succ_sub_one]; ring
  have cs := sum_mul_sq_le_sq_mul_sq (active s) (fun _ => (1 : ℕ)) s
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, h] at cs
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  rw [← sum_add_distrib]
  simp_rw [← e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem hit_cauchy (hw : ∀ n ∈ T, 0 ≤ w n) :
    first T w S ^ 2 ≤
      (∑ n ∈ T, w n * ((active (S n)).card : ℝ)) * second T w S := by
  unfold first second
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul T
    (fun n hn => mul_nonneg (hw n hn) (Nat.cast_nonneg _))
    (fun n hn => mul_nonneg (hw n hn) (Nat.cast_nonneg _)) ?_
  intro n _
  have h : ((∑ g, S n g : ℕ) : ℝ) ^ 2 ≤ ((active (S n)).card : ℝ) *
      (((∑ g, S n g) + ∑ g, S n g * (S n g - 1) : ℕ) : ℝ) := by
    exact_mod_cast row_bound (S n)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg (w n))).trans_eq (by ring)

private theorem hit_mass (hw : ∀ n ∈ T, 0 ≤ w n) :
    (∑ n ∈ T, w n * ((active (S n)).card : ℝ)) ≤
    (d : ℝ) * (∑ n ∈ T, w n) + G * (∑ n ∈ useful d T S, w n) := by
  rw [useful, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  split
  · have ub : ((active (S n)).card : ℝ) ≤ G := by
      exact_mod_cast (show (active (S n)).card ≤ G by
        simpa using card_le_univ (active (S n)))
    linarith only [mul_le_mul_of_nonneg_left ub (hw n hn),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (hw n hn)]
  · rename_i h
    have ub : ((active (S n)).card : ℝ) ≤ d := by exact_mod_cast le_of_not_gt h
    linarith only [mul_le_mul_of_nonneg_left ub (hw n hn)]

/-- Retain a fraction η/G² of the mass using the strict moment inequality
in cross-multiplied form. All dimension dependence is explicit. -/
theorem positive_mass_retention (hd : 0 < d) (hg : 0 < G) (hη : 0 < η)
    (hw : ∀ n ∈ T, 0 ≤ w n) (hp : 0 < first T w S)
    (hs : (d : ℝ)*G*(∑ n ∈ T, w n)*second T w S ≤
      ((G : ℝ)-η)*first T w S ^ 2) :
    η * (∑ n ∈ T, w n) ≤ (G : ℝ)^2 * ∑ n ∈ useful d T S, w n := by
  have hp2 := sq_pos_of_pos hp
  have hG : 0 < (G : ℝ) := by exact_mod_cast hg
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have cs := hit_cauchy hw (S:=S)
  have hq : 0 < second T w S := by
    by_contra! h
    exact hp2.not_ge (cs.trans (mul_nonpos_of_nonneg_of_nonpos
      (sum_nonneg fun n hn => mul_nonneg (hw n hn) (Nat.cast_nonneg _)) h))
  have hwq : 0 ≤ (∑ n ∈ T, w n)*second T w S :=
    mul_nonneg (sum_nonneg hw) hq.le
  have wq : (∑ n ∈ T, w n)*second T w S ≤ first T w S ^ 2 := by
    apply le_of_mul_le_mul_left _ hG
    linarith only [mul_le_mul_of_nonneg_left hd' (mul_nonneg hG.le hwq),
      hs, mul_nonneg hη.le hp2.le]
  apply le_of_mul_le_mul_right _ hq
  have cap := cs.trans (mul_le_mul_of_nonneg_right (hit_mass (S:=S) (d:=d) hw) hq.le)
  linarith only [mul_le_mul_of_nonneg_left cap hG.le,hs,mul_le_mul_of_nonneg_left wq hη.le]

/-- The constant is uniform for every trial satisfying the same controlled
moment inequalities, independent of the sites and interval. -/
theorem uniform_retention (hd : 0 < d) (hg : 0 < G) (hμ : 0 < μ)
    (margin : (d:ℝ)*G+d*β*μ < G*μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ {T : Finset ℕ} {w : ℕ → ℝ} {S : ℕ → Fin G → ℕ},
      (∀ n ∈ T, 0 ≤ w n) → ControlledMoments μ β T w S →
      a * (∑ n ∈ T, w n) ≤ ∑ n ∈ useful d T S, w n := by
  let η := (G:ℝ) - ((d:ℝ)*G+d*β*μ)/μ
  have hη : 0 < η := sub_pos.mpr ((div_lt_iff₀ hμ).mpr margin)
  have hG : 0 < (G:ℝ) := by exact_mod_cast hg
  refine ⟨η / (G:ℝ)^2, by positivity, ?_⟩
  intro T w S hw hc
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hG), mul_comm _ ((G:ℝ)^2)]
  let W := ∑ n ∈ T, w n
  let P := first T w S
  let B := ∑ n ∈ T, w n * ((∑ g, S n g * (S n g - 1) : ℕ) : ℝ)
  change 0 < W ∧ μ * W ≤ P ∧ (G : ℝ) * W * B ≤ β * P ^ 2 at hc
  obtain ⟨hW, hj, hl⟩ := hc
  have hp : 0 < P := (mul_pos hμ hW).trans_le hj
  apply positive_mass_retention hd hg hη hw hp
  have hq : second T w S = P + B := by
    simp only [P, first, B, second, Nat.cast_add, mul_add, sum_add_distrib]
  rw [hq, show (G:ℝ)-η = ((d:ℝ)*G+d*β*μ)/μ by unfold η; ring,
    div_mul_eq_mul_div, le_div_iff₀ hμ]
  have diag := mul_le_mul_of_nonneg_right hj (show 0 ≤ (d : ℝ) * G * P by positivity)
  have off := mul_le_mul_of_nonneg_right hl (show 0 ≤ (d : ℝ) * μ by positivity)
  change (d:ℝ) * G * W * (P + B) * μ ≤ _ * P ^ 2
  linarith only [diag, off]

private theorem cardinality {a M C Z : ℝ} {u : Finset ℕ} (hu : u ⊆ T)
    (hw : 0 < ∑ n ∈ T, w n) (ha : 0 < a) (hm : 0 < M)
    (low : a * (∑ n ∈ T, w n) ≤ ∑ n ∈ u, w n)
    (high : M * (∑ n ∈ T, w n ^ 2) ≤ C * (∑ n ∈ T, w n)^2 * Z) :
    a^2 * M ≤ C * (u.card : ℝ) * Z := by
  have cs := sum_mul_sq_le_sq_mul_sq u (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have top := sum_le_sum_of_subset_of_nonneg hu (fun n _ _ => sq_nonneg (w n))
  have bound := (pow_le_pow_left₀ (mul_pos ha hw).le low 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left top (Nat.cast_nonneg _)))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw)
  linarith only [mul_le_mul_of_nonneg_left bound hm.le,
    mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) u.card)]

private theorem largest {ι : Type*} [Fintype ι] (s : Finset ℕ) (hs : s.Nonempty)
    (R : ι → ℕ → Prop) (h : ∀ x ∈ s, ∃ i, R i x) :
    ∃ i : ι, ∃ u : Finset ℕ, u.Nonempty ∧ u ⊆ s ∧ (∀ x ∈ u, R i x) ∧
      s.card ≤ Fintype.card ι * u.card := by
  classical
  let f := fun i => s.filter (R i)
  obtain ⟨x,hx⟩ := hs
  obtain ⟨a,ha⟩ := h x hx
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (f i).card) ⟨a, mem_univ _⟩
  have hpos : (f a).Nonempty := ⟨x,mem_filter.mpr ⟨hx,ha⟩⟩
  have hall : s ⊆ univ.biUnion f := by
    intro y hy
    obtain ⟨j,hj⟩ := h y hy
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hy,hj⟩⟩
  refine ⟨i,f i,card_pos.mp ((card_pos.mpr hpos).trans_le (hi a (mem_univ _))),
    filter_subset _ _,(fun _ h => (mem_filter.mp h).2), ?_⟩
  calc
    _ ≤ (univ.biUnion f).card := card_le_card hall
    _ ≤ ∑ j, (f j).card := card_biUnion_le
    _ ≤ ∑ _j : ι, (f i).card := sum_le_sum hi
    _ = _ := by simp

private def event (A : Fin G × Fin m → ℕ) (d : ℕ)
    (z : (Fin G × Fin m) × (Fin G × Fin m)) (n : ℕ) :=
  z.1.1.val < z.2.1.val ∧ ValidDiff G d z.1.1 z.2.1 ∧
    Nat.Prime (A z.1*n+1) ∧ Nat.Prime (A z.2*n+1)

private theorem extract {A : Fin G × Fin m → ℕ} (hd : 0 < d) (hg : 2*d ≤ G)
    (n : ℕ) (hn : n ∈ useful d T (count A)) : ∃ z, event A d z n := by
  have hn' := (mem_filter.mp hn).2
  have key : ¬ Independent d (active (count A n)) :=
    fun h => hn'.not_ge (cyclic_independence_bound hg h)
  unfold Independent at key
  push Not at key
  obtain ⟨g,hg',k,hk,h⟩ := key
  obtain ⟨i,hi⟩ := card_pos.mp (mem_filter.mp hg').2
  obtain ⟨j,hj⟩ := card_pos.mp (mem_filter.mp hk).2
  by_cases hlt : g.val < k.val
  · exact ⟨((g,i),(k,j)),hlt,h,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
  · have hgt : k.val < g.val := by unfold ValidDiff Nat.dist at h; omega
    exact ⟨((k,j),(g,i)),hgt,by simpa only [ValidDiff,Nat.dist_comm k.val g.val] using h,
      (mem_filter.mp hj).2,(mem_filter.mp hi).2⟩

/-- A common pair of sites works for many parameters. The loss `(G*m)^2`
depends only on the fixed dimension. Neither the weight nor the sites
need to stay constant as the scale changes. -/
theorem popular (hd : 0 < d) (hg : 2*d ≤ G) (hm : 0 < m) (hμ : 0 < μ)
    (margin : (d:ℝ)*G+d*β*μ < G*μ) {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Fin G × Fin m → ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
      {M L : ℝ}, 0 < M → 0 < L → (∀ n ∈ T, 0 ≤ w n) →
      ControlledMoments μ β T w (count A) →
      M * (∑ n ∈ T, w n ^ 2) ≤ C * (∑ n ∈ T, w n)^2 * L^(17*(G*m)) →
      ∃ g h : Fin G, g.val < h.val ∧ ValidDiff G d g h ∧ ∃ i j : Fin m,
        ∃ U : Finset ℕ, U ⊆ T ∧ c*M ≤ (U.card:ℝ)*L^(17*(G*m)) ∧
          ∀ n ∈ U, Nat.Prime (A (g,i)*n+1) ∧ Nat.Prime (A (h,j)*n+1) := by
  have hG : 0 < G := by omega
  obtain ⟨a,ha,h⟩ := uniform_retention hd hG hμ margin
  have hden : 0 < C*((G:ℝ)*m)^2 := by positivity
  refine ⟨a^2 / (C*((G:ℝ)*m)^2), by positivity, ?_⟩
  intro A T w M L hM hL hw hc high
  have low := h hw hc
  have subset : useful d T (count A) ⊆ T := filter_subset _ _
  have bound := cardinality subset hc.1 ha hM low high
  have hs : (useful d T (count A)).Nonempty := by
    obtain h | h := (useful d T (count A)).eq_empty_or_nonempty
    · rw [h,sum_empty] at low
      exact ((mul_pos ha hc.1).not_ge low).elim
    exact h
  obtain ⟨⟨⟨g,i⟩,k,j⟩,U,hu,sub,pair,b⟩ :=
    largest _ hs (event A d) (extract hd hg)
  obtain ⟨x,hx⟩ := hu
  refine ⟨g,k,(pair x hx).1,(pair x hx).2.1,i,j,U,sub.trans subset,?_,
    fun n hn => (pair n hn).2.2⟩
  simp only [Fintype.card_prod,Fintype.card_fin] at b
  have ub : ((useful d T (count A)).card:ℝ) ≤ ((G:ℝ)*m)^2*U.card := by
    rw [sq]; exact_mod_cast b
  rw [div_mul_eq_mul_div,div_le_iff₀ hden]
  refine bound.trans ?_
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ub hC.le)
    (show 0 ≤ L^(17*(G*m)) by positivity)
  exact t.trans_eq (by ring)

end
end Erdos287.Scheme14Retention
