import Mathlib

/-! Subset-sum coverage for the intermediate and small prime stages
of the layered clearing argument in §5.3.

The subadditivity and large translate set arguments adapt
Erdos287/Scheme15RowGrowth.lean. The average below uses just twice as
many shifts as points and yields a square-root threshold. -/

namespace Paper287.Residues

open Finset
open scoped Pointwise

variable {q : ℕ} {D : Finset ℕ}

/-- Residues attained by all ordinary subsets. -/
def sums (D : Finset ℕ) (v : ℕ → ZMod q) :=
  D.powerset.image fun E => ∑ n ∈ E, v n

theorem mem_sums {v : ℕ → ZMod q} {b : ZMod q} :
    b ∈ sums D v ↔ ∃ E ⊆ D, ∑ n ∈ E, v n = b := by
  simp [sums]

theorem zero_mem_sums (D : Finset ℕ) (v : ℕ → ZMod q) : 0 ∈ sums D v :=
  mem_sums.mpr ⟨∅,empty_subset _,sum_empty⟩

private theorem insert_le {i : ℕ} (hi : i ∉ D) (v : ℕ → ZMod q) :
    ({v i, 0} : Finset (ZMod q)) + sums D v ⊆ sums (insert i D) v := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨E,hE,rfl⟩ := mem_sums.mp hy
  rw [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact mem_sums.mpr ⟨insert i E, insert_subset_insert i hE,
      sum_insert (show i ∉ E from fun he => hi (hE he))⟩
  · rw [zero_add]
    exact mem_sums.mpr ⟨E,hE.trans (subset_insert _ _),rfl⟩

theorem card_sums (hp : q.Prime) (v : ℕ → ZMod q)
    (hn : ∀ n ∈ D, v n ≠ 0) : min q (D.card + 1) ≤ (sums D v).card := by
  induction D using Finset.induction_on with
  | empty => simp [sums]
  | @insert i D hi ih =>
    have hvi := hn i (mem_insert_self _ _)
    have step := ZMod.cauchy_davenport hp
      (show ({v i, 0} : Finset (ZMod q)).Nonempty from insert_nonempty _ _)
      (show (sums D v).Nonempty from ⟨0,zero_mem_sums D v⟩)
    have h := step.trans (card_le_card (insert_le hi v))
    rw [card_pair hvi] at h
    rw [card_insert_of_notMem hi]
    specialize ih fun n hn' => hn n (mem_insert_of_mem hn')
    omega

/-- The long-pool criterion allows repeated nonzero residues. -/
theorem cover {q : ℕ} (hp : q.Prime) {D : Finset ℕ} (v : ℕ → ZMod q)
    (hn : ∀ n ∈ D, v n ≠ 0) (hk : q-1 ≤ D.card) (b : ZMod q) :
    ∃ E ⊆ D, ∑ n ∈ E, v n = b := by
  let : Fact q.Prime := ⟨hp⟩
  have h := card_sums hp v hn
  rw [min_eq_left (by omega)] at h
  have hf : sums D v = univ :=
    eq_univ_of_card _ ((card_le_univ _).antisymm (by rw [ZMod.card]; exact h))
  exact mem_sums.mp (hf.symm ▸ mem_univ b)

/-! A square-root bound using growth under translation. Unlike the
restricted sumset theorem, this does not prescribe the size of E. -/

private def moved (R : Finset (ZMod q)) (a : ZMod q) :=
  R.filter (fun x => x + a ∉ R)

private def gain (R : Finset (ZMod q)) (a : ZMod q) := (moved R a).card

private theorem subadditive (R : Finset (ZMod q)) (a b : ZMod q) :
    gain R (a+b) ≤ gain R a + gain R b := by
  have sub : moved R (a+b) ⊆ moved R a ∪ (moved R b).image (· - a) := by
    intro x hx
    obtain ⟨h,hn⟩ := mem_filter.mp hx
    rw [← add_assoc] at hn
    by_cases ha : x + a ∈ R
    · exact mem_union_right _ (mem_image.mpr ⟨x + a,mem_filter.mpr ⟨ha,hn⟩,by simp⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨h,ha⟩)
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private theorem many_translates [NeZero q] (hp : q.Prime) (R A : Finset (ZMod q)) (nz : 0 ∉ A)
    (F : ℕ) (h : ∀ a ∈ A, gain R a ≤ F) (j : ℕ) :
    min q (1 + j * A.card) ≤ (univ.filter (fun x => gain R x ≤ j*F)).card := by
  let : Fact q.Prime := ⟨hp⟩
  have hz : gain R 0 = 0 := by simp [gain, moved]
  have ne (i : ℕ) : (univ.filter (fun x => gain R x ≤ i*F)).Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_univ _,by simp [hz]⟩⟩
  induction j with
  | zero =>
    have b := card_pos.mpr (ne 0)
    omega
  | succ j ih =>
    let S := univ.filter (fun x => gain R x ≤ j*F)
    have sub : S + insert 0 A ⊆ univ.filter (fun x => gain R x ≤ (j+1)*F) := by
      intro x hx
      obtain ⟨s,hs,a,ha,rfl⟩ := mem_add.mp hx
      have b := (mem_filter.mp hs).2
      have u : gain R a ≤ F := (mem_insert.mp ha).elim (fun he => by rw [he,hz];omega) (h a)
      exact mem_filter.mpr ⟨mem_univ _,(subadditive R _ _).trans
        (by rw [Nat.succ_mul]; exact Nat.add_le_add b u)⟩
    have v := ZMod.cauchy_davenport hp (ne j) (insert_nonempty 0 A)
    refine le_trans ?_ (v.trans (card_le_card sub))
    rw [card_insert_of_notMem nz,Nat.succ_mul]
    omega

/-- In the average over at least twice as many shifts as points, any
point remains in R for at most #R of these shifts. -/
private theorem average_gain (R S : Finset (ZMod q)) (hr : 0 < R.card)
    (hs : 2 * R.card ≤ S.card) {F : ℕ} (hf : ∀ s ∈ S, gain R s ≤ F) :
    R.card ≤ 2 * F := by
  have ht : S.card * R.card ≤ 2 * (S.card * F) := by
    have le (x : ZMod q) :
        S.card ≤ 2 * (S.filter fun s => x+s ∉ R).card := by
      have b : (S.filter fun s => x+s ∈ R).card ≤ R.card := by
        apply card_le_card_of_injOn (fun s => x+s)
        · exact fun s h => (mem_filter.mp h).2
        · exact fun _ _ _ _ e => add_left_cancel e
      have eq := Finset.card_filter_add_card_filter_not (s := S) (fun s => x+s ∈ R)
      omega
    calc
      _ = ∑ _x ∈ R, S.card := by simp [mul_comm]
      _ ≤ ∑ x ∈ R, 2 * (S.filter fun s => x+s ∉ R).card := sum_le_sum fun x _ => le x
      _ = 2 * ∑ s ∈ S, gain R s := by
        rw [← Finset.mul_sum]
        exact congrArg (2 * ·)
          (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x s : ZMod q => x+s ∉ R))
      _ ≤ 2 * ∑ _s ∈ S, F := Nat.mul_le_mul_left _ (sum_le_sum hf)
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card by omega)
  rwa [mul_left_comm S.card]

/-- A nonzero pool contains a useful shift until the subset sums
have passed half of the field. -/
private theorem gain_exists (hp : q.Prime) {R A : Finset (ZMod q)} {k : ℕ}
    (nz : 0 ∉ A) (hr : 2 * R.card ≤ q) (hk : 0 < k)
    (kr : k ≤ R.card) (ka : k ≤ A.card) :
    ∃ a ∈ A, k ≤ 6 * gain R a := by
  let : Fact q.Prime := ⟨hp⟩
  let j := 2 * R.card / k + 1
  obtain ⟨a,ha,hmax⟩ := exists_max_image A (gain R) (card_pos.mp (hk.trans_le ka))
  have lb : 2 * R.card < k * j := Nat.lt_mul_div_succ _ hk
  have ub : k * j ≤ 3 * R.card := by
    unfold j
    rw [mul_add,mul_one]
    have h := Nat.mul_div_le (2 * R.card) k
    omega
  let S := univ.filter (fun x => gain R x ≤ j * gain R a)
  have hs : 2 * R.card ≤ S.card := by
    have hj := lb.trans_le (Nat.mul_le_mul_right j ka)
    rw [mul_comm A.card] at hj
    exact le_trans (le_min hr (by omega)) (many_translates hp R A nz _ hmax j)
  have hu : R.card ≤ 2 * (j * gain R a) :=
    average_gain R S (hk.trans_le kr) hs (fun _ h => (mem_filter.mp h).2)
  refine ⟨a,ha,Nat.le_of_mul_le_mul_left ?_ (hk.trans_le kr)⟩
  calc
    R.card * k ≤ 2 * (j * gain R a) * k := Nat.mul_le_mul_right _ hu
    _ = 2 * (k * j) * gain R a := by ring
    _ ≤ 2 * (3 * R.card) * gain R a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ub)
    _ = R.card * (6 * gain R a) := by ring

private theorem add_sums {A B : Finset ℕ} (dis : Disjoint A B) (v : ℕ → ZMod q) :
    sums A v + sums B v ⊆ sums (A ∪ B) v := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨E,hE,rfl⟩ := mem_sums.mp hx
  obtain ⟨F,hF,rfl⟩ := mem_sums.mp hy
  exact mem_sums.mpr ⟨E ∪ F, union_subset_union hE hF, sum_union (dis.mono hE hF)⟩

private theorem extend_sums {E : Finset ℕ} {i : ℕ} (hi : i ∉ E) (v : ℕ → ZMod q) :
    (sums E v).card + gain (sums E v) (v i) ≤ (sums (insert i E) v).card := by
  let R := sums E v
  let T := (moved R (v i)).image (· + v i)
  have hd : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hy).2 hx
  have hs : R ∪ T ⊆ sums (insert i E) v := by
    intro x hx
    apply insert_le hi
    rcases mem_union.mp hx with h | h
    · exact mem_add.mpr ⟨0,by simp,x,h,zero_add _⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_add.mpr ⟨v i,by simp,y,(mem_filter.mp hy).1,add_comm _ _⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd, show T.card = gain R (v i) from
    card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at hc
  exact hc

/-- Greedy growth. At step j both the current set of sums and the
remaining pool have at least j+1 elements, until half the field is reached. -/
private theorem greedy (hp : q.Prime) (v : ℕ → ZMod q)
    (hn : ∀ n ∈ D, v n ≠ 0) (hi : Set.InjOn v (D : Set ℕ))
    (m : ℕ) (hk : 2 * m ≤ D.card) :
    ∃ E ⊆ D, E.card ≤ m ∧
      (q < 2 * (sums E v).card ∨ E.card = m ∧ m ^ 2 ≤ 12 * (sums E v).card) := by
  induction m with
  | zero => exact ⟨∅,empty_subset _,by simp,Or.inr (by simp)⟩
  | succ j ih =>
    obtain ⟨E,hE,he,hr⟩ := ih (by omega)
    by_cases half : q < 2 * (sums E v).card
    · exact ⟨E,hE,by omega,Or.inl half⟩
    obtain ⟨eq,hg⟩ := hr.resolve_left half
    have hleft : j+1 ≤ (D \ E).card := by
      rw [card_sdiff_of_subset hE]
      omega
    have hk' : j+1 ≤ ((D \ E).image v).card := by
      rw [card_image_of_injOn (hi.mono (show ((D \ E : Finset ℕ) : Set ℕ) ⊆ D from
        fun _ hx => (mem_sdiff.mp hx).1))]
      exact hleft
    have nz : 0 ∉ (D \ E).image v := by
      intro h
      obtain ⟨i,hmem,hi⟩ := mem_image.mp h
      exact hn _ (mem_sdiff.mp hmem).1 hi
    have pos := card_pos.mpr (show (sums E v).Nonempty from ⟨0,zero_mem_sums _ _⟩)
    have lin := card_sums hp v (D := E) (fun n h => hn _ (hE h))
    have larger : j+1 ≤ (sums E v).card := by omega
    obtain ⟨a,ha,good⟩ := gain_exists hp nz (le_of_not_gt half)
      (Nat.succ_pos j) larger hk'
    obtain ⟨i,hmem,rfl⟩ := mem_image.mp ha
    obtain ⟨hid,hie⟩ := mem_sdiff.mp hmem
    refine ⟨insert i E, insert_subset hid hE, by rw [card_insert_of_notMem hie];omega,
      Or.inr ⟨by rw [card_insert_of_notMem hie,eq],?_⟩⟩
    have ex := extend_sums hie v
    nlinarith

/-- Two disjoint pools of sums exceeding half the field cover all residues.
The resulting subset has at most 2m elements, with no prescribed length. -/
theorem cover_distinct_bounded {q : ℕ} (hp : q.Prime) {D : Finset ℕ} (v : ℕ → ZMod q)
    (hn : ∀ n ∈ D, v n ≠ 0) (hi : Set.InjOn v (D : Set ℕ))
    {m : ℕ} (hk : 3 * m ≤ D.card) (hm : 6 * q < m ^ 2) (b : ZMod q) :
    ∃ E ⊆ D, E.card ≤ 2 * m ∧ ∑ n ∈ E, v n = b := by
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨A,hA,ha,sa⟩ := greedy hp v hn hi m (by omega)
  have sub : D \ A ⊆ D := sdiff_subset
  have rem : 2 * m ≤ (D \ A).card := by rw [card_sdiff_of_subset hA];omega
  obtain ⟨B,hB,hb,sb⟩ := greedy hp v (D := D \ A) (fun n h => hn _ (sub h))
    (hi.mono sub) m rem
  have dis : Disjoint A B := (disjoint_sdiff_self_right).mono_right hB
  have hx := ZMod.cauchy_davenport hp (show (sums A v).Nonempty from ⟨0,zero_mem_sums _ _⟩)
    (show (sums B v).Nonempty from ⟨0,zero_mem_sums _ _⟩)
  have hc : q ≤ (sums (A ∪ B) v).card := by
    apply le_trans _ (hx.trans (card_le_card (add_sums dis v)))
    omega
  have hf : sums (A ∪ B) v = univ :=
    eq_univ_of_card _ ((card_le_univ _).antisymm (by rw [ZMod.card]; exact hc))
  obtain ⟨E,hE,he⟩ := mem_sums.mp (show b ∈ sums (A ∪ B) v by rw [hf];simp)
  have small := (card_le_card hE).trans (card_union_le A B)
  exact ⟨E,hE.trans (union_subset hA (hB.trans sub)),by omega,he⟩

theorem cover_distinct {q : ℕ} (hp : q.Prime) {D : Finset ℕ} (v : ℕ → ZMod q)
    (hn : ∀ n ∈ D, v n ≠ 0) (hi : Set.InjOn v (D : Set ℕ))
    {m : ℕ} (hk : 3 * m ≤ D.card) (hm : 6 * q < m ^ 2) (b : ZMod q) :
    ∃ E ⊆ D, ∑ n ∈ E, v n = b := by
  obtain ⟨E,hE,_,he⟩ := cover_distinct_bounded hp v hn hi hk hm b
  exact ⟨E,hE,he⟩

/-- A uniform square-root criterion sufficient for the short cofactor
intervals in §5.3 whenever the pool size divided by √q tends to infinity. -/
theorem cover_sqrt {q : ℕ} (hp : q.Prime) {D : Finset ℕ} (v : ℕ → ZMod q)
    (hn : ∀ n ∈ D, v n ≠ 0) (hi : Set.InjOn v (D : Set ℕ))
    (hk : 9 * Real.sqrt q ≤ (D.card : ℝ)) (b : ZMod q) :
    ∃ E ⊆ D, ∑ n ∈ E, v n = b := by
  by_cases h : q < 4
  · have h1 : (1 : ℝ) ≤ Real.sqrt q := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
      exact_mod_cast hp.one_le
    have hh : 9 ≤ D.card := by exact_mod_cast (show (9 : ℝ) ≤ D.card by linarith)
    exact cover hp v hn (by omega) b
  have hq : 2 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (show 2 ^ 2 ≤ q by omega)
  let m := D.card / 3
  apply cover_distinct hp v hn hi (m := m) (by unfold m;omega) _ b
  have hm : (D.card : ℝ) ≤ 3 * (m : ℝ) + 2 := by
    exact_mod_cast (show D.card ≤ 3 * m + 2 by unfold m;omega)
  have hb : (5/2 : ℝ) * Real.sqrt q ≤ m := by linarith
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (5/2 : ℝ) * Real.sqrt q) hb 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hs
  have hpos : 0 < (q : ℝ) := by exact_mod_cast hp.pos
  exact_mod_cast (show 6 * (q : ℝ) < (m : ℝ)^2 by linarith)

/-- In a half-open interval of length at most q all the residues,
and hence their multiplicative inverses, are distinct. -/
theorem inverses_inj (hp : q.Prime) (hd : ∀ m ∈ D, ∀ n ∈ D, m < n + q) :
    Set.InjOn (fun m : ℕ => (m : ZMod q)⁻¹) (D : Set ℕ) := by
  let : Fact q.Prime := ⟨hp⟩
  intro m hm n hn he
  have h : m ≡ n [MOD q] := (ZMod.natCast_eq_natCast_iff m n q).mp (inv_injective he)
  exact le_antisymm (h.le_of_lt_add (hd m hm n hn)) (h.symm.le_of_lt_add (hd n hn m hm))

/-- A single criterion for the two alternatives in Stage 2. -/
theorem cover_inverses (hp : q.Prime) (hn : ∀ n ∈ D, ¬ q ∣ n)
    (hk : q - 1 ≤ D.card ∨
      ((∀ m ∈ D, ∀ n ∈ D, m < n + q) ∧ 9 * Real.sqrt q ≤ (D.card : ℝ)))
    (b : ZMod q) : ∃ E ⊆ D, ∑ n ∈ E, (n : ZMod q)⁻¹ = b := by
  let : Fact q.Prime := ⟨hp⟩
  have nz (m : ℕ) (hm : m ∈ D) : (m : ZMod q)⁻¹ ≠ 0 :=
    inv_ne_zero (mt (ZMod.natCast_eq_zero_iff m q).mp (hn m hm))
  rcases hk with h | ⟨hd,h⟩
  · exact cover hp (fun m => (m : ZMod q)⁻¹) nz h b
  · exact cover_sqrt hp (fun m => (m : ZMod q)⁻¹) nz (inverses_inj hp hd) h b

end Paper287.Residues
