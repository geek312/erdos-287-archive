import Paper287.Walls

/-! Robust high-wall bound, §2.2. Prime counts are finite parameters. -/

namespace Paper287
open Finset Erdos287 Erdos287.Scheme2

/-- The window (2u,2u+2h]. -/
def window (u h : ℕ) := Ioc (2*u) (2*u+2*h)

def highWalls (M : ℕ) (A : Finset ℕ) :=
  (unitStepFinset A).filter (fun w => M < 2*w ∧ w < M)

/-- Occupied primes and twice-primes in the top half. -/
def exceptions (M : ℕ) (A : Finset ℕ) :=
  A.filter (fun n => M < 2*n ∧ n ≤ M ∧ (n.Prime ∨ n % 2 = 0 ∧ (n/2).Prime))

def primeCount (u h : ℕ) := ((Ioc u (u+h)).filter Nat.Prime).card

/-- Joint good starts, with integer threshold t. -/
def goodStarts (M h t : ℕ) :=
  (Ioc (M/4) (M/2-h)).filter (fun u => t ≤ primeCount u h ∧ t ≤ primeCount (2*u) (2*h))

variable {L M h t u : ℕ} {A : Finset ℕ}

/-- In a wall-free interval, membership alternates. -/
private theorem alternate (cv : Cover L M A) {a b : ℕ}
    (lo : L < a) (hi : b ≤ M)
    (no : ∀ n, a ≤ n → n < b → ¬ (n ∈ A ∧ n+1 ∈ A))
    {x : ℕ} (ax : a ≤ x) (xb : x ≤ b) :
    x ∈ A ↔ (Even (x-a) ↔ a ∈ A) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ax
  simp only [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have p := cv.hit (a+k) (by omega) (by omega)
    have q := no (a+k) (by omega) (by omega)
    have r := ih (by omega) (by omega)
    rw [Nat.even_add_one]
    change a+k+1 ∈ A ↔ _
    tauto

/-- Charge each good start either to a wall with weight t or to t exceptional sites. -/
theorem window_charge (cv : Cover L M A) (hM : 4 ≤ M) (low : 2*L < M)
    (hu : u ∈ goodStarts M h t) :
    t ≤ t * ((highWalls M A) ∩ window u h).card + ((exceptions M A) ∩ window u h).card := by
  obtain ⟨rng,small,big⟩ := mem_filter.mp hu
  obtain ⟨u1,u2⟩ := mem_Ioc.mp rng
  have endpt : 2*u+2*h ≤ M := by omega
  by_cases has : ((highWalls M A) ∩ window u h).Nonempty
  · exact le_add_right (Nat.le_mul_of_pos_right t (card_pos.mpr has))
  have no : ∀ n, 2*u+1 ≤ n → n < 2*u+2*h → ¬ (n ∈ A ∧ n+1 ∈ A) := by
    intro n nl nh hn
    exact has ⟨n, mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr hn, by omega, by omega⟩,
        mem_Ioc.mpr ⟨nl,nh.le⟩⟩⟩
  have alt := @alternate L M A cv (2*u+1) (2*u+2*h) (by omega) endpt no
  apply le_add_left
  by_cases odd : 2*u+1 ∈ A
  · refine big.trans (card_le_card ?_)
    intro p hp
    obtain ⟨h₁,hp⟩ := mem_filter.mp hp
    obtain ⟨p1,p2⟩ := mem_Ioc.mp h₁
    have po := hp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at po
    have ha : p ∈ A := (alt p1 p2).mpr
      (iff_of_true (by rw [Nat.even_iff]; omega) odd)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨ha,by omega,by omega,Or.inl hp⟩,h₁⟩
  · refine small.trans (card_le_card_of_injOn (fun q => 2*q) ?_ ?_)
    · intro q hq
      change 2*q ∈ exceptions M A ∩ window u h
      obtain ⟨h₁,hq⟩ := mem_filter.mp hq
      obtain ⟨q1,q2⟩ := mem_Ioc.mp h₁
      have ha : 2*q ∈ A := (alt (x := 2*q) (by omega) (by omega)).mpr
        (iff_of_false (by rw [Nat.even_iff]; omega) odd)
      have prime : (2*q/2).Prime := by rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨ha,by omega,by omega, Or.inr ⟨by omega,prime⟩⟩,
        mem_Ioc.mpr ⟨by omega,by omega⟩⟩
    · intro i _ j _ eq
      dsimp at eq
      omega

/-- Half-open endpoints give multiplicity h even for exceptional sites. -/
theorem window_multiplicity (S T : Finset ℕ) (h : ℕ) :
    ∑ u ∈ S, (T ∩ window u h).card ≤ h * T.card := by
  have exchange : (∑ u ∈ S, (T ∩ window u h).card) =
      ∑ n ∈ T, (S.filter fun u => n ∈ window u h).card := by
    calc
      _ = ∑ u ∈ S, ∑ n ∈ T, if n ∈ window u h then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro u _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter]
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [exchange]
  calc
    _ ≤ ∑ _n ∈ T, h := by
      refine sum_le_sum fun n _ => ?_
      have sub : (S.filter fun u => n ∈ window u h) ⊆ Ico ((n+1)/2-h) ((n+1)/2) := by
        intro u hu
        obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp hu).2
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      exact (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)
    _ = _ := by simp [mul_comm]

/-- Finite version of the incidence estimate in Theorem 1.5(ii). -/
theorem robust_walls (cv : Cover L M A) (hM : 4 ≤ M) (low : 2*L < M) (h t : ℕ) :
    t * (goodStarts M h t).card ≤
      t * (h * (highWalls M A).card) + h * (exceptions M A).card := by
  let S := goodStarts M h t
  calc
    _ = ∑ _u ∈ S, t := by simp [S,mul_comm]
    _ ≤ ∑ u ∈ S, (t * ((highWalls M A) ∩ window u h).card +
        ((exceptions M A) ∩ window u h).card) :=
      sum_le_sum fun _ hu => window_charge cv hM low hu
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (window_multiplicity _ _ _))
        (window_multiplicity _ _ _)


/-- At exact mass one the exception term vanishes, even without a gap condition. -/
theorem exceptions_empty (M44 : 44 < M) (sub : A ⊆ Ioc 0 M)
    (mass : (∑ n ∈ A, (1 : ℚ) / n) = 1) : exceptions M A = ∅ := by
  apply eq_empty_of_forall_notMem
  intro n hn
  obtain ⟨member,lo,_,hp | ⟨par,hq⟩⟩ := mem_filter.mp hn
  · exact no_large_prime_multiple M44 sub mass hp (by omega) n member dvd_rfl
  · exact no_large_prime_multiple M44 sub mass hq (by omega) n member
      ⟨2, by omega⟩

theorem exact_walls (cv : Cover L M A) (M44 : 44 < M) (low : 2*L < M)
    (mass : (∑ n ∈ A, (1 : ℚ) / n) = 1) (h : ℕ) :
    (goodStarts M h 1).card ≤ h * (highWalls M A).card := by
  have sub : A ⊆ Ioc 0 M := fun _ hn =>
    mem_Ioc.mpr ⟨(Nat.zero_le L).trans_lt (mem_Ioc.mp (cv.inside hn)).1,
      (mem_Ioc.mp (cv.inside hn)).2⟩
  simpa only [exceptions_empty M44 sub mass, card_empty, mul_zero, add_zero, one_mul]
    using robust_walls cv (by omega) low h 1


/-- The one-scale input required from a short interval theorem. -/
def badStarts (M h t : ℕ) :=
  (Ioc (M/4) M).filter (fun u => primeCount u h < t)

/-- Transfer a single bad-start count to the two scales. -/
theorem good_density (M h t : ℕ) :
    M ≤ 4 * (goodStarts M h t).card + 8 * (badStarts M h t).card + 4*h + 2 := by
  let S := Ioc (M/4) (M/2-h)
  let B := badStarts M h t
  let D := S.filter fun u => 2*u ∈ B
  have inj : D.card ≤ B.card := by
    apply card_le_card_of_injOn (fun u => 2*u)
    · exact fun _ hu => (mem_filter.mp hu).2
    · intro i _ j _ eq
      dsimp at eq
      omega
  have sub : S ⊆ goodStarts M h t ∪ B ∪ D := by
    intro u hu
    obtain ⟨l,r⟩ := mem_Ioc.mp hu
    have top : 2*u ≤ M := by omega
    by_cases b : u ∈ B
    · exact mem_union_right _ b |> mem_union_left _
    by_cases d : 2*u ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,d⟩)
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hu,?_,?_⟩))
    · exact le_of_not_gt fun e => b (mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,by omega⟩,e⟩)
    · have a : t ≤ primeCount (2*u) h := le_of_not_gt fun e =>
        d (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,top⟩,e⟩)
      refine a.trans (card_le_card ?_)
      intro x hx
      obtain ⟨m,p⟩ := mem_filter.mp hx
      obtain ⟨j,k⟩ := mem_Ioc.mp m
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨j,by omega⟩,p⟩
  have count := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) inj))
  change S.card ≤ (goodStarts M h t).card + (badStarts M h t).card + (badStarts M h t).card at count
  simp only [S, Nat.card_Ioc] at count
  omega

/-- Explicit finite loss from short intervals, the boundary, and occupied exceptional sites. -/
theorem robust_quarter (cv : Cover L M A) (hM : 4 ≤ M) (low : 2*L < M) (h t : ℕ) :
    t * M ≤ 4 * t * (h * (highWalls M A).card) +
      t * (8 * (badStarts M h t).card + 4*h + 2) + 4 * h * (exceptions M A).card := by
  have den := Nat.mul_le_mul_left t (good_density M h t)
  have count := robust_walls cv hM low h t
  linarith only [den,count]

end Paper287
