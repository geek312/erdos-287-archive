import Erdos287.SharedBasic

namespace Erdos287.Scheme1

/-- Telescoping the lower bounds on the consecutive spacings of the first `m` sites. -/
theorem ordered_span_lower_bound (d : ℕ → ℕ) {m h : ℕ} (hm : 0 < m)
    (hgap : ∀ i, i+1 < m → d i + h ≤ d (i+1)) :
    (m-1)*h ≤ d (m-1) - d 0 := by
  have reach (i : ℕ) (hi : i < m) : d 0 + i*h ≤ d i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (Nat.add_le_add_right (ih (by omega)) h).trans (hgap i hi)
  have := reach (m-1) (by omega)
  omega

theorem ternary_constellation_minimal
    {d₁ d₂ d₃ : ℕ} (h0 : 0 < d₁) (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (_hd12 : (d₂ - d₁) ∣ d₁) (_hd23 : (d₃ - d₂) ∣ d₂) (hd13 : (d₃ - d₁) ∣ d₁) :
    2 * min (d₂ - d₁) (d₃ - d₂) ≤ d₃ - d₁ ∧
    (2 * min (d₂ - d₁) (d₃ - d₂) = d₃ - d₁ →
      ∃ h c : ℕ, 0 < h ∧ 0 < c ∧ d₁ = 2 * c * h ∧
        d₂ = (2 * c + 1) * h ∧ d₃ = (2 * c + 2) * h) := by
  constructor
  · omega
  intro heq
  let h := d₂ - d₁
  have hspan : d₃ - d₁ = 2 * h := by dsimp [h]; omega
  obtain ⟨c, hc⟩ := hd13
  rw [hspan] at hc
  have hfirst : d₁ = 2*c*h := by rw [hc]; ring
  refine ⟨h, c, by dsimp [h]; omega, ?_, hfirst, ?_, ?_⟩
  · by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hc
    omega
  · rw [add_mul, one_mul, ← hfirst]; dsimp [h]; omega
  · rw [add_mul, ← hfirst]; dsimp [h]; omega

/-- Equality in the span bound characterizes the dilates of an even-based consecutive triple. -/
theorem ternary_constellation_equality_iff
    {d₁ d₂ d₃ : ℕ} (h0 : 0 < d₁) (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hd12 : (d₂-d₁) ∣ d₁) (hd23 : (d₃-d₂) ∣ d₂) (hd13 : (d₃-d₁) ∣ d₁) :
    2 * min (d₂-d₁) (d₃-d₂) = d₃-d₁ ↔
      ∃ h c : ℕ, 0 < h ∧ 0 < c ∧ d₁ = 2*c*h ∧
        d₂ = (2*c+1)*h ∧ d₃ = (2*c+2)*h := by
  refine ⟨(ternary_constellation_minimal h0 h12 h23 hd12 hd23 hd13).2, ?_⟩
  rintro ⟨h,c,hpos,cpos,rfl,rfl,rfl⟩
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private def block (a b : ℕ) := ∑ m ∈ Finset.Ioc a b, (1 : ℚ) / m

private theorem split_block {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    block a c = block a b + block b c := by
  unfold block
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

theorem eight_mul_min_sub_one_lt_three_mul_max
    {A : Finset ℕ} (hA : IsExceptionalSet A) (hM : 700 ≤ A.max' hA.nonempty) :
    8 * (A.min' hA.nonempty - 1) < 3 * A.max' hA.nonempty := by
  let M := A.max' hA.nonempty
  change 700 ≤ M at hM
  by_contra! hn
  change 3 * M ≤ 8 * (A.min' hA.nonempty - 1) at hn
  let a := (3*M+7)/8
  let b := 9*M/20
  let c := 11*M/20
  let d := 2*M/3
  let e := 4*M/5
  have incl : A ⊆ Finset.Ioc a M := by
    intro x hx
    have lo := A.min'_le x hx
    exact Finset.mem_Ioc.mpr ⟨by dsimp [a]; omega, A.le_max' x hx⟩
  have major : 1 ≤ block a M := by
    rw [← hA.sum_inv_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)
  have ratios : 0 < a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e ≤ M ∧
      5*b ≤ 6*a ∧ 6281*c ≤ 7700*b ∧ 23043*d ≤ 28000*c ∧
      233*e ≤ 280*d ∧ 699*M ≤ 875*e := by
    dsimp [a,b,c,d,e]
    omega
  obtain ⟨ha,hab,hbc,hcd,hde,heM,r₁,r₂,r₃,r₄,r₅⟩ := ratios
  rw [split_block hab (by omega : b ≤ M), split_block hbc (by omega : c ≤ M),
    split_block hcd (by omega : d ≤ M), split_block hde heM] at major
  unfold block at major
  have t₁ := harmonic_block_bound ha hab (by decide) (by decide) r₁
  have t₂ := harmonic_block_bound (by omega : 0 < b) hbc (by decide) (by decide) r₂
  have t₃ := harmonic_block_bound (by omega : 0 < c) hcd (by decide) (by decide) r₃
  have t₄ := harmonic_block_bound (by omega : 0 < d) hde (by decide) (by decide) r₄
  have t₅ := harmonic_block_bound (by omega : 0 < e) heM (by decide) (by decide) r₅
  norm_num only [Nat.cast_ofNat, Nat.reducePow, reduceCtorEq] at t₁ t₂ t₃ t₄ t₅
  linarith only [t₁,t₂,t₃,t₄,t₅,major]

def HasTwoPrimesTernary (n : ℕ) : Prop :=
  (Nat.Prime (6*n+1) ∧ Nat.Prime (4*n+1)) ∨
  (Nat.Prime (4*n+1) ∧ Nat.Prime (3*n+1)) ∨
  (Nat.Prime (6*n+1) ∧ Nat.Prime (3*n+1))

theorem not_exceptionalMax_of_ternary_pair
    {N n M : ℕ} (hN : 50 ≤ N) (hn1 : N ≤ n) (hn2 : 10*n ≤ 11*N)
    (hprime : HasTwoPrimesTernary n) (hM1 : 14*N ≤ M) (hM2 : M ≤ 16*N) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,hA,rfl⟩
  have hmin := eight_mul_min_sub_one_lt_three_mul_max hA (by omega)
  have six (hp : Nat.Prime (6*n+1)) := prime_multiple_excluded hA hp (C := 2)
    (by decide) (by omega) (by change 3 < 6*n+1; omega)
  have four (hp : Nat.Prime (4*n+1)) := prime_multiple_excluded hA hp (C := 3)
    (by decide) (by omega) (by change 11 < 4*n+1; omega)
  have three (hp : Nat.Prime (3*n+1)) := prime_multiple_excluded hA hp (C := 5)
    (by decide) (by omega) (by change 137 < 3*n+1; omega)
  rcases hprime with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
  · rcases hA.gap_le_two (12*n+2) (by omega) (by omega) with h | h
    · exact six hp _ h ⟨2, by omega⟩
    · exact four hq _ h ⟨3, by omega⟩
  · rcases hA.gap_le_two (12*n+3) (by omega) (by omega) with h | h
    · exact four hp _ h ⟨3, by omega⟩
    · exact three hq _ h ⟨4, by omega⟩
  · rcases hA.gap_le_two (6*n+1) (by omega) (by omega) with h | h
    · exact six hp _ h (dvd_refl _)
    · exact three hq _ h ⟨2, by omega⟩

def TernaryClusterHypothesis (N₀ : ℕ) : Prop :=
  50 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∃ n : ℕ, N ≤ n ∧ 10*n ≤ 11*N ∧ HasTwoPrimesTernary n

theorem not_exceptionalMax_ge_of_GEH
    {N₀ : ℕ} (hGEH : TernaryClusterHypothesis N₀) {M : ℕ} (hM : 14*N₀ ≤ M) :
    ¬ ExceptionalMax M := by
  obtain ⟨start,supply⟩ := hGEH
  let N := max N₀ ((M+15)/16)
  have hn : N₀ ≤ N := le_max_left ..
  obtain ⟨n, hlo,hhi,hp⟩ := supply N hn
  exact not_exceptionalMax_of_ternary_pair (start.trans hn) hlo hhi hp
    (by dsimp [N]; omega) (by dsimp [N]; omega)

private theorem card_le_max {A : Finset ℕ} (hA : IsExceptionalSet A) :
    A.card ≤ A.max' hA.nonempty := by
  have sub : A ⊆ Finset.Icc 1 (A.max' hA.nonempty) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hA.two_le x hx), A.le_max' x hx⟩
  simpa using Finset.card_le_card sub

theorem exceptionalMax_finite_of_GEH
    {N₀ : ℕ} (hGEH : TernaryClusterHypothesis N₀) : {M : ℕ | ExceptionalMax M}.Finite := by
  apply (Set.finite_Iio (14*N₀)).subset
  intro M hex
  exact lt_of_not_ge fun h => not_exceptionalMax_ge_of_GEH hGEH h hex

theorem exceptionalArity_finite_of_GEH
    {N₀ : ℕ} (hGEH : TernaryClusterHypothesis N₀) : {k : ℕ | ExceptionalArity k}.Finite := by
  apply (Set.finite_Iio (14*N₀)).subset
  rintro _ ⟨A,hA,rfl⟩
  exact lt_of_not_ge fun h => not_exceptionalMax_ge_of_GEH hGEH (h.trans (card_le_max hA)) ⟨A,hA,rfl⟩

theorem erdos287_completely_solved_of_explicit_GEH
    {N₀ : ℕ} (hGEH : TernaryClusterHypothesis N₀)
    (hPeng : ∀ M, ExceptionalMax M → 2*10^200 < M) (hN₀ : N₀ ≤ 10^199) :
    (∀ M, ¬ ExceptionalMax M) ∧ (∀ k, ¬ ExceptionalArity k) := by
  have bound : 14*N₀ ≤ 2*10^200 := by
    calc
      14*N₀ ≤ 14*10^199 := by omega
      _ ≤ 2*10^200 := by decide
  have allMax (M : ℕ) (hm : ExceptionalMax M) : False :=
    not_exceptionalMax_ge_of_GEH hGEH (bound.trans (hPeng M hm).le) hm
  exact ⟨allMax, fun _ ⟨A,hA,_⟩ => allMax _ ⟨A,hA,rfl⟩⟩

def QuintupleSlopes : Fin 5 → ℕ := ![8190,7560,7371,7280,7020]

def HasTwoPrimesQuintuple (n : ℕ) : Prop :=
  ∃ i j : Fin 5, i < j ∧ Nat.Prime (QuintupleSlopes i*n+1) ∧ Nat.Prime (QuintupleSlopes j*n+1)

/-- The denominator differences and the multipliers giving consecutive multiples. -/
private def denominators : Fin 5 → ℕ := ![72,78,80,81,84]

private theorem pair_data (i j : Fin 5) (h : i < j) :
    let d := denominators j - denominators i
    let s := 589680 / d
    let k := denominators i / d
    d ∣ denominators i ∧ 1 ≤ d ∧ d ≤ 12 ∧ 49140 ≤ s ∧ s ≤ 589680 ∧ k ≤ 84 ∧
      k * QuintupleSlopes i = s ∧ (k+1) * QuintupleSlopes j = s ∧
      7020 ≤ QuintupleSlopes i ∧ 7020 ≤ QuintupleSlopes j := by
  revert i j
  decide

/-- All three inequalities are integral after multiplying by the window denominators. -/
private theorem quintuple_exclusion {s k a b N n M : ℕ}
    (hs : 49140 ≤ s) (hs' : s ≤ 589680) (hk : k ≤ 84)
    (ha : 7020 ≤ a) (hb : 7020 ≤ b) (hka : k*a=s) (hkb : (k+1)*b=s)
    (_hN : 1 ≤ N) (ht : BThreshold 142 < 7020*N) (hn : N ≤ n) (hshort : 40*n ≤ 41*N)
    (hp : Nat.Prime (a*n+1)) (hq : Nat.Prime (b*n+1))
    (hlo : 21*(s*N) ≤ 20*M) (hhi : 25*M ≤ 42*(s*N)) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,hA,rfl⟩
  have slo := Nat.mul_le_mul_right N hs
  have shi := Nat.mul_le_mul_right N hs'
  have an := (Nat.mul_le_mul_right N ha).trans (Nat.mul_le_mul_left a hn)
  have bn := (Nat.mul_le_mul_right N hb).trans (Nat.mul_le_mul_left b hn)
  have low := Nat.mul_le_mul_left s hn
  have high : 40 * (s*n) ≤ 41 * (s*N) := by
    simpa only [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using Nat.mul_le_mul_left s hshort
  have hmin := eight_mul_min_sub_one_lt_three_mul_max hA (by omega)
  have ep := prime_multiple_excluded hA hp (C := 142) (by decide) (by omega) (by omega)
  have eq := prime_multiple_excluded hA hq (C := 142) (by decide) (by omega) (by omega)
  rcases hA.gap_le_two (s*n+k) (by omega) (by omega) with hl | hr
  · apply ep _ hl
    use k
    calc
      s*n+k = (k*a)*n+k := by rw [hka]
      _ = (a*n+1)*k := by ring
  · apply eq _ hr
    use k+1
    calc
      s*n+k+1 = ((k+1)*b)*n+(k+1) := by rw [hkb]; omega
      _ = (b*n+1)*(k+1) := by ring

private theorem lcm_le_threshold (C : ℕ) (hc : 1 ≤ C) : lcmUpTo C ≤ BThreshold C := by
  unfold BThreshold
  simpa only [Nat.div_one] using Finset.single_le_sum
    (f := fun j : ℕ => lcmUpTo C / j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨le_rfl, hc⟩ : 1 ∈ Finset.Icc 1 C)

private theorem threshold_large : 168480 ≤ BThreshold 142 := by
  have d₁ := dvd_lcmUpTo (by decide : 1 ≤ 137) (by decide : 137 ≤ 142)
  have d₂ := dvd_lcmUpTo (by decide : 1 ≤ 139) (by decide : 139 ≤ 142)
  have d₃ := dvd_lcmUpTo (by decide : 1 ≤ 131) (by decide : 131 ≤ 142)
  have hprod := Nat.lcm_dvd (Nat.lcm_dvd d₁.1 d₂.1) d₃.1
  have big := Nat.le_of_dvd d₁.2 hprod
  exact (le_trans (by decide : 168480 ≤ Nat.lcm (Nat.lcm 137 139) 131) big).trans
    (lcm_le_threshold 142 (by decide))

theorem bounded_ratio_hole_gamma_20_of_EH
    {N₀ : ℕ} (hN₀ : BThreshold 142 < 7020*N₀)
    (hEH : ∀ N ≥ N₀, ∃ n, N ≤ n ∧ 40*n ≤ 41*N ∧ HasTwoPrimesQuintuple n) :
    ∀ X : ℚ, (51597*(N₀+1) : ℚ) ≤ X →
      ∃ Y : ℚ, X ≤ Y ∧ (8 : ℚ)/5*Y ≤ 20*X ∧
        ∀ M : ℕ, Y ≤ (M : ℚ) → (M : ℚ) ≤ (8 : ℚ)/5*Y → ¬ ExceptionalMax M := by
  intro X hX
  have hsize := threshold_large
  have hstart : 24 ≤ N₀ := by omega
  have xlo : 51597*25 ≤ X := by
    have q : (24 : ℚ) ≤ N₀ := by exact_mod_cast hstart
    linarith
  let N := ⌈X / 51597⌉₊
  have low : X/51597 ≤ (N : ℚ) := Nat.le_ceil _
  have high : (N : ℚ) < X/51597+1 := Nat.ceil_lt_add_one (by linarith)
  have hN : N₀ ≤ N := by exact_mod_cast (show (N₀ : ℚ) ≤ N by linarith)
  obtain ⟨n,hn,hshort,i,j,hij,hp,hq⟩ := hEH N hN
  let s := 589680 / (denominators j - denominators i)
  let k := denominators i / (denominators j - denominators i)
  obtain ⟨_,_,_,hs,hs',hk,hka,hkb,ha,hb⟩ := pair_data i j hij
  change 49140 ≤ s at hs
  change s ≤ 589680 at hs'
  let Y : ℚ := 21 * (s*N : ℕ) / 20
  have slo : (49140 : ℚ)*N ≤ (s*N : ℕ) := by exact_mod_cast Nat.mul_le_mul_right N hs
  have shi : ((s*N : ℕ) : ℚ) ≤ 589680*N := by exact_mod_cast Nat.mul_le_mul_right N hs'
  refine ⟨Y, ?_, ?_, ?_⟩
  · dsimp only [Y]; linarith
  · dsimp only [Y]; linarith
  · intro M hlo hhi
    apply quintuple_exclusion (k := k) hs hs' hk ha hb hka hkb (by omega : 1 ≤ N)
      (hN₀.trans_le (Nat.mul_le_mul_left _ hN)) hn hshort hp hq
    · exact_mod_cast (show (21 : ℚ)*(s*N : ℕ) ≤ 20*M by dsimp only [Y] at hlo; linarith)
    · exact_mod_cast (show (25 : ℚ)*M ≤ 42*(s*N : ℕ) by dsimp only [Y] at hhi; linarith)

end Erdos287.Scheme1
