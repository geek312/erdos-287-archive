import Paper287.Schedule
import Paper287.Pools
import Paper287.Residues

/-! From concrete sets of cofactors to a four-stage descent plan.
The inputs do not depend on a current target residue or on earlier
choices of subsets. -/

namespace Paper287.PrimeSupply

open Finset Paper287.Rounded Paper287.Descent Paper287.Schedule

/-- The product remaining after Stage 1. -/
def belowLarge (M Y Z : ℕ) :=
  (middle M Z Y).prod * ((excess M Y).prod * ((twos M).prod * oddLcm Y))

/-- Separated phases on a cofactor pool, for every nonzero frequency. -/
def Separated (q : ℕ) [NeZero q] (D : Finset ℕ) : Prop :=
  ∃ τ K : ℝ, 0 ≤ τ ∧
    (∀ h ≠ (0 : ZMod q), ∃ G ⊆ D, K ≤ (G.card : ℝ) ∧
      ∀ m ∈ G, τ ≤ Fourier.distance (h * (m : ZMod q)⁻¹)) ∧
    Real.log q < 2 * (K * τ^2)

/-- The long and short alternatives for the intermediate primes. -/
def Enough (q : ℕ) (D : Finset ℕ) : Prop :=
  q - 1 ≤ D.card ∨ ((∀ m ∈ D, ∀ n ∈ D, m < n + q) ∧ 9 * Real.sqrt q ≤ (D.card : ℝ))

/-- Explicit cofactor hypotheses. For the short interval option we use
the elementary square-root bound, with no prescribed size of the solution. -/
structure Supply (M X Y Z : ℕ) (U : Finset ℕ) : Prop where
  y : 2 ≤ Y
  yz : Y ≤ Z
  first : ∀ q ∈ Ioc Z X, ∀ hq : q.Prime,
    letI : Fact q.Prime := ⟨hq⟩
    ∃ D : Finset ℕ, (∀ m ∈ D, m ∣ belowLarge M Y Z ∧ q*m ∈ U) ∧ Separated q D
  second : ∀ q ∈ Ioc Y Z, q.Prime → ∀ f, 1 ≤ f → f ≤ cap M q →
    ∃ D : Finset ℕ, (∀ m ∈ D, m ∣ oddLcm Y ∧ q^f*m ∈ U) ∧ Enough q D
  third : ∀ q ∈ Ioc 2 Y, q.Prime → ∀ f, Nat.log q Y < f → f ≤ cap M q →
    ∃ D : Finset ℕ, (∀ m ∈ D, m ∣ oddLcm Y ∧ ¬ q ∣ m ∧ q^f*m ∈ U) ∧ q - 1 ≤ D.card
  binary : ∀ i, 1 ≤ i → i ≤ cap M 2 → ∃ u, u ∣ oddLcm Y ∧ 2^i * u ∈ U

variable {M X Y Z q Q r j e k lo hi : ℕ} {U : Finset ℕ}

/-- The precise q-part of the odd lcm at any odd prime up to Y. -/
theorem split_odd (hp : q.Prime) (ho : 2 < q) (hy : q ≤ Y) :
    ∃ k, oddLcm Y = q ^ Nat.log q Y * k ∧ ¬ q ∣ k := by
  have hd : q ^ Nat.log q Y ∣ oddLcm Y := by
    refine dvd_lcm (f := id) (b := q ^ Nat.log q Y) (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero), Nat.pow_log_le_self q (by omega)⟩,
      (hp.odd_of_ne_two (by omega)).pow⟩)
  have hQ : oddLcm Y ∣ Nat.lcmUpto Y :=
    lcm_dvd fun _ hn => dvd_lcm (f := id) (mem_filter.mp hn).1
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,hk,fun h => ?_⟩
  have bad : q ^ (Nat.log q Y + 1) ∣ Nat.lcmUpto Y := by
    rw [pow_succ]
    exact dvd_trans (mul_dvd_mul_left _ h) (hk ▸ hQ)
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
    Nat.factorization_lcmUpto _ hp] at bad
  omega

private theorem excludes (hp : q.Prime) (f : ℕ → ℕ) (hu : hi < q) :
    ¬ q ∣ (blocks lo hi f).prod := by
  intro hd
  obtain ⟨a,ha,hqa⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain ⟨p,hp',he⟩ := List.mem_flatMap.mp ha
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp he
  have pb := List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp hp').1)
  have hn := Nat.le_of_dvd (show 0 < a from
    (of_decide_eq_true (List.mem_filter.mp hp').2).2.pos) hqa
  omega

private theorem excludes_two (hp : q.Prime) (ho : 2 < q) :
    ¬ q ∣ (twos M).prod := by
  rw [twos,List.prod_replicate]
  exact fun h => ho.not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))

/-- When processing a prime, all later blocks contribute a unit factor.
This proof works for every ordering without repeated prime blocks. -/
private theorem along_blocks (f : ℕ → ℕ)
    (step : ∀ q ∈ Ioc lo hi, q.Prime → ∀ t, ¬ q ∣ t →
      Along Layer (t * Q) U (List.replicate (f q) q)) :
    Along Layer Q U (blocks lo hi f) := by
  suffices ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p ∈ Ioc lo hi ∧ p.Prime) →
      Along Layer Q U (l.flatMap fun p => List.replicate (f p) p) by
    apply this
    · exact List.Nodup.filter _ (List.nodup_reverse.mpr List.nodup_range)
    · intro p hp
      obtain ⟨hm,hdec⟩ := List.mem_filter.mp hp
      obtain ⟨hl,pr⟩ := of_decide_eq_true hdec
      exact ⟨mem_Ioc.mpr ⟨hl,Nat.le_of_lt_succ (List.mem_range.mp (List.mem_reverse.mp hm))⟩,pr⟩
  intro l
  induction l with
  | nil => exact fun _ _ => trivial
  | cons p l ih =>
    intro nd ok
    obtain ⟨hI, hp⟩ := ok p List.mem_cons_self
    have tail := fun a ha => ok a (List.mem_cons_of_mem p ha)
    rw [List.flatMap_cons]
    apply Descent.append _ (ih nd.of_cons tail)
    apply step p hI hp
    intro hd
    obtain ⟨a,ha,hpa⟩ := hp.prime.dvd_prod_iff.mp hd
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp ha
    have hs := (List.mem_replicate.mp he).2
    subst a
    have heq := (Nat.prime_dvd_prime_iff_eq hp (tail x hx).2).mp hpa
    exact (List.nodup_cons.mp nd).1 (heq.symm ▸ hx)

/-- Process the repeated q block ending above the baseline exponent e. -/
private theorem block (hp : q.Prime) (hQ : Q = q^e * k) (unit : ¬ q ∣ k)
    (pick : ∀ f, e < f → f ≤ e + j →
      ∃ D : Finset ℕ, (∀ m ∈ D, m ∣ k ∧ q^f*m ∈ U) ∧ Enough q D) :
    Along Layer Q U (List.replicate j q) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    rw [List.replicate_succ]
    refine ⟨hp,?_,ih (fun f hf hg => pick f hf (by omega))⟩
    obtain ⟨D,hD,hsize⟩ := pick (e + j + 1) (by omega) (by omega)
    have pool : Pools.Pool q ((List.replicate j q).prod * Q) (q^(e+j+1)) k D U := by
      refine ⟨pow_pos hp.pos _,?_,unit,fun m hm => (hD m hm).1,fun m hm => (hD m hm).2⟩
      rw [List.prod_replicate, hQ, pow_succ, pow_add]
      ring
    apply Pools.cofactor hp pool
    exact Residues.cover_inverses hp
      (fun m hm h => unit (h.trans (hD m hm).1)) hsize

private theorem unit_below (h : Supply M X Y Z U) (hp : q.Prime) (hZ : Z < q) :
    ¬ q ∣ belowLarge M Y Z := by
  have hY := h.yz.trans_lt hZ
  unfold belowLarge
  rw [hp.dvd_mul, hp.dvd_mul, hp.dvd_mul]
  exact not_or.mpr ⟨excludes hp _ hZ, not_or.mpr ⟨excludes hp _ hY,
    not_or.mpr ⟨excludes_two hp (h.y.trans_lt hY), (oddLcm_valid Y).2 q hp hY⟩⟩⟩

theorem stage_one (h : Supply M X Y Z U) :
    Along Layer (belowLarge M Y Z) U (large X Z) := by
  apply along_blocks
  intro p hI hp t ht
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨D,hD,τ,K,hτ,many,far⟩ := h.first p hI hp
  have hn : ¬ p ∣ t * belowLarge M Y Z := mt hp.dvd_mul.mp
    (not_or.mpr ⟨ht,unit_below h hp (mem_Ioc.mp hI).1⟩)
  simp only [List.replicate_one, Along,List.prod_nil,one_mul]
  refine ⟨hp,Pools.phase_layer hp ?_,trivial⟩
  exact ⟨t * belowLarge M Y Z,D,τ,K,⟨hp.pos,rfl,hn,
    fun m hm => dvd_mul_of_dvd_right (hD m hm).1 _,fun m hm => (hD m hm).2⟩,
    hτ,many,far⟩

theorem stage_two (h : Supply M X Y Z U) :
    Along Layer ((excess M Y).prod * ((twos M).prod * oddLcm Y)) U (middle M Z Y) := by
  apply along_blocks
  intro p hI hp t ht
  have hY := (mem_Ioc.mp hI).1
  apply block hp (e := 0) (k := t * ((excess M Y).prod * ((twos M).prod * oddLcm Y)))
    (by simp)
  · rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul]
    exact not_or.mpr ⟨ht,not_or.mpr ⟨excludes hp _ hY,not_or.mpr
      ⟨excludes_two hp (h.y.trans_lt hY),(oddLcm_valid Y).2 p hp hY⟩⟩⟩
  intro f hf hf'
  obtain ⟨D,hD,size⟩ := h.second p hI hp f hf (by simpa using hf')
  refine ⟨D,fun m hm => ⟨?_,(hD m hm).2⟩,size⟩
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hD m hm).1 _) _) _

theorem stage_three (h : Supply M X Y Z U) :
    Along Layer ((twos M).prod * oddLcm Y) U (excess M Y) := by
  apply along_blocks
  intro p hI hp t ht
  obtain ⟨ho,hy⟩ := mem_Ioc.mp hI
  obtain ⟨k,hQ,hk⟩ := split_odd hp ho hy
  apply block hp (e := Nat.log p Y) (k := t * ((twos M).prod * k)) (by rw [hQ];ring)
  · rw [hp.dvd_mul,hp.dvd_mul]
    exact not_or.mpr ⟨ht,not_or.mpr ⟨excludes_two hp ho,hk⟩⟩
  intro f hf hf'
  obtain ⟨D,hD,size⟩ := h.third p hI hp f hf (by omega)
  refine ⟨D,fun m hm => ⟨?_,(hD m hm).2.2⟩,Or.inl size⟩
  obtain ⟨hd,hmp,_⟩ := hD m hm
  rw [hQ] at hd
  have hc := (hp.coprime_iff_not_dvd.mpr hmp).symm.pow_right (Nat.log p Y)
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hc.dvd_of_dvd_mul_left hd) _) _

/-- The independent prime-by-prime hypotheses imply all the required
residue choices for the full descending list, with the actual suffix grids. -/
theorem plan {M X Y Z : ℕ} {U : Finset ℕ} (h : Supply M X Y Z U) :
    Descent.Along Descent.Layer (Rounded.oddLcm Y) U (Schedule.schedule M X Y Z) := by
  unfold schedule
  apply Descent.append
  · rw [List.prod_append,List.prod_append,mul_assoc,mul_assoc]
    exact stage_one h
  apply Descent.append
  · rw [List.prod_append,mul_assoc]
    exact stage_two h
  exact Descent.append (stage_three h) (Pools.binary (Pools.odd_grid Y) h.binary)

/-- The large-stage cofactor divisibility in Supply.first follows
from the exact-site condition and the square-root cutoff alone.
No size comparison with Y is needed. -/
theorem cofactor_dvd_belowLarge {L m : ℕ} (hq : q ∈ Ioc Z X)
    (hsq : M < (Z+1)^2) (hU : U ⊆ Ioc L M)
    (he : ∀ n ∈ U, ExactSite M X n) (hm : q*m ∈ U) :
    m ∣ belowLarge M Y Z := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (hU hm)
  have hqZ := (mem_Ioc.mp hq).1
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hl)
  have hd : m ∣ q*m := dvd_mul_left _ _
  have hmM := (Nat.le_of_dvd (Nat.zero_le _ |>.trans_lt hl) hd).trans hu
  have hmZ : m ≤ Z := by
    by_contra! hg
    have hx : (Z+1)^2 ≤ q*m := by
      rw [sq]
      exact Nat.mul_le_mul hqZ hg
    exact hsq.not_ge (hx.trans hu)
  have he' : ExactSite M Z m :=
    ⟨fun _ _ h => (Nat.le_of_dvd hm0 h).trans hmZ,
      fun p g hp hg h => (he _ hm).2 p g hp hg (h.trans hd)⟩
  have empty : large Z Z = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨a,ha,_⟩ := List.mem_flatMap.mp hp
    obtain ⟨hr,hdec⟩ := List.mem_filter.mp ha
    have lt := (of_decide_eq_true hdec).1
    have le := List.mem_range.mp (List.mem_reverse.mp hr)
    omega
  simpa only [schedule, empty, List.nil_append, List.prod_append, mul_assoc, belowLarge]
    using universal (Y := Y) hsq hm0 hmM he'

end Paper287.PrimeSupply
