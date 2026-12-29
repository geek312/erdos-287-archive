import Divisors287.FourRows
import Erdos287.WeightedBV.DivisorMean

/-! A prime in a least common multiple must occur at least once.
For squarefree inputs this leaves fifteen, rather than sixteen, choices. -/
namespace Erdos287.Denominator
open Finset WeightedBV
noncomputable section
set_option maxHeartbeats 1300000

def patterns : Finset (Finset (Fin 4)) := univ.erase ∅

theorem patterns_card : patterns.card = 15 := by
  rw [patterns, card_erase_of_mem (mem_univ _),card_univ,Fintype.card_finset,Fintype.card_fin]
  decide

theorem ordered_for_primes (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime) :
    orderedDivisor 15 (∏ p ∈ t, p) = 15^t.card := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t h ih =>
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have a := hp p (mem_insert_self _ _)
    have hd : p.Coprime (∏ q ∈ t, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes a (ht q hq)).mpr (fun e => h (e.symm ▸ hq))
    have eq : orderedDivisor 15 p = 15 := by
      simpa using orderedDivisor_prime_pow a 15 1
    rw [prod_insert h,(orderedDivisor_multiplicative _).map_mul_of_coprime hd,eq,
      ih ht,card_insert_of_notMem h,pow_succ,mul_comm]

variable {k : ℕ} {q : Fin k → ℕ} {d : Fin 4 → Fin k → ℕ}

theorem row_sub (e : freq d = q) (hq : ∀ i, q i ≠ 0) (j : Fin 4) (i : Fin k) :
    (d j i).primeFactors ⊆ (q i).primeFactors := by
  refine Nat.primeFactors_mono ?_ (hq i)
  rw [← e]
  exact dvd_lcm (f:=fun r => d r i) (mem_univ _)

theorem coord_count (e : freq d = q) (hq : ∀ i, q i ≠ 0)
    (hd : ∀ j i, Squarefree (d j i)) (i : Fin k) :
    orderedDivisor 15 (q i) = 15^(q i).primeFactors.card := by
  have a : (∏ p ∈ (q i).primeFactors, p) = q i := by
    refine Nat.dvd_antisymm (Nat.prod_primeFactors_dvd _) ?_
    conv_lhs => rw [← e]
    apply Finset.lcm_dvd
    intro j _
    have u := prod_dvd_prod_of_subset _ _ (fun p => p) (row_sub e hq j i)
    rwa [Nat.prod_primeFactors_of_squarefree (hd j i)] at u
  conv_lhs => rw [← a]
  exact ordered_for_primes _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1)

theorem occurs (e : freq d = q) (hq : ∀ i, q i ≠ 0) (i : Fin k)
    (p : ℕ) (hp : p ∈ (q i).primeFactors) :
    (univ.filter fun j => p ∈ (d j i).primeFactors) ∈ patterns := by
  obtain ⟨pr,u,_⟩ := Nat.mem_primeFactors.mp hp
  rw [← e] at u
  obtain ⟨j,_,hj⟩ := ((Nat.prime_iff.mp pr).dvd_finsetProd_iff
    (fun j => d j i)).mp (u.trans (lcm_dvd_prod _ _))
  have a := hq i
  rw [← e] at a
  exact mem_erase.mpr ⟨(show (univ.filter fun j => p ∈ (d j i).primeFactors).Nonempty from
    ⟨j,mem_filter.mpr ⟨mem_univ _,Nat.mem_primeFactors.mpr ⟨pr,hj,
      lcm_ne_zero_iff.mp a _ (mem_univ _)⟩⟩⟩).ne_empty,mem_univ _⟩

theorem pattern_bound (B : Finset (Fin 4 → Fin k → ℕ)) (hq : ∀ i, q i ≠ 0)
    (hr : ∀ d ∈ B, freq d = q) (hd : ∀ d ∈ B, ∀ j i, Squarefree (d j i)) :
    B.card ≤ ∏ i, orderedDivisor 15 (q i) := by
  classical
  by_cases he : B.Nonempty
  · let f : B → ((i : Fin k) → ↥(q i).primeFactors → ↥patterns) :=
      fun b i p => ⟨univ.filter (fun j => p.val ∈ (b.val j i).primeFactors),
        occurs (hr _ b.property) hq i p.val p.property⟩
    have inj : Function.Injective f := by
      intro b c h
      apply Subtype.ext
      funext j i
      have v : (b.val j i).primeFactors = (c.val j i).primeFactors := by
        ext p
        by_cases hp : p ∈ (q i).primeFactors
        · have e := congrArg Subtype.val (congrFun (congrFun h i) ⟨p,hp⟩)
          have a := congrArg (fun t : Finset (Fin 4) => j ∈ t) e
          simpa [f] using a
        · exact iff_of_false (fun t => hp (row_sub (hr _ b.property) hq j i t))
            (fun t => hp (row_sub (hr _ c.property) hq j i t))
      exact (Nat.prod_primeFactors_of_squarefree (hd _ b.property j i)).symm.trans
        ((congrArg (fun W : Finset ℕ => ∏ p ∈ W, p) v).trans
          (Nat.prod_primeFactors_of_squarefree (hd _ c.property j i)))
    have card := Fintype.card_le_of_injective _ inj
    obtain ⟨u,hu⟩ := he
    simpa only [Fintype.card_coe,Fintype.card_pi,prod_const,card_univ,patterns_card,
      coord_count (hr _ hu) hq (hd _ hu)] using card
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

def sharp_mult (q : Fin k → ℕ) : ℝ := ∏ i, (orderedDivisor 15 (q i):ℝ)

theorem sharp_collected (A : IntegerTemplate k) (lam : (Fin k → ℕ) →₀ ℝ)
    {X R : ℝ} (hr : R^4 ≤ X)
    (hs : ∀ d ∈ lam.support, ((∏ i, d i:ℕ):ℝ) ≤ R)
    (sf : ∀ d ∈ lam.support, ∀ i, Squarefree (d i)) (n : ℕ) :
    ((rows A lam n).card:ℝ) ≤
      ∑ q ∈ box k X, if ∀ i, q i ∣ A.primeForm i n then sharp_mult q else 0 := by
  have hm : ∀ d ∈ rows A lam n, freq d ∈ box k X := fun d hd => (pack A lam hr hs hd).1
  rw [show ((rows A lam n).card:ℝ) = ∑ _ ∈ rows A lam n, (1:ℝ) by simp,
    ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun q hq => ?_
  let B := (rows A lam n).filter (fun d => freq d = q)
  rw [sum_const,nsmul_eq_mul,mul_one]
  split
  · have nz : ∀ i, q i ≠ 0 := fun i =>
      (mem_Ioc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hq).1 i)).1.ne'
    have h := pattern_bound B nz (fun _ hb => (mem_filter.mp hb).2)
      (fun _ hb j => sf _ (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hb).1 j)).1)
    unfold sharp_mult
    exact_mod_cast h
  · rename_i bad
    have empty : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨u,e⟩ := mem_filter.mp hd
      exact bad (e ▸ (pack A lam hr hs u).2)
    change (B.card:ℝ) ≤ 0
    simp [empty]

end
end Erdos287.Denominator
