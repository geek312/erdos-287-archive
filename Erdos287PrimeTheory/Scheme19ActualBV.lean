import Erdos287GapTheory.Distribution.BombieriVinogradov
import Erdos287PrimeTheory.Scheme18UnconditionalMobius
import Erdos287PrimeTheory.EbadiPareto

namespace Erdos287PrimeTheory.Scheme19Actual
open Finset Filter Real Erdos287PrimeTheory.Fusion Erdos287PrimeTheory.Fusion.Moving
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
set_option maxHeartbeats 1700000

open Erdos287PrimeTheory.Chen ElliottHalberstamConjecture Erdos287SquareDivisors
def primeMass (N : ℕ) : ℝ := (N.primeCounting:ℝ) - (N/2).primeCounting
def hits (N m : ℕ) := (band N).filter fun q => m ∣ companion q
def discrepancy (N m : ℕ) := if Odd m then
    |((hits N m).card:ℝ) - primeMass N / m.totient| else 0

theorem primeMass_le {N : ℕ} (hp : 1 ≤ N) : |primeMass N| ≤ 4*(N:ℝ) := by
  have b (x : ℕ) : (x.primeCounting:ℝ) ≤ (x:ℝ)+1 := by
    exact_mod_cast (Nat.count_le Nat.Prime (n:=x+1))
  unfold primeMass
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
  linarith [b N,b (N/2),show ((N/2:ℕ):ℝ) ≤ (N:ℝ) by exact_mod_cast Nat.div_le_self N 2,
    show 1 ≤ (N:ℝ) by exact_mod_cast hp]

theorem mass_class (x : ℕ) {m : ℕ} (odd : Odd m) :
    ((range (x+1)).filter (fun p => p.Prime ∧ m ∣ companion p)).card =
      Nat.primeCountingMod x m (inverseTwo m) := by
  unfold Nat.primeCountingMod
  congr 1
  apply filter_congr
  intro p _
  by_cases hp : p.Prime
  · have h := inverseTwo_class odd hp.pos
    simp only [hp,true_and,companion,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt h.2.2]
    exact h.1
  · simp [hp]

theorem mass_dyadic (N : ℕ) {m : ℕ} (odd : Odd m) :
    ((hits N m).card:ℝ) = (Nat.primeCountingMod N m (inverseTwo m):ℝ) -
      Nat.primeCountingMod (N/2) m (inverseTwo m) := by
  let S (x : ℕ) := (range (x+1)).filter (fun p => p.Prime ∧ m ∣ companion p)
  have eq : hits N m = S N \ S (N/2) := by
    ext p
    simp only [hits,band,S,mem_filter,mem_Ioc]
    grind
  have sub : S (N/2) ⊆ S N := filter_subset_filter _
    (range_mono (Nat.add_le_add_right (Nat.div_le_self _ _) _))
  rw [eq, card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),←mass_class N odd,←mass_class (N/2) odd]

theorem class_le_E (x m : ℕ) (mp : 0 < m) (a : (ZMod m)ˣ) :
    |(Nat.primeCountingMod x m a:ℝ) - (x.primeCounting:ℝ)/m.totient| ≤ E x m := by
  let : NeZero m := ⟨mp.ne'⟩
  unfold E
  exact le_ciSup (Set.finite_range (fun r : (ZMod m)ˣ => |(Nat.primeCountingMod x m r:ℝ) - (x.primeCounting:ℝ)/m.totient|)).bddAbove a

theorem actual_E_nonneg (x m : ℕ) (mp : 0 < m) : 0 ≤ E x m :=
  (abs_nonneg _).trans (class_le_E x m mp 1)

theorem dyadic_discrepancy (N m : ℕ) (mp : 0 < m) :
    discrepancy N m ≤ E N m + E (N/2) m := by
  by_cases odd : Odd m
  · have b (x : ℕ) : |(Nat.primeCountingMod x m (inverseTwo m):ℝ) -
        (x.primeCounting:ℝ)/m.totient| ≤ E x m := by
      simpa only [ZMod.coe_unitOfCoprime] using class_le_E x m mp
        (ZMod.unitOfCoprime _ (inverseTwo_class (q:=1) odd Nat.one_pos).2.1)
    rw [discrepancy,if_pos odd,mass_dyadic N odd,primeMass,sub_div,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (b _) (b _))
  · rw [discrepancy,if_neg odd]
    exact add_nonneg (actual_E_nonneg _ _ mp) (actual_E_nonneg _ _ mp)

theorem disc_pos (N m : ℕ) : 0 ≤ discrepancy N m := by
  unfold discrepancy; split <;> positivity

def tau (m : ℕ) : ℝ := m.divisors.card

theorem hits_le (N m : ℕ) (mp : 0 < m) :
    ((hits N m).card:ℝ) ≤ 2*N/(m:ℝ) := by
  have inj : (hits N m).card ≤ (Icc 1 (2*N/m)).card := by
    apply card_le_card_of_injOn (fun q => companion q / m)
    · intro q h
      obtain ⟨g,d⟩ := mem_filter.mp h
      obtain ⟨_,u⟩ := mem_Ioc.mp (mem_filter.mp g).1
      have p := (mem_filter.mp g).2.pos
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by unfold companion;omega) d) mp,
        Nat.div_le_div_right (by unfold companion;omega)⟩
    intro q h r k eq
    have p := (mem_filter.mp (mem_filter.mp h).1).2.pos
    have t := (mem_filter.mp (mem_filter.mp k).1).2.pos
    have e := congrArg (m*·) eq
    change m*(companion q/m) = m*(companion r/m) at e
    rw [Nat.mul_div_cancel' (mem_filter.mp h).2,Nat.mul_div_cancel' (mem_filter.mp k).2] at e
    unfold companion at e
    omega
  simp at inj
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le mp).mp inj

theorem disc_trivial {N m : ℕ} (hp : 0 < N) (mp : 0 < m) :
    discrepancy N m ≤ 6*N*(tau m / m) := by
  rw [discrepancy]
  split
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m.totient)]
    have a := mul_le_mul (primeMass_le hp) (totient_bound mp) (by positivity) (by positivity)
    have b := mul_le_mul_of_nonneg_left (plain_le_wt mp) (show (0:ℝ) ≤ 2*N by positivity)
    rw [mul_one_div] at a b
    exact (add_le_add ((hits_le N m mp).trans b) a).trans (by unfold wt tau; linarith)
  · unfold tau; positivity

end
end Erdos287PrimeTheory.Scheme19Actual
