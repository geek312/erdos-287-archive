import Erdos287.Scheme14CompletionBridge

/-! A finite second moment over arbitrary prescribed residue classes.
Only the moduli are required to be prime. -/
namespace Erdos287.Scheme15Neighbor
open Finset Real
noncomputable section
set_option maxHeartbeats 1400000

variable {P : Finset ℕ} {p q N : ℕ} (r : ℕ → ℕ)

def hits (p j : ℕ) : ℝ := if j ≡ r p [MOD p] then 1 else 0
def freq (P : Finset ℕ) := ∑ p ∈ P, (1:ℝ)/p
def score (P : Finset ℕ) (j : ℕ) := ∑ p ∈ P, hits r p j

theorem class_count (hp : 0 < p) (a : ℕ) :
    let c := ((range N).filter fun j => j ≡ a [MOD p]).card
    N*(1/(p:ℝ))-1 ≤ c ∧ (c:ℝ) ≤ N*(1/(p:ℝ))+1 := by
  dsimp only
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hp]
  have x : (p:ℝ) * ((N/p:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N p
  have y : (N:ℝ) < p * (((N/p:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ N hp
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have l : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := (le_div_iff₀ pp).mpr (by linarith)
  have u : (N:ℝ)/p < ((N/p:ℕ):ℝ)+1 := (div_lt_iff₀ pp).mpr (by linarith)
  rw [mul_one_div]
  split <;> push_cast <;> constructor <;> linarith

theorem single (hp : 0 < p) :
    N*(1/(p:ℝ))-1 ≤ ∑ j ∈ range N, hits r p j ∧
    ∑ j ∈ range N, hits r p j ≤ N*(1/(p:ℝ))+1 := by
  simp only [hits,← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact class_count hp (r p)

theorem joint (hp : p.Prime) (hq : q.Prime) :
    ∑ j ∈ range N, hits r p j * hits r q j ≤
      N*(1/(p:ℝ))*(1/(q:ℝ))+1 + if p=q then N*(1/(p:ℝ)) else 0 := by
  by_cases e : p = q
  · subst q
    have eq (j) : hits r p j * hits r p j = hits r p j := by
      unfold hits; split <;> simp
    simp only [eq, if_true]
    linarith only [(single r (N:=N) hp.pos).2,
      show 0 ≤ (N:ℝ)*(1/(p:ℝ))*(1/(p:ℝ)) by positivity]
  rw [if_neg e,add_zero]
  let S := (range N).filter fun j => j ≡ r p [MOD p] ∧ j ≡ r q [MOD q]
  have id : (∑ j ∈ range N, hits r p j * hits r q j) = S.card := by
    dsimp [S]
    rw [← sum_boole]
    apply sum_congr rfl
    intro j _
    simp only [hits]
    split_ifs <;> simp_all only [one_mul, mul_zero, zero_mul, and_self, not_true_eq_false,
      and_false, false_and]
  rw [id]
  rcases S.eq_empty_or_nonempty with emp|⟨j,hj⟩
  · rw [emp,card_empty,Nat.cast_zero];positivity
  have cop := (Nat.coprime_primes hp hq).mpr e
  have sub : S ⊆ (range N).filter fun a => a ≡ j [MOD p*q] := by
    intro i hi
    obtain ⟨a,b,c⟩ := mem_filter.mp hi
    obtain ⟨_,x,y⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨a,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp
       ⟨b.trans x.symm,c.trans y.symm⟩⟩
  refine (Nat.cast_le.mpr (card_le_card sub)).trans
    ((class_count (N:=N) (Nat.mul_pos hp.pos hq.pos) j).2.trans_eq ?_)
  rw [Nat.cast_mul];ring

theorem variance (pr : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    ∑ j ∈ range N, (score r P j - freq P)^2 ≤
    N*freq P+(P.card:ℝ)^2+2*freq P*P.card := by
  have fp : 0 ≤ freq P := sum_nonneg fun _ _ => by positivity
  have first : (N:ℝ)*freq P-P.card ≤ ∑ j ∈ range N, score r P j := by
    unfold score freq
    rw [sum_comm,mul_sum]
    simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum fun p h => (single r (N:=N) (pr p h).pos).1)
  have second : ∑ j ∈ range N, score r P j ^ 2 ≤
      N * freq P * freq P + (P.card:ℝ)^2 + N * freq P := by
    have h := sum_le_sum fun p hp => sum_le_sum fun q hq =>
      joint r (N:=N) (pr p hp) (pr q hq)
    have z : (∑ j ∈ range N, score r P j ^ 2) =
        ∑ p ∈ P, ∑ q ∈ P, ∑ j ∈ range N, hits r p j * hits r q j := by
      simp only [score,sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_comm _ _
    rw [z]
    apply h.trans_eq
    simp only [sum_add_distrib,← mul_sum,sum_ite_eq,sum_const,nsmul_eq_mul,mul_one]
    rw [sum_congr (s₁:=P) (f:=fun x => if x ∈ P then (N:ℝ)*(1/(x:ℝ)) else 0)
      (g:=fun x => (N:ℝ)*(1/(x:ℝ))) rfl (fun _ hx => if_pos hx)]
    simp only [freq,← sum_mul,← mul_sum,sq]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,
    mul_assoc,← sum_mul,← mul_sum]
  nlinarith only [second,mul_le_mul_of_nonneg_left first fp]

theorem rare {B : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p)
    (small : (P.card:ℝ)^2 ≤ N) (many : 4 ≤ freq P) (sub : B ⊆ range N)
    (sparse : ∀ j ∈ B, score r P j ≤ 1) : (B.card:ℝ)*freq P ≤ 8*N := by
  have fp : 0 < freq P := by linarith
  have ub : freq P ≤ P.card := by
    have a := sum_le_sum (s:=P) (fun p hp => show (1:ℝ)/p ≤ 1 from
      (div_le_one (by exact_mod_cast (pr p hp).pos)).mpr
        (by exact_mod_cast (pr p hp).pos))
    simpa [freq] using a
  have h := variance r pr N
  have lo : (B.card:ℝ) * (freq P/2)^2 ≤ ∑ j ∈ range N, (score r P j - freq P)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
    intro j hj
    rw [← neg_sq (score r P j - freq P)]
    gcongr
    linarith only [many,sparse j hj]
  apply le_of_mul_le_mul_right _ fp
  have c := mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg (α:=ℝ) P.card)
  nlinarith only [lo,h,c,small,mul_le_mul_of_nonneg_right many (Nat.cast_nonneg (α:=ℝ) N)]

end
end Erdos287.Scheme15Neighbor

